#!/usr/bin/env -S sbcl --script

(defun env (name)
  (let ((v (sb-ext:posix-getenv name)))
    (if (and v (> (length v) 0)) v nil)))

(defun fail (msg &optional (code 1))
  (format *error-output* "apt: ~A~%" msg)
  (finish-output *error-output*)
  (sb-ext:exit :code code))

(defun emit-prog (pct msg)
  (format t "PROG ~D ~A~%" pct msg)
  (force-output))

(defun emit-info (msg)
  (format t "INFO ~A~%" msg)
  (force-output))

(defun run (program args &key (directory nil) (output nil) (error-out *error-output*))
  (handler-case
      (let ((proc (sb-ext:run-program program args
                                      :search t
                                      :directory directory
                                      :output output
                                      :error error-out
                                      :wait t)))
        (sb-ext:process-exit-code proc))
    (error () 127)))

(defun run-capture (program args)
  (handler-case
      (let ((out (with-output-to-string (s)
                   (let ((proc (sb-ext:run-program program args
                                                   :search t
                                                   :output s
                                                   :error nil
                                                   :wait t)))
                     (when (/= (sb-ext:process-exit-code proc) 0)
                       (return-from run-capture nil))))))
        (string-trim '(#\Space #\Tab #\Newline #\Return) out))
    (error () nil)))

(defun file-exists-p (path)
  (and path (probe-file path) t))

(defun regular-deb-p (path)
  (and path
       (let ((len (length path)))
         (and (>= len 4) (string= path ".deb" :start1 (- len 4))))
       (file-exists-p path)))

(defun get-file-size (path)
  (ignore-errors
    (with-open-file (in path :direction :input :element-type '(unsigned-byte 8))
      (file-length in))))

(defun ensure-dir (path)
  (ensure-directories-exist
   (if (char= (char path (1- (length path))) #\/)
       path
       (concatenate 'string path "/"))))

(defun trim-line (s)
  (string-trim '(#\Space #\Tab #\Return #\Newline) s))

(defun strip-trailing-slash (s)
  (let ((len (length s)))
    (if (and (> len 0) (char= (char s (1- len)) #\/))
        (subseq s 0 (1- len))
        s)))

(defun starts-with-p (s prefix)
  (let ((pl (length prefix)))
    (and (>= (length s) pl) (string= s prefix :end1 pl))))

(defun split-char (s sep)
  (let ((res nil)
        (start 0)
        (len (length s)))
    (loop for i from 0 below len
          when (char= (char s i) sep)
          do (push (subseq s start i) res)
             (setf start (1+ i)))
    (push (subseq s start len) res)
    (nreverse res)))

(defun basename (path)
  (let ((pos (position #\/ path :from-end t)))
    (if pos (subseq path (1+ pos)) path)))

(defun real-root-p ()
  (let ((r (or (env "NNT_ROOT") "/")))
    (every (lambda (c) (char= c #\/)) r)))

(defun detect-arch ()
  (let ((forced (env "NNT_APT_ARCH")))
    (when forced (return-from detect-arch forced)))
  (let ((d (run-capture "dpkg" '("--print-architecture"))))
    (when (and d (> (length d) 0)) (return-from detect-arch d)))
  (let ((u (or (run-capture "uname" '("-m")) "")))
    (cond
      ((string= u "x86_64") "amd64")
      ((or (string= u "aarch64") (string= u "arm64")) "arm64")
      ((string= u "armv7l") "armhf")
      ((or (string= u "i686") (string= u "i386")) "i386")
      (t "amd64"))))

(defun ver-lt-p (v1 v2)
  (when (or (null v1) (= (length v1) 0) (string= v1 "0"))
    (return-from ver-lt-p t))
  (let ((rc (run "dpkg" (list "--compare-versions" v1 "lt" v2) :output nil :error-out nil)))
    (if (= rc 127)
        (string< v1 v2)
        (= rc 0))))

(defun host-installed-p (pkg)
  (when (or (not (real-root-p)) (env "NNT_APT_FORCE_DEPS"))
    (return-from host-installed-p nil))
  (let ((s (run-capture "dpkg-query" (list "-W" "-f=${Status}" pkg))))
    (and s (string= s "install ok installed"))))

(defun read-mirrors (path)
  (unless (file-exists-p path) (return-from read-mirrors nil))
  (let ((res nil))
    (with-open-file (in path :direction :input)
      (loop for line = (read-line in nil nil)
            while line
            do (let ((trimmed (trim-line line)))
                 (when (and (> (length trimmed) 0)
                            (not (char= (char trimmed 0) #\#)))
                   (push (strip-trailing-slash trimmed) res)))))
    (nreverse res)))

(defun read-nnt-db (path)
  (let ((tbl (make-hash-table :test #'equal)))
    (unless (file-exists-p path) (return-from read-nnt-db tbl))
    (with-open-file (in path :direction :input)
      (loop for line = (read-line in nil nil)
            while line
            do (let ((trimmed (trim-line line)))
                 (when (> (length trimmed) 0)
                   (let* ((parts (split-char trimmed #\|))
                          (name (first parts))
                          (ver (or (fourth parts) "0")))
                     (when (and name (> (length name) 0))
                       (setf (gethash name tbl) (if (> (length ver) 0) ver "0"))))))))
    tbl))

(defun download-with-progress (url dst label expected-size pct-start pct-span)
  (ignore-errors (delete-file dst))
  (let ((proc (handler-case
                  (sb-ext:run-program "curl"
                                      (list "-fsSL" "--connect-timeout" "20" "--speed-limit" "1" "--speed-time" "60" "-o" dst url)
                                      :search t
                                      :output nil
                                      :error nil
                                      :wait nil)
                (error () nil))))
    (unless proc
      (emit-prog pct-start (format nil "downloading ~A (wget)" label))
      (return-from download-with-progress
        (= (run "wget" (list "-q" "-O" dst url) :output nil :error-out nil) 0)))
    (loop while (sb-ext:process-alive-p proc)
          do (sleep 0.12)
             (let ((cur (or (get-file-size dst) 0)))
               (if (and expected-size (> expected-size 0))
                   (let ((p (min (+ pct-start pct-span)
                                 (+ pct-start (floor (* cur pct-span) expected-size)))))
                     (emit-prog p (format nil "downloading ~A (~D/~D KB)"
                                          label (floor cur 1024) (floor expected-size 1024))))
                   (emit-prog pct-start (format nil "downloading ~A (~D KB)"
                                                label (floor cur 1024))))))
    (= (sb-ext:process-exit-code proc) 0)))

(defun verify-sha256 (path expected)
  (when (and expected (> (length expected) 0))
    (let ((out (run-capture "sha256sum" (list path))))
      (when out
        (let ((sp (position #\Space out)))
          (string-equal (if sp (subseq out 0 sp) out) expected))))))

(defun sync-index (mirrors cache-dir suite comp arch)
  (let ((tmp-idx (format nil "~A/apt-Packages.tmp" cache-dir))
        (idx (format nil "~A/apt-Packages" cache-dir))
        (gz (format nil "~A/apt-Packages.gz.tmp" cache-dir))
        (ok-count 0)
        (total-mirrors (max 1 (length mirrors)))
        (mi 0))
    (ensure-dir cache-dir)
    (ignore-errors (delete-file tmp-idx))
    (dolist (m mirrors)
      (incf mi)
      (let* ((is-sec (search "security" m :test #'char-equal))
             (suites (if is-sec
                         (list (format nil "~A-security" suite) suite)
                         (list suite)))
             (synced-this nil))
        (dolist (su suites)
          (unless synced-this
            (let* ((url (format nil "~A/dists/~A/~A/binary-~A/Packages.gz" m su comp arch))
                   (pbase (floor (* (1- mi) 85) total-mirrors))
                   (pspan (max 5 (floor 80 total-mirrors))))
              (emit-info (format nil "fetching ~A" url))
              (when (and (download-with-progress url gz (format nil "~A/~A" su comp) 0 pbase pspan)
                         (= (run "gzip" (list "-t" gz) :output nil :error-out nil) 0))
                (emit-prog (min 90 (+ pbase pspan)) (format nil "decompressing ~A" su))
                (with-open-file (out tmp-idx
                                     :direction :output
                                     :if-exists :append
                                     :if-does-not-exist :create)
                  (format out "~%X-NNT-Mirror: ~A~%" m)
                  (force-output out)
                  (let ((rc (run "gzip" (list "-dc" gz) :output out :error-out nil)))
                    (when (= rc 0)
                      (setf synced-this t)
                      (incf ok-count))))
                (ignore-errors (delete-file gz))))))))
    (ignore-errors (delete-file gz))
    (when (= ok-count 0)
      (ignore-errors (delete-file tmp-idx))
      (return-from sync-index nil))
    (unless (= (run "mv" (list "-f" tmp-idx idx) :output nil) 0)
      (return-from sync-index nil))
    (emit-info (format nil "synced ~D mirror index(es)" ok-count))
    idx))

(defun clean-dep-name (raw)
  (let* ((s (trim-line raw))
         (p1 (position #\( s))
         (p2 (position #\Space s))
         (cut (cond
                ((and p1 p2) (min p1 p2))
                (p1 p1)
                (p2 p2)
                (t (length s))))
         (base (trim-line (subseq s 0 cut)))
         (colon (position #\: base)))
    (if colon (subseq base 0 colon) base)))

(defun parse-dep-groups (raw)
  (when (or (null raw) (= (length raw) 0)) (return-from parse-dep-groups nil))
  (let ((groups nil))
    (dolist (g (split-char raw #\,))
      (let ((alts nil))
        (dolist (a (split-char g #\|))
          (let ((nm (clean-dep-name a)))
            (when (> (length nm) 0)
              (push nm alts))))
        (when alts
          (push (nreverse alts) groups))))
    (nreverse groups)))

(defun parse-index (idx-path)
  (let ((pkgs (make-hash-table :test #'equal))
        (prov (make-hash-table :test #'equal))
        (cur-mirror nil)
        (name nil) (ver nil) (fn nil) (sz 0) (sha nil) (deps nil) (pdeps nil) (provs nil))
    (labels ((flush ()
               (when (and name fn ver)
                 (let ((old (gethash name pkgs)))
                   (when (or (null old) (ver-lt-p (getf old :ver) ver))
                     (setf (gethash name pkgs)
                           (list :name name
                                 :ver ver
                                 :filename fn
                                 :size sz
                                 :sha256 sha
                                 :mirror cur-mirror
                                 :deps (append (parse-dep-groups pdeps)
                                               (parse-dep-groups deps))))))
                 (when provs
                   (dolist (g (parse-dep-groups provs))
                     (dolist (vp g)
                       (pushnew name (gethash vp prov) :test #'string=)))))
               (setf name nil ver nil fn nil sz 0 sha nil deps nil pdeps nil provs nil)))
      (with-open-file (in idx-path :direction :input)
        (loop for line = (read-line in nil nil)
              while line
              do (let ((len (length line)))
                   (cond
                     ((= len 0) (flush))
                     ((starts-with-p line "X-NNT-Mirror: ")
                      (flush)
                      (setf cur-mirror (strip-trailing-slash (trim-line (subseq line 14)))))
                     ((starts-with-p line "Package: ")
                      (setf name (trim-line (subseq line 9))))
                     ((starts-with-p line "Version: ")
                      (setf ver (trim-line (subseq line 9))))
                     ((starts-with-p line "Filename: ")
                      (setf fn (trim-line (subseq line 10))))
                     ((starts-with-p line "Size: ")
                      (setf sz (or (parse-integer (trim-line (subseq line 6)) :junk-allowed t) 0)))
                     ((starts-with-p line "SHA256: ")
                      (setf sha (trim-line (subseq line 8))))
                     ((starts-with-p line "Depends: ")
                      (setf deps (trim-line (subseq line 9))))
                     ((starts-with-p line "Pre-Depends: ")
                      (setf pdeps (trim-line (subseq line 13))))
                     ((starts-with-p line "Provides: ")
                      (setf provs (trim-line (subseq line 10))))))))
      (flush))
    (values pkgs prov)))

(defun load-or-sync-index ()
  (let* ((mirrors-file (or (env "NNT_MIRRORS") ""))
         (cache-dir (or (env "NNT_CACHE") "/tmp/nnt-apt-cache"))
         (suite (or (env "NNT_APT_SUITE") "bookworm"))
         (comp (or (env "NNT_APT_COMP") "main"))
         (arch (detect-arch))
         (idx (format nil "~A/apt-Packages" cache-dir))
         (mirrors (read-mirrors mirrors-file)))
    (ensure-dir cache-dir)
    (unless (file-exists-p idx)
      (unless mirrors
        (fail "no mirrors configured (use: nnt <url> +mirror)"))
      (unless (sync-index mirrors cache-dir suite comp arch)
        (fail "failed to sync index from mirrors")))
    (values idx mirrors cache-dir)))

(defun pick-alt (alts pkgs prov nnt-db)
  (dolist (a alts)
    (when (or (gethash a nnt-db) (host-installed-p a))
      (return-from pick-alt a)))
  (dolist (a alts)
    (when (gethash a pkgs)
      (return-from pick-alt a)))
  (dolist (a alts)
    (let ((providers (gethash a prov)))
      (when providers
        (dolist (pr providers)
          (when (or (gethash pr nnt-db) (host-installed-p pr))
            (return-from pick-alt pr)))
        (return-from pick-alt (first providers)))))
  (first alts))

(defun resolve-targets (targets pkgs prov nnt-db)
  (let ((visiting (make-hash-table :test #'equal))
        (emitted (make-hash-table :test #'equal))
        (explicit (make-hash-table :test #'equal))
        (plan nil))
    (dolist (tg targets)
      (setf (gethash tg explicit) t))
    (labels ((visit (name)
               (when (or (gethash name emitted) (gethash name visiting))
                 (return-from visit nil))
               (when (regular-deb-p name)
                 (setf (gethash name emitted) t)
                 (push (list name "local" (or (get-file-size name) 0) "install") plan)
                 (return-from visit nil))
               (let ((info (gethash name pkgs))
                     (is-exp (gethash name explicit))
                     (nnt-ver (gethash name nnt-db)))
                 (unless info
                   (when (and (not is-exp) (host-installed-p name))
                     (setf (gethash name emitted) t)
                     (push (list name "host" 0 "host") plan)
                     (return-from visit nil))
                   (let ((providers (gethash name prov)))
                     (if providers
                         (progn
                           (visit (first providers))
                           (return-from visit nil))
                         (fail (format nil "package '~A' not found in index" name)))))
                 (setf (gethash name visiting) t)
                 (dolist (grp (getf info :deps))
                   (let ((chosen (pick-alt grp pkgs prov nnt-db)))
                     (when chosen
                       (cond
                         ((and (not (gethash chosen nnt-db)) (host-installed-p chosen))
                          (unless (gethash chosen emitted)
                            (setf (gethash chosen emitted) t)
                            (push (list chosen
                                        (let ((ci (gethash chosen pkgs)))
                                          (if ci (getf ci :ver) "host"))
                                        0
                                        "host")
                                  plan)))
                         (t (visit chosen))))))
                 (remhash name visiting)
                 (setf (gethash name emitted) t)
                 (let ((ver (getf info :ver))
                       (sz (getf info :size)))
                   (cond
                     (nnt-ver
                      (cond
                        ((ver-lt-p nnt-ver ver)
                         (push (list name (format nil "~A->~A" nnt-ver ver) sz "upgrade") plan))
                        (is-exp
                         (push (list name ver sz "reinstall") plan))
                        (t
                         (push (list name ver sz "have") plan))))
                     ((and (not is-exp) (host-installed-p name))
                      (push (list name ver sz "host") plan))
                     (t
                      (push (list name ver sz "install") plan)))))))
      (dolist (tg targets)
        (visit tg)))
    (nreverse plan)))

(defun find-data-tar (dir)
  (dolist (name '("data.tar.zst" "data.tar.xz" "data.tar.gz" "data.tar.bz2" "data.tar"))
    (let ((full (format nil "~A/~A" dir name)))
      (when (file-exists-p full)
        (return-from find-data-tar full))))
  nil)

(defun extract-with-ar (deb stage)
  (let ((tmp (format nil "~A/.nnt-ar-~A" stage (get-universal-time))))
    (ensure-dir tmp)
    (unwind-protect
        (let ((rc (run "ar" (list "x" deb) :directory tmp :output nil)))
          (when (/= rc 0)
            (return-from extract-with-ar rc))
          (let ((data (find-data-tar tmp)))
            (unless data
              (format *error-output* "apt: data.tar.* not found inside ~A~%" deb)
              (return-from extract-with-ar 1))
            (run "tar" (list "-xpf" data "-C" stage) :output nil)))
      (run "rm" (list "-rf" tmp) :output nil :error-out nil))))

(defun extract-deb (deb stage)
  (let ((rc (run "dpkg-deb" (list "-x" deb stage) :output nil :error-out nil)))
    (if (= rc 127)
        (extract-with-ar deb stage)
        rc)))

(defun do-info ()
  (format t "p~%")
  (format t "name=apt~%")
  (format t "ext=.deb~%")
  (format t "ver=2.0~%")
  (format t "desc=Debian/APT handler with deps, updates, sha256, and progress~%")
  (sb-ext:exit :code 0))

(defun do-update ()
  (let* ((mirrors-file (or (env "NNT_MIRRORS") ""))
         (cache-dir (or (env "NNT_CACHE") "/tmp/nnt-apt-cache"))
         (suite (or (env "NNT_APT_SUITE") "bookworm"))
         (comp (or (env "NNT_APT_COMP") "main"))
         (arch (detect-arch))
         (mirrors (read-mirrors mirrors-file)))
    (unless mirrors
      (fail "no mirrors configured (use: nnt <url> +mirror)"))
    (let ((idx (sync-index mirrors cache-dir suite comp arch)))
      (unless idx
        (fail "failed to fetch Packages.gz from any mirror"))
      (emit-prog 95 "indexing packages")
      (multiple-value-bind (pkgs prov) (parse-index idx)
        (declare (ignore prov))
        (emit-info (format nil "~D packages indexed (~A/~A/~A)"
                           (hash-table-count pkgs) suite comp arch)))
      (emit-prog 100 "done")
      (sb-ext:exit :code 0))))

(defun do-resolve ()
  (let* ((raw (or (env "NNT_TARGETS") (env "NNT_TARGET") ""))
         (targets (remove-if (lambda (s) (= (length s) 0))
                             (mapcar #'trim-line (split-char raw #\Newline)))))
    (unless targets
      (fail "no targets to resolve"))
    (emit-prog 10 "loading package index")
    (multiple-value-bind (idx mirrors cache-dir) (load-or-sync-index)
      (declare (ignore mirrors cache-dir))
      (emit-prog 50 "parsing index")
      (multiple-value-bind (pkgs prov) (parse-index idx)
        (let* ((nnt-db (read-nnt-db (or (env "NNT_PACKAGES") "")))
               (plan (resolve-targets targets pkgs prov nnt-db)))
          (emit-prog 100 "resolved")
          (dolist (row plan)
            (format t "PLAN|~A|~A|~D|~A~%" (first row) (second row) (third row) (fourth row)))
          (force-output)
          (sb-ext:exit :code 0))))))

(defun do-outdated ()
  (let ((nnt-db (read-nnt-db (or (env "NNT_PACKAGES") ""))))
    (when (= (hash-table-count nnt-db) 0)
      (emit-info "no installed packages")
      (sb-ext:exit :code 0))
    (emit-prog 15 "loading package index")
    (multiple-value-bind (idx mirrors cache-dir) (load-or-sync-index)
      (declare (ignore mirrors cache-dir))
      (emit-prog 60 "comparing versions")
      (multiple-value-bind (pkgs prov) (parse-index idx)
        (declare (ignore prov))
        (maphash
         (lambda (name cur-ver)
           (let ((info (gethash name pkgs)))
             (when (and info (ver-lt-p cur-ver (getf info :ver)))
               (format t "PLAN|~A|~A->~A|~D|upgrade~%"
                       name cur-ver (getf info :ver) (getf info :size)))))
         nnt-db)
        (emit-prog 100 "done")
        (force-output)
        (sb-ext:exit :code 0)))))

(defun do-install ()
  (let ((target (env "NNT_TARGET"))
        (stage  (env "NNT_STAGE")))
    (unless target (fail "NNT_TARGET is not set"))
    (unless stage  (fail "NNT_STAGE is not set"))
    (ensure-dir stage)
    (when (regular-deb-p target)
      (emit-prog 40 (format nil "extracting ~A" (basename target)))
      (let ((rc (extract-deb target stage)))
        (when (/= rc 0)
          (fail (format nil "failed to extract ~A (exit ~D)" target rc) 1))
        (let ((deb-ver (or (run-capture "dpkg-deb" (list "-f" target "Version")) "0")))
          (format t "META ver=~A~%" deb-ver))
        (emit-prog 100 "done")
        (sb-ext:exit :code 0)))
    (multiple-value-bind (idx mirrors cache-dir) (load-or-sync-index)
      (multiple-value-bind (pkgs prov) (parse-index idx)
        (declare (ignore prov))
        (let ((info (gethash target pkgs)))
          (unless info
            (fail (format nil "package '~A' not found in index" target)))
          (let* ((rel (getf info :filename))
                 (sz (getf info :size))
                 (sha (getf info :sha256))
                 (ver (getf info :ver))
                 (pref (getf info :mirror))
                 (deb-path (format nil "~A/~A" cache-dir (basename rel)))
                 (cached (and (file-exists-p deb-path)
                              (or (= sz 0) (eql (get-file-size deb-path) sz))
                              (verify-sha256 deb-path sha))))
            (if cached
                (progn
                  (emit-info (format nil "cached ~A" (basename rel)))
                  (emit-prog 75 (format nil "cached ~A" target)))
                (let ((try-mirrors (if pref
                                       (cons pref (remove pref mirrors :test #'string=))
                                       mirrors))
                      (got nil))
                  (dolist (m try-mirrors)
                    (unless got
                      (let ((url (format nil "~A/~A" m rel)))
                        (when (download-with-progress url deb-path target sz 0 75)
                          (setf got t)))))
                  (unless got
                    (fail (format nil "failed to download ~A" rel)))
                  (emit-prog 78 (format nil "verifying ~A" target))
                  (unless (verify-sha256 deb-path sha)
                    (ignore-errors (delete-file deb-path))
                    (fail (format nil "sha256 mismatch for ~A" target)))))
            (emit-prog 85 (format nil "extracting ~A" target))
            (let ((rc (extract-deb deb-path stage)))
              (when (/= rc 0)
                (fail (format nil "failed to extract ~A (exit ~D)" deb-path rc) 1))
              (format t "META ver=~A~%" ver)
              (emit-prog 100 "done")
              (sb-ext:exit :code 0))))))))

(defun do-build ()
  (sb-ext:exit :code 2))

(defun main ()
  (let ((action (or (env "NNT_ACTION") "")))
    (cond
      ((string= action "info")     (do-info))
      ((string= action "update")   (do-update))
      ((string= action "resolve")  (do-resolve))
      ((string= action "outdated") (do-outdated))
      ((string= action "install")  (do-install))
      ((string= action "build")    (do-build))
      (t (fail (format nil "unsupported action '~A'" action))))))

(main)
