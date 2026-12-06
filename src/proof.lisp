;;;; Proof logging (0.4.0; egao1980/sat-protocol#11, epic egao1980/cl-stack#615).
;;;;
;;;; A backend that can log says so: :PROOF in (BACKEND-FEATURES backend)
;;;; (protocol.lisp; the default is no feature). It then writes DRAT lines for
;;;; every search to *PROOF-SINK* while that is non-NIL:
;;;;   (proof-add sink clause)     a lemma: RUP (or RAT on its first literal)
;;;;                               against the clauses and lemmas active now.
;;;;   (proof-delete sink clause)  the clause is no longer used.
;;;; CLAUSE: a list or vector of non-zero integer literals (the sink copies it).
;;;; Read *PROOF-SINK* once per search; NIL means "do not log" and must cost
;;;; nothing more than that test. An UNSAT answer under ASSUMPTIONS ends with a
;;;; clause over negated assumption literals (the final conflict; the empty
;;;; clause when the CNF alone is UNSAT). Learnt clauses kept from one session
;;;; call to the next must be RUP (a session's records replay every line, see
;;;; below).
;;;;
;;;; Front ends. SOLVE, MINIMIZE and UNSAT-CORE take :PROOF, and
;;;; MAKE-SAT-SESSION takes :PROOF for every call of the session. PROOF: NIL, a
;;;; PROOF-SINK, or an output stream (a DRAT-SINK on it); else TYPE-ERROR. A
;;;; backend without the :PROOF feature: SAT-PROOF-UNSUPPORTED before any search
;;;; (CONTINUE: no proof). A front end without :PROOF binds *PROOF-SINK* to NIL.
;;;;
;;;; Records. The protocol brackets every search the backend runs: each
;;;; BACKEND-SOLVE / BACKEND-FINAL-CONFLICT call (the front end's own, and those
;;;; of the default methods: MINIMIZE's descent, UNSAT-CORE's deletion), and on
;;;; a stateful session each BACKEND-SESSION-SOLVE / -FINAL-CONFLICT call:
;;;;   (proof-begin sink cnf assumptions)   CNF: the clauses that search sees
;;;;                                        (after TO-CNF and the cardinality
;;;;                                        encodings, MINIMIZE's bounds
;;;;                                        included); ASSUMPTIONS: its integer
;;;;                                        assumptions. Do not modify CNF.
;;;;   ... the backend's lines ...
;;;;   (proof-end sink status &key literals core)
;;;;                                        STATUS :SAT (LITERALS: the answer),
;;;;                                        :UNSAT (CORE: the final conflict for
;;;;                                        a BACKEND-FINAL-CONFLICT search), or
;;;;                                        :UNKNOWN (left by a non-local exit:
;;;;                                        budget, throw, error).
;;;; A search nested inside another (a backend's method calling another
;;;; protocol GF) belongs to the outer record.
;;;; Stateless sessions search the session CNF through BACKEND-SOLVE /
;;;; BACKEND-FINAL-CONFLICT, so each call gets ordinary records. On a stateful
;;;; session the backend keeps what it learnt, so a record is cumulative: its
;;;; CNF is every clause given to BACKEND-SESSION-ADD-CLAUSES so far (selector
;;;; guarded bounds of SESSION-MINIMIZE included), its lines every line the
;;;; backend logged in the session so far (searches and clause additions), in
;;;; order. Each record is a proof on its own.
;;;;
;;;; Sinks. PROOF-SINK is the base class; every GF has a method on it but
;;;; PROOF-ADD and PROOF-DELETE.
;;;; (make-proof-collector) -> a PROOF-COLLECTOR; (proof-records collector) ->
;;;;   its PROOF-RECORDs in order. A line outside a record signals SAT-ERROR.
;;;;   Record readers: PROOF-RECORD-CNF (a private copy), -ASSUMPTIONS, -LINES
;;;;   (fresh list of (:ADD . literals) / (:DELETE . literals)), -STATUS,
;;;;   -LITERALS, -CORE. (proof-record-problem record) -> a fresh CNF: the
;;;;   record's CNF plus one unit clause per assumption, the problem an outside
;;;;   DRAT checker reads next to (WRITE-DRAT record).
;;;; (make-drat-sink stream) -> writes each record as DRAT text: "c search N",
;;;;   "c assumptions ..." (when there are any), the lines, "c status S".
;;;;
;;;; DRAT text. (write-drat proof &optional stream): PROOF is a list of lines
;;;;   or a PROOF-RECORD; one line per entry, "l1 ... 0" or "d l1 ... 0". For
;;;;   an :UNSAT record, a final "0" (the empty clause) when its lines do not
;;;;   end with it: against PROOF-RECORD-PROBLEM the final conflict implies it.
;;;;   STREAM NIL returns the text; otherwise PROOF.
;;;; (read-drat source) -> lines. SOURCE: string, stream or pathname. "c"
;;;;   lines and blank lines are skipped; a clause ends at 0 and may span lines;
;;;;   a last clause missing its 0 is kept. A token that is not an integer (or
;;;;   a "d" not first in its clause) signals SAT-DIMACS-ERROR with SKIP-LINE.

(in-package #:sat-protocol)

(defvar *proof-sink* nil
  "The PROOF-SINK a logging backend writes to during a search, or NIL.")

(defvar *%proof-open* nil
  "True inside a bracketed search: nested GF calls do not open another record.")

;;; ------------------------------------------------------------ the protocol

(defclass proof-sink () ()
  (:documentation "Receives proofs, one record per search. See proof.lisp."))

(defgeneric proof-begin (sink cnf assumptions)
  (:documentation "A search over CNF under the integer ASSUMPTIONS starts.")
  (:method ((sink proof-sink) cnf assumptions)
    (declare (ignore cnf assumptions))
    nil))

(defgeneric proof-add (sink clause)
  (:documentation "A lemma (list or vector of integer literals) of the current search."))

(defgeneric proof-delete (sink clause)
  (:documentation "A clause (list or vector of integer literals) the search no longer uses."))

(defgeneric proof-end (sink status &key literals core)
  (:documentation "The search ended: STATUS :SAT (LITERALS), :UNSAT (CORE) or :UNKNOWN.")
  (:method ((sink proof-sink) status &key literals core)
    (declare (ignore status literals core))
    nil))

(defun %clause-list (clause)
  "A fresh list of CLAUSE's literals."
  (if (listp clause) (copy-list clause) (coerce clause 'list)))

;;; ------------------------------------------------------------ records

(defclass proof-record ()
  ((cnf :initarg :cnf :reader proof-record-cnf)
   (assumptions :initarg :assumptions :reader proof-record-assumptions)
   (lines :initform '() :accessor %record-lines :documentation "Newest first.")
   (status :initform :unknown :accessor %record-status :reader proof-record-status)
   (literals :initform nil :accessor %record-literals :reader proof-record-literals)
   (core :initform nil :accessor %record-core :reader proof-record-core))
  (:documentation "One search: the CNF it saw, its assumptions, its DRAT lines
and its answer."))

(defmethod print-object ((r proof-record) stream)
  (print-unreadable-object (r stream :type t :identity t)
    (format stream "~(~A~), ~D line~:P" (proof-record-status r) (length (%record-lines r)))))

(defun proof-record-lines (record)
  "A fresh list of RECORD's lines, (:ADD . literals) or (:DELETE . literals)."
  (mapcar #'copy-list (reverse (%record-lines record))))

(defun proof-record-problem (record)
  "RECORD's CNF plus a unit clause per assumption (a fresh CNF)."
  (let ((cnf (copy-cnf (proof-record-cnf record))))
    (dolist (a (proof-record-assumptions record) cnf)
      ;; An assumption may name a variable the CNF does not have yet.
      (loop while (< (cnf-variable-count cnf) (abs a))
            do (cnf-ensure-variable cnf nil))
      (cnf-add-clause cnf (list a)))))

(defclass proof-collector (proof-sink)
  ((records :initform '() :accessor %collector-records :documentation "Newest first.")
   (open :initform nil :accessor %collector-open))
  (:documentation "A sink that keeps every record in memory (PROOF-RECORDS)."))

(defun make-proof-collector ()
  "A new, empty PROOF-COLLECTOR."
  (make-instance 'proof-collector))

(defun proof-records (collector)
  "COLLECTOR's records, oldest first."
  (reverse (%collector-records collector)))

(defmethod proof-begin ((sink proof-collector) cnf assumptions)
  (let ((record (make-instance 'proof-record :cnf (copy-cnf cnf)
                                             :assumptions (copy-list assumptions))))
    (push record (%collector-records sink))
    (setf (%collector-open sink) record)
    nil))

(defun %open-record (sink)
  (or (%collector-open sink)
      (error 'sat-error :message "a proof line outside a search (no PROOF-BEGIN)")))

(defmethod proof-add ((sink proof-collector) clause)
  (push (cons :add (%clause-list clause)) (%record-lines (%open-record sink)))
  nil)

(defmethod proof-delete ((sink proof-collector) clause)
  (push (cons :delete (%clause-list clause)) (%record-lines (%open-record sink)))
  nil)

(defmethod proof-end ((sink proof-collector) status &key literals core)
  (let ((record (%open-record sink)))
    (setf (%record-status record) status
          (%record-literals record) (copy-list literals)
          (%record-core record) (copy-list core)
          (%collector-open sink) nil)
    nil))

;;; ---------------------------------------------------------- DRAT text

(defun %write-drat-line (line out)
  (format out "~:[~;d ~]~{~D ~}0~%" (eq (car line) :delete) (cdr line)))

(defun write-drat (proof &optional stream)
  "Write PROOF (a list of lines or a PROOF-RECORD) as DRAT text to STREAM (NIL:
return a string)."
  (flet ((emit (out)
           (if (typep proof 'proof-record)
               (let ((lines (proof-record-lines proof)))
                 (dolist (line lines) (%write-drat-line line out))
                 (when (and (eq (proof-record-status proof) :unsat)
                            (not (equal (car (last lines)) '(:add))))
                   (%write-drat-line '(:add) out)))
               (dolist (line proof) (%write-drat-line line out)))))
    (cond ((null stream) (with-output-to-string (out) (emit out)))
          (t (emit (if (eq stream t) *standard-output* stream))
             proof))))

(defun %read-drat (in)
  (let ((lines '()) (current '()) (deletion nil) (line-number 0))
    (loop for raw = (read-line in nil)
          while raw
          do (incf line-number)
             (let* ((line (string-right-trim '(#\Return) raw))
                    (text (string-trim '(#\Space #\Tab) line)))
               (unless (or (zerop (length text)) (char= (char text 0) #\c))
                 ;; Parse the whole line first: SKIP-LINE drops all of it.
                 (let ((items '()) (bad nil) (empty (null current)) (del deletion))
                   (dolist (token (%tokens text))
                     (let ((n (%integer-token token)))
                       (cond ((string= token "d")
                              (if (and empty (not del))
                                  (progn (push :d items) (setf del t))
                                  (progn (setf bad "\"d\" inside a clause") (return))))
                             ((null n) (setf bad "token is not an integer") (return))
                             ((zerop n) (push 0 items) (setf empty t del nil))
                             (t (push n items) (setf empty nil)))))
                   (if bad
                       (restart-case (error 'sat-dimacs-error :line line :line-number line-number
                                                              :message bad)
                         (skip-line ()
                           :report "Ignore this line and go on."
                           nil))
                       (dolist (item (nreverse items))
                         (cond ((eq item :d) (setf deletion t))
                               ((zerop item)
                                (push (cons (if deletion :delete :add) (nreverse current)) lines)
                                (setf current '() deletion nil))
                               (t (push item current)))))))))
    (when (or current deletion)
      (push (cons (if deletion :delete :add) (nreverse current)) lines))
    (nreverse lines)))

(defun read-drat (source)
  "DRAT text from SOURCE (string, stream or pathname) -> a list of lines."
  (etypecase source
    (stream (%read-drat source))
    (pathname (with-open-file (in source :direction :input) (%read-drat in)))
    (string (with-input-from-string (in source) (%read-drat in)))))

;;; ------------------------------------------------------------ DRAT sink

(defclass drat-sink (proof-sink)
  ((stream :initarg :stream :reader %drat-stream)
   (count :initform 0 :accessor %drat-count))
  (:documentation "A sink writing each record as DRAT text with comment lines."))

(defun make-drat-sink (stream)
  "A DRAT-SINK writing to the output STREAM."
  (make-instance 'drat-sink :stream stream))

(defmethod proof-begin ((sink drat-sink) cnf assumptions)
  (declare (ignore cnf))
  (let ((out (%drat-stream sink)))
    (format out "c search ~D~%" (incf (%drat-count sink)))
    (when assumptions
      (format out "c assumptions~{ ~D~}~%" assumptions))
    nil))

(defmethod proof-add ((sink drat-sink) clause)
  (%write-drat-line (cons :add (%clause-list clause)) (%drat-stream sink))
  nil)

(defmethod proof-delete ((sink drat-sink) clause)
  (%write-drat-line (cons :delete (%clause-list clause)) (%drat-stream sink))
  nil)

(defmethod proof-end ((sink drat-sink) status &key literals core)
  (declare (ignore literals core))
  (format (%drat-stream sink) "c status ~(~A~)~%" status)
  nil)

;;; ------------------------------------------------------ front-end helpers

(defun %proof-sink (proof backend)
  "PROOF (NIL, a PROOF-SINK or an output stream) as a sink, or NIL. A sink for
a BACKEND without the :PROOF feature: SAT-PROOF-UNSUPPORTED (CONTINUE: NIL)."
  (check-type proof (or null proof-sink stream))
  (when proof
    (let ((sink (if (typep proof 'proof-sink) proof (make-drat-sink proof))))
      (if (member :proof (backend-features backend))
          sink
          (restart-case (error 'sat-proof-unsupported :backend backend)
            (continue ()
              :report "Search without a proof."
              nil))))))

(defmacro %with-proof ((sink) &body body)
  "BODY with *PROOF-SINK* bound to SINK (NIL included) and no record open."
  `(let ((*proof-sink* ,sink)
         (*%proof-open* nil))
     ,@body))

;;; ------------------------------------------------------- session logs

(defclass %session-log (proof-sink)
  ((sink :initarg :sink :reader %log-sink
         :documentation "The user's sink: one cumulative record per stateful search.")
   (inputs :initform (make-array 16 :adjustable t :fill-pointer 0) :reader %log-inputs
           :documentation "Every clause given to BACKEND-SESSION-ADD-CLAUSES (stateful).")
   (lines :initform (make-array 16 :adjustable t :fill-pointer 0) :reader %log-lines
          :documentation "Every line the backend logged in the session (stateful)."))
  (:documentation "A session's proof state (MAKE-SAT-SESSION :PROOF)."))

(defmethod proof-add ((log %session-log) clause)
  (vector-push-extend (cons :add (%clause-list clause)) (%log-lines log))
  nil)

(defmethod proof-delete ((log %session-log) clause)
  (vector-push-extend (cons :delete (%clause-list clause)) (%log-lines log))
  nil)
