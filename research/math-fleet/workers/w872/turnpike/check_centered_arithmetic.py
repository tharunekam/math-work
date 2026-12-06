"""Independently refute negations of the centered-cost arithmetic with system Z3."""

import ctypes
import ctypes.util
import json


z3 = ctypes.CDLL(ctypes.util.find_library("z3"))
pointer = ctypes.c_void_p


def api(name, args, result):
    func = getattr(z3, name)
    func.argtypes = args
    func.restype = result
    return func


mk_config = api("Z3_mk_config", [], pointer)
mk_context = api("Z3_mk_context", [pointer], pointer)
del_config = api("Z3_del_config", [pointer], None)
del_context = api("Z3_del_context", [pointer], None)
evaluate = api("Z3_eval_smtlib2_string", [pointer, ctypes.c_char_p], ctypes.c_char_p)
version = api("Z3_get_full_version", [], ctypes.c_char_p)

HEADER = """
(set-logic QF_LIA)
(declare-const N Int)
(declare-const u Int)
(declare-const v Int)
(declare-const a Int)
(declare-const b Int)
(declare-const c Int)
(assert (and (>= N 0) (>= u 0) (>= v 0) (>= a 0) (>= b 0) (>= c 0)))
(define-fun ndiff ((x Int) (y Int)) Int (ite (< x y) 0 (- x y)))
(define-fun cost ((x Int)) Int
  (+ (ndiff (* 4 x) (+ (* 2 N) 1)) (ndiff (+ (* 2 N) 1) (* 4 x))))
(define-fun triple () Bool (and (<= 1 a) (< a b) (< b c) (<= c N)))
(define-fun wI () Int (ndiff (+ a c) b))
(define-fun wL () Int (ndiff (+ a b) c))
(define-fun wR () Int (ndiff (+ b c) a))
"""

claims = {
    "left_cheaper_iff": "(=> (< u v) (= (< (cost u) (cost v)) (< N (+ u v))))",
    "right_cheaper_iff": "(=> (< u v) (= (< (cost v) (cost u)) (<= (+ u v) N)))",
    "injective": "(=> (= (cost u) (cost v)) (= u v))",
    "inner": """(=> triple (and (< a wI) (< wI c) (= (+ wI b) (+ a c))
        (or (< (cost wI) (cost a)) (< (cost wI) (cost c)))))""",
    "left_outer": """(=> (and triple (< N (+ a b)))
        (and (<= 1 wL) (< wL a) (= (+ wL c) (+ a b)) (< (cost wL) (cost c))))""",
    "right_outer": """(=> (and triple (<= (+ b c) N))
        (and (< c wR) (<= wR N) (= (+ wR a) (+ b c)) (< (cost wR) (cost a))))""",
}
results = {}
for name, claim in claims.items():
    config = mk_config()
    ctx = mk_context(config)
    try:
        command = HEADER + "(assert (not " + claim + "))\n(check-sat)\n"
        result = evaluate(ctx, command.encode()).decode().strip()
        assert result == "unsat", (name, result)
        results[name] = result
    finally:
        del_context(ctx)
        del_config(config)
print(json.dumps({"solver": version().decode(), "negated_claims": results}, sort_keys=True))
