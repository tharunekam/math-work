"""Generate QF_LIA instances for unbounded integral distinct-oblong tilings."""
import ctypes
import ctypes.util
import json


def instance(n, corner, seconds, min_largest=1, data=None):
    # o=0 puts the short dimension horizontally. The square symmetries allow
    # its largest corner label at the origin, then either orientation there.
    lines = ["(set-logic QF_LIA)", f"(set-option :timeout {seconds*1000})"]
    def decl(v):
        lines.append(f"(declare-const {v} Int)")
    def assertion(s):
        lines.append(f"(assert {s})")
    def any_of(clauses):
        return "(or "+" ".join(clauses)+")"
    decl("S")
    decl("half")
    assertion("(= S (* 2 half))")
    assertion("(>= S 16)")
    for i in range(n):
        for name in ("x","y","k","o"):
            decl(f"{name}{i}")
        for name,term in [("w",f"(+ k{i} o{i})"),("h",f"(+ k{i} 1 (- o{i}))"),
                          ("r",f"(+ x{i} w{i})"),("t",f"(+ y{i} h{i})")]:
            lines.append(f"(define-fun {name}{i} () Int {term})")
        assertion(f"(and (>= k{i} 1) (<= 0 o{i}) (<= o{i} 1) (<= 0 x{i}) (<= 0 y{i}) (<= r{i} S) (<= t{i} S))")
        if i:
            assertion(f"(< k{i-1} k{i})")
    assertion(f"(>= k{n-1} {min_largest})")
    assertion(f"(and (= x{corner} 0) (= y{corner} 0) (= o{corner} 0))")
    for i in range(corner+1,n):
        assertion(f"(not (and (or (= x{i} 0) (= r{i} S)) (or (= y{i} 0) (= t{i} S))))")
    for i in range(n):
        for j in range(i):
            assertion(f"(or (<= r{i} x{j}) (<= r{j} x{i}) (<= t{i} y{j}) (<= t{j} y{i}))")
        for init,end,low,high in (("x","r","y","t"),("y","t","x","r")):
            near=[f"(and (= {end}{j} {init}{i}) (< {low}{i} {high}{j}) (< {low}{j} {high}{i}))" for j in range(n) if j!=i]
            far=[f"(and (= {init}{j} {end}{i}) (< {low}{i} {high}{j}) (< {low}{j} {high}{i}))" for j in range(n) if j!=i]
            assertion(any_of([f"(= {init}{i} 0)",*near]))
            assertion(any_of([f"(= {end}{i} S)",*far]))
    for lo,hi,width in (("y","t","w"),("x","r","h")):
        for cut in ["0"]+[f"{z}{i}" for z in (lo,hi) for i in range(n)]:
            spans=[f"(ite (and (<= {lo}{i} {cut}) (< {cut} {hi}{i})) {width}{i} 0)" for i in range(n)]
            assertion(f"(=> (< {cut} S) (= S (+ {' '.join(spans)})))")
    if data:
        side,labels=data
        assertion(f"(= S {side})")
        for i,k in enumerate(labels):
            assertion(f"(= k{i} {k})")
    return "\n".join(lines)


def evaluate(text, query="(check-sat)"):
    lib=ctypes.CDLL(ctypes.util.find_library("z3"))
    ptr=ctypes.c_void_p
    for name,params,result in (("Z3_mk_config",[],ptr),("Z3_mk_context_rc",[ptr],ptr),
                               ("Z3_del_config",[ptr],None),("Z3_del_context",[ptr],None),
                               ("Z3_eval_smtlib2_string",[ptr,ctypes.c_char_p],ctypes.c_char_p)):
        fn=getattr(lib,name)
        fn.argtypes=params
        fn.restype=result
    cfg=lib.Z3_mk_config()
    ctx=lib.Z3_mk_context_rc(cfg)
    lib.Z3_del_config(cfg)
    try:
        return lib.Z3_eval_smtlib2_string(ctx,(text+"\n"+query).encode()).decode()
    finally:
        lib.Z3_del_context(ctx)
