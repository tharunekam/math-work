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


def evaluate(text, query="(check-sat)", want_proof=False):
    lib=ctypes.CDLL(ctypes.util.find_library("z3"))
    ptr=ctypes.c_void_p
    for name,params,result in (("Z3_mk_config",[],ptr),("Z3_set_param_value",[ptr,ctypes.c_char_p,ctypes.c_char_p],None),("Z3_mk_context_rc",[ptr],ptr),
                               ("Z3_del_config",[ptr],None),("Z3_del_context",[ptr],None),
                               ("Z3_eval_smtlib2_string",[ptr,ctypes.c_char_p],ctypes.c_char_p)):
        fn=getattr(lib,name)
        fn.argtypes=params
        fn.restype=result
    cfg=lib.Z3_mk_config()
    if want_proof:
        lib.Z3_set_param_value(cfg,b"proof",b"true")
    ctx=lib.Z3_mk_context_rc(cfg)
    lib.Z3_del_config(cfg)
    try:
        return lib.Z3_eval_smtlib2_string(ctx,(text+"\n"+query).encode()).decode()
    finally:
        lib.Z3_del_context(ctx)

# Standalone verification. Run e.g.
#   python3 replay_unbounded_squares.py --encoding cover --n 7 --corner 6 --directory replay
#   python3 replay_unbounded_squares.py --encoding scan --n 5 --corner 4 --proof --directory replay
# Z3's native proof text includes theory lemmas. It is not a Lean proof term.
import argparse
import gzip
import hashlib
from pathlib import Path
import time

KNOWN = [[1,3,4,5,6,7,8,9],[1,3,4,5,6,8,9,11],[1,4,5,6,8,9,10,14],[1,5,6,8,9,10,11,17],[1,5,7,8,10,11,12,18],[2,3,4,5,6,7,9],[2,3,7,8,9,10,11,17],[2,5,6,7,8,11,12,13],[2,5,6,7,8,12,13,15],[3,5,6,7,8,9,13],[3,5,6,7,9,11,13,15],[3,6,8,9,10,13,14,17],[3,6,8,9,10,14,15,19],[4,7,8,9,11,15,17,19],[4,8,10,11,12,17,18,21],[4,8,10,11,12,18,19,23],[5,8,9,11,12,16,18,22],[5,8,10,11,13,17,19,23],[5,9,12,13,16,21,23,27],[6,10,11,13,14,20,22,26],[6,10,12,13,15,21,23,27],[6,11,14,15,18,25,27,31],[7,12,16,17,20,27,29,35],[8,14,18,19,22,31,33,39]]
def checked_instance(n, corner, seconds, encoding, floor=1, block=True):
    text=instance(n,corner,seconds,min_largest=floor)
    text=text.replace("(assert (= S (* 2 half)))","").replace("(>= S 16)","(>= S 1)")
    if encoding=="cover":
        base=[]
        for line in text.splitlines():
            if line.startswith("(assert (=>") or line.startswith("(assert (or (= "):
                continue
            base.append(line)
        for a in ["0"]+[f"r{i}" for i in range(n)]:
            for b in ["0"]+[f"t{i}" for i in range(n)]:
                tiles=" ".join(f"(and (<= x{i} {a}) (< {a} r{i}) (<= y{i} {b}) (< {b} t{i}))" for i in range(n))
                base.append(f"(assert (=> (and (< {a} S) (< {b} S)) (or {tiles})))")
        text="\n".join(base)
    if block:
        for ks in KNOWN:
            if len(ks)==n and ks[-1]>=floor:
                terms=" ".join(f"(= k{i} {k})" for i,k in enumerate(ks))
                text+=f"\n(assert (not (and {terms})))"
    return text

def one(n,c,encoding,seconds,floor,proof=False,directory=None):
    version=ctypes.CDLL(ctypes.util.find_library("z3")).Z3_get_full_version
    version.restype=ctypes.c_char_p
    query="(check-sat)" + ("\n(get-proof)" if proof else "")
    text=("(set-option :produce-proofs true)\n" if proof else "")+checked_instance(n,c,seconds,encoding,floor)+"\n"+query+"\n"
    prefix=f"{encoding}_{n}_{c}_min{floor}"+("_proof" if proof else "")
    start=time.monotonic()
    # The full input file including exact commands is also the library input.
    result=evaluate(text, "", want_proof=proof)
    elapsed=time.monotonic()-start
    output=result.encode()
    packed=gzip.compress(output,compresslevel=9,mtime=0)
    if directory:
        path=Path(directory)
        path.mkdir(parents=True,exist_ok=True)
        (path/(prefix+".smt2")).write_bytes(text.encode())
        (path/(prefix+".out.gz")).write_bytes(packed)
    return dict(case=prefix,solver=version().decode(),result=result.splitlines()[0],seconds=round(elapsed,3),
                input_sha256=hashlib.sha256(text.encode()).hexdigest(),output_sha256=hashlib.sha256(output).hexdigest(),
                output_bytes=len(output),gzip_bytes=len(packed),gzip_sha256=hashlib.sha256(packed).hexdigest(),
                proof_term="(proof" in result)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--n",type=int,required=True)
    p.add_argument("--corner",type=int,required=True)
    p.add_argument("--encoding",choices=["scan","cover"],default="scan")
    p.add_argument("--seconds",type=int,default=300)
    p.add_argument("--floor",type=int,default=1)
    p.add_argument("--proof",action="store_true")
    p.add_argument("--directory")
    a=p.parse_args()
    record=one(a.n,a.corner,a.encoding,a.seconds,a.floor,a.proof,a.directory)
    print(json.dumps(record),flush=True)
    raise SystemExit(0 if record["result"]=="unsat" else 1)
