"""Independent two-vertex test for 221 triples above a regular 136-edge twelve-vertex deletion.

The output is a native SAT computation with explicit orbit cover sizes. It is separate
from the one-vertex enumeration and its Lean certificate work.
"""
import argparse
import ctypes
import ctypes.util
import gzip
import hashlib
import itertools
import json
import re
import time
from pathlib import Path

V = tuple(range(12))
PAIRS = tuple(itertools.combinations(V, 2))
TRIPLES = tuple(itertools.combinations(V, 3))


def decode(row):
    assert len(row) == len(TRIPLES) and set(row) <= {"0", "1"}
    old = {t for t, c in zip(TRIPLES, row) if c == "1"}
    assert len(old) == 136 and all(sum(i in e for e in old) == 34 for i in V)
    assert all(not all(t in old for t in itertools.combinations(q, 3))
               for q in itertools.combinations(V, 4))
    return old


def symmetries(old):
    codeg = [[sum(i in t and j in t for t in old) if i != j else -1 for j in V] for i in V]
    sig = [tuple(sorted(r)) for r in codeg]
    order = sorted(V, key=lambda i: sig.count(sig[i]))
    images = {}
    autos = []
    def grow():
        if len(images) == len(V):
            p = tuple(images[i] for i in V)
            assert {tuple(sorted(p[i] for i in t)) for t in old} == old
            autos.append(p)
            return
        i = order[len(images)]
        for v in V:
            if v in images.values() or sig[i] != sig[v]:
                continue
            if any(codeg[i][j] != codeg[v][w] for j,w in images.items()):
                continue
            if any((tuple(sorted((i,j,k))) in old) !=
                   (tuple(sorted((v,images[j],images[k]))) in old)
                   for j,k in itertools.combinations(images,2)):
                continue
            images[i] = v
            grow()
            del images[i]
    grow()
    assert tuple(V) in autos
    return sorted(autos)


def orbit_representatives(k, autos):
    remaining = set(itertools.combinations(V, k))
    total = 0
    while remaining:
        rep = min(remaining)
        orbit = {tuple(sorted(p[i] for i in rep)) for p in autos}
        assert orbit <= remaining
        remaining.difference_update(orbit)
        total += len(orbit)
        yield rep, len(orbit)
    assert total == len(list(itertools.combinations(V,k)))


def core10_choices(old, core):
    left, right = sorted(set(V)-set(core))
    choices = 0
    for word in range(1 << 10):
        if not 3 <= word.bit_count() <= 7:
            continue
        d = {i:(left if word >> j & 1 else right) for j,i in enumerate(core)}
        if all(d[i] != d[j] or tuple(sorted((i,j,d[i]))) not in old
               for i,j in itertools.combinations(core,2)):
            choices += 1
    return choices


def formula(old, core, timeout):
    S = set(core)
    p = lambda a,i,j: f"{a}_{min(i,j)}_{max(i,j)}"
    lines = ["(set-logic QF_FD)", f"(set-option :timeout {timeout})"]
    variables = [p(a,i,j) for a in ("a","b") for i,j in PAIRS]
    for v in variables:
        lines.append(f"(declare-const {v} Bool)")
    def emit(expr):
        lines.append(f"(assert {expr})")
    def card(kind, n, vs):
        if kind == "at-least" and n <= 0 or kind == "at-most" and n >= len(vs):
            return
        emit(f"((_ {kind} {n}) {' '.join(vs)})")
    for a, target in [("a",38),("b",47-len(S))]:
        vs = [p(a,i,j) for i,j in PAIRS]
        card("at-least",target,vs); card("at-most",target,vs)
        for t in sorted(old):
            vs = [p(a,i,j) for i,j in itertools.combinations(t,2)]
            emit("(not (and " + " ".join(vs) + "))")
    for i,j in itertools.combinations(core,2):
        emit(f"(not (and {p('a',i,j)} {p('b',i,j)}))")
    for i in V:
        a = [p("a",i,j) for j in V if i != j]
        b = [p("b",i,j) for j in V if i != j]
        card("at-least",4,a)
        card("at-least",13-int(i in S),a+b)
    # All core pairs with neither color plus the two link counts wholly outside
    # are bounded by summing the old vertices' degree requirements on the core.
    holes = [f"(not (or {p('a',i,j)} {p('b',i,j)}))" for i,j in itertools.combinations(core,2)]
    outside = [p(a,i,j) for a in ("a","b") for i,j in itertools.combinations(sorted(set(V)-S),2)]
    limit = len(holes) - 13*len(S) + 85
    card("at-most",limit,holes+outside)
    if len(S)==9:
        outer=sorted(set(V)-S)
        for i in core:
            doubled=[f"(and {p('a',i,w)} {p('b',i,w)})" for w in outer]
            colored=[f"(or {p('a',i,j)} {p('b',i,j)})" for j in core if i!=j]
            card("at-least",9,doubled+colored)
        for i,j in itertools.combinations(core,2):
            for w in outer:
                if tuple(sorted((i,j,w))) in old:
                    emit(f"(not (and {p('a',i,w)} {p('b',i,w)} {p('a',j,w)} {p('b',j,w)} (or {p('a',i,j)} {p('b',i,j)})))")
    return "\n".join(lines)+"\n(check-sat)\n",variables


def solve(old, core, timeout):
    lib = ctypes.CDLL(ctypes.util.find_library("z3"))
    ptr = ctypes.c_void_p
    def fn(name, out, *ins):
        f = getattr(lib,name); f.restype=out; f.argtypes=ins; return f
    config = fn("Z3_mk_config",ptr)()
    ctx = fn("Z3_mk_context_rc",ptr,ptr)(config)
    ev = fn("Z3_eval_smtlib2_string",ctypes.c_char_p,ptr,ctypes.c_char_p)
    try:
        f,variables = formula(old,core,timeout)
        t=time.monotonic()
        ans=ev(ctx,f.encode()).decode().strip()
        report={"answer":ans,"formula_sha256":hashlib.sha256(f.encode()).hexdigest(),
                "seconds":round(time.monotonic()-t,3)}
        if ans not in {"unsat","sat","unknown"}:
            raise ValueError(ans)
        if ans=="sat":
            model=ev(ctx,("(get-value ("+" ".join(variables)+"))").encode()).decode()
            vals=dict(re.findall(r"\(([ab]_\d+_\d+) (true|false)\)",model))
            assert len(vals)==132
            family=set(old)
            for i,j in PAIRS:
                for tag,v in [("a",12),("b",13)]:
                    if vals[f"{tag}_{i}_{j}"]=="true":
                        family.add((i,j,v))
            family.update((i,12,13) for i in core)
            assert len(family)==221 and all(not all(e in family for e in itertools.combinations(t,3))
                                            for t in itertools.combinations(range(14),4))
            report["witness"]="".join("1" if e in family else "0" for e in itertools.combinations(range(14),3))
        return report
    finally:
        fn("Z3_del_context",None,ptr)(ctx)
        fn("Z3_del_config",None,ptr)(config)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("archive",type=Path); ap.add_argument("--timeout-ms",type=int,default=30000)
    ap.add_argument("--size",type=int,choices=(9,10),required=True)
    ap.add_argument("--limit",type=int,default=0); ap.add_argument("--only",type=int,default=-1)
    ap.add_argument("--skip",type=int,default=0,help="Omit the first orbit representatives for an exact resume")
    args=ap.parse_args()
    rows=json.loads(gzip.decompress(args.archive.read_bytes()))["s12e136"]
    assert len(rows)==4
    ordinal=0
    for base,row in enumerate(rows):
        if args.only >= 0 and args.only != base:
            continue
        old=decode(row); autos=symmetries(old)
        reps=list(orbit_representatives(args.size,autos))
        print(json.dumps({"base":base,"automorphisms":len(autos),"representatives":len(reps),
                          "all_subsets":sum(c for _,c in reps),"core_size":args.size}),flush=True)
        for subset,weight in reps:
            if args.limit and ordinal>=args.limit:return
            ordinal+=1
            if ordinal <= args.skip:continue
            allowed=core10_choices(old,subset) if args.size==10 else None
            if allowed==0:
                ans={"answer":"excluded_by_double_attachment"}
            else:
                ans=solve(old,subset,args.timeout_ms)
            print(json.dumps(dict(base=base,subset=subset,weight=weight,attachment_choices=allowed,**ans)),flush=True)
            if ans["answer"]=="sat":return


if __name__=="__main__":
    main()
