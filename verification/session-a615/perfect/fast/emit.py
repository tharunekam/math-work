"""Emit checks of ordinary literal proof trees, including fresh-label branches."""
from pathlib import Path
import argparse
import hashlib
import json


def render(path):
    rows = iter(path.read_text().splitlines())
    states = 0
    actions = 0

    def node():
        nonlocal states,actions
        x,fresh,choices,terminal,*trail=map(int,next(rows).split())
        states += 1
        actions += len(trail)
        if x<0:
            term=f"(.close {terminal})"
        else:
            side="true" if x>=35 else "false"
            f=f"(some {fresh})" if fresh<35 and choices&(1<<fresh) else "none"
            labels=[i for i in range(35) if choices & (1<<i)]
            assert labels and max(labels)<=fresh
            kids=[node() for y in labels]
            tail=".done"
            for y,child in reversed(list(zip(labels,kids))):
                tail=f"(.takeChoice {y} {child} {tail})"
            term=f"(.fork {side} {x%35} {f} {tail})"
        for hint in reversed(trail):
            term=f"(.derive {hint} {term})"
        return term

    source=node()
    assert next(rows,None) is None
    return source,states,actions


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("tools",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("seeds",nargs="+")
    args=parser.parse_args()
    lines=["import SparseTree","import SparseSeed","","namespace Cage70.Strip.Search",
           "open Cage70.Geometry.RootDistance","","set_option maxRecDepth 100000",
           "set_option maxHeartbeats 0",""]
    for key in args.seeds:
        raw=args.tools/("seven-"+key+".txt")
        term,states,hints=render(raw)
        a,b=["true" if c=="1" else "false" for c in key]
        print(json.dumps({"pattern":key,"states":states,"hints":hints,
                          "trace":hashlib.sha256(raw.read_bytes()).hexdigest()}),flush=True)
        lines += [f"def proof{key} : Script := {term}","",
                  f"theorem replay{key} : rejects proof{key} (seed {a} {b}) = true := by",
                  "  decide +kernel",f"#print axioms replay{key}","",
                  f"theorem reject{key} {{R : Inc}} (h : Ok R (seed {a} {b})) : False :=",
                  f"  rejects_sound (p := proof{key}) (g := (seed {a} {b}).g)",
                  f"    (a := (seed {a} {b}).req) replay{key} h",f"#print axioms reject{key}",""]
    lines += ["end Cage70.Strip.Search",""]
    args.output.write_text("\n".join(lines))


if __name__=="__main__":
    main()
