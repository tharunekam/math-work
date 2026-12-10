"""Encode one or more validated traces as independently sliced binary trees."""
from pathlib import Path
import argparse
import hashlib
import json
import sys

sys.setrecursionlimit(50000)


def pack(path):
    lines=iter(path.read_text().splitlines())
    states=actions=0

    def node():
        nonlocal states,actions
        x,fresh,choices,terminal,*trail=map(int,next(lines).split())
        states+=1
        actions+=len(trail)
        if x<0:
            tree=4*(terminal+1)
            depth=1
        else:
            labels=[i for i in range(35) if choices&(1<<i)]
            assert labels and max(labels)<=fresh
            f=fresh if fresh<35 and choices&(1<<fresh) else 35
            children=[node() for y in labels]
            tail=0
            depth=1
            for y,(child,d) in reversed(list(zip(labels,children))):
                size=child.bit_length()
                assert 0<size<262144 and 0<=y<35
                tail=3+(y<<2)+(size<<8)+(child<<26)+(tail<<(26+size))
                depth=1+max(depth,d)
            tree=2+(x<<2)+(f<<9)+(tail<<15)
            depth+=1
        for hint in reversed(trail):
            assert 0<=hint<(1<<19)
            tree=1+(hint<<2)+(tree<<21)
            depth+=1
        return tree,depth

    code,height=node()
    assert next(lines,None) is None
    return code,height,states,actions


def decode(code,depth):
    if not code or depth==0:
        return ".done"
    k=code%4
    if k==0:
        return f"(.close {(code>>2)-1})"
    if k==1:
        return f"(.derive {(code>>2)%(1<<19)} {decode(code>>21,depth-1)})"
    if k==2:
        v=(code>>2)%128
        n=(code>>9)%64
        s="true" if v>=35 else "false"
        f=f"(some {n})" if n<35 else "none"
        return f"(.fork {s} {v%35} {f} {decode(code>>15,depth-1)})"
    size=(code>>8)%262144
    child=(code>>26)% (1<<size)
    other=code>>(26+size)
    return f"(.takeChoice {(code>>2)%64} {decode(child,depth-1)} {decode(other,depth-1)})"


def main():
    from emit import render
    p=argparse.ArgumentParser()
    p.add_argument("directory",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("keys",nargs="+")
    args=p.parse_args()
    lines=["import SparsePacked","import SparseSeed","","namespace Cage70.Strip.Search",
           "open Cage70.Geometry.RootDistance","","set_option maxRecDepth 100000",
           "set_option maxHeartbeats 0",""]
    for key in args.keys:
        a,b=["true" if c=="1" else "false" for c in key]
        path=args.directory/("seven-"+key+".txt")
        code,height,states,hints=pack(path)
        reference,n,t=render(path)
        assert n==states and t==hints
        assert decode(code,height)==reference
        print(json.dumps({"pattern":key,"states":states,"hints":hints,"height":height,
                          "bits":code.bit_length(),"literal_bytes":len(hex(code)),
                          "trace_sha256":hashlib.sha256(path.read_bytes()).hexdigest(),
                          "literal_sha256":hashlib.sha256(hex(code).encode()).hexdigest()}),flush=True)
        lines += [f"def proof{key} : Script := unpack {height} {hex(code)}","",
                  f"theorem replay{key} : rejects proof{key} (seed {a} {b}) = true := by",
                  "  decide +kernel",f"#print axioms replay{key}","",
                  f"theorem reject{key} {{R : Inc}} (h : Ok R (seed {a} {b})) : False :=",
                  f"  rejects_sound (p := proof{key}) (g := (seed {a} {b}).g)",
                  f"    (a := (seed {a} {b}).req) replay{key} h",f"#print axioms reject{key}",""]
    lines += ["end Cage70.Strip.Search",""]
    args.output.write_text("\n".join(lines))


if __name__=="__main__":
    main()
