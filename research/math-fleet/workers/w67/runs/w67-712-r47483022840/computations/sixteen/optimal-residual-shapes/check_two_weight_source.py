"""Independently expand every template's raw ordinary edges and directed words."""

import argparse
from collections import Counter
import hashlib
from itertools import combinations, permutations
import json
from pathlib import Path
from two_weight_residual import INDEX, TRIPLES, TRANSFORMS, rebase, transforms


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("ordinary",type=Path)
    ap.add_argument("rows",type=Path)
    ap.add_argument("certificate",type=Path)
    args=ap.parse_args()
    cert=json.loads(args.certificate.read_text())
    words=args.ordinary.read_text().splitlines()
    tensors=Counter({tuple(v["tensor"]):v["frequency"] for v in cert["records"]})
    actual=Counter()
    n=15
    triples=list(combinations(range(n),3))
    slots={z:INDEX[tuple(sorted(z))] for z in __import__("itertools").product(range(3),repeat=3)}
    multiplicity=[len(set(permutations(t))) for t in TRIPLES]
    for line in args.rows.read_text().splitlines():
        ix,*rows=map(int,line.split())
        words3 = [(t,6) for t,b in zip(triples,words[ix],strict=True) if b=="1"]
        words3 += [((i,i,j),3) for i in range(n) for j in range(n) if rows[i]>>j & 1]
        for a,b in combinations(range(n),2):
            v=[2]*n
            v[a]=0;v[b]=1
            C=[0]*10
            for (i,j,k),count in words3:
                C[slots[v[i],v[j],v[k]]]+=count
            g=tuple(30*13**3 - 9*c*13**(3-t.count(2))*(6//m)
                for c,t,m in zip(C,TRIPLES,multiplicity))
            gswap=tuple(g[INDEX[tuple(sorted(({0:1,1:0,2:2}[i] for i in t)))]] for t in TRIPLES)
            norm=min(g,gswap)
            actual[norm]+=1
    expected=Counter()
    for g,freq in tensors.items():
        gswap=tuple(g[INDEX[tuple(sorted(({0:1,1:0,2:2}[i] for i in t)))]] for t in TRIPLES)
        expected[min(g,gswap)]+=freq
    assert actual==expected
    points=((1,0,0),(0,1,0),(0,2,13),(0,0,1),(2,0,13))
    starting=transforms(points,((0,1,2),(2,0,4),(2,4,3)))
    nodes=depth=equal_cases=equal_forms=0
    for tensor,freq in tensors.items():
        rays=((0,2,13),(2,0,13))
        if any(sum(tensor[k]*multiplicity[k]*v[i]*v[j]*v[l] for k,(i,j,l) in enumerate(TRIPLES))==0 for v in rays):
            equal_forms+=1;equal_cases+=freq
        todo=[(rebase(tensor,m),0) for m in starting]
        while todo:
            g,d=todo.pop(); nodes+=1; depth=max(depth,d)
            if min(g)>=0: continue
            if d>=3:raise ValueError("kernel certificate exceeds three refinements")
            todo.extend((rebase(g,m),d+1) for m in TRANSFORMS)
    print(json.dumps({"source_sha256":hashlib.sha256(args.certificate.read_bytes()).hexdigest(),
        "full_expansions":sum(actual.values()),"distinct_unordered_tensors":len(actual),
        "three_cone_nodes":nodes,"depth":depth,"equality_forms":equal_forms,"equality_cases":equal_cases},
        indent=2))


if __name__=="__main__":
    main()
