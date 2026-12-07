"""Enumerate each odd cactus forest by attaching a bridge or a pendant odd cycle."""
from pathlib import Path
from collections import Counter
import subprocess
import tempfile
import json, sys

def info(n,blocks):
    at=[[] for _ in range(n)]
    for i,b in enumerate(blocks):
        for v in b:at[v].append(i)
    def rooted(v,parent):
        branches=[]
        for i in at[v]:
            if i==parent:continue
            b=blocks[i];k=b.index(v)
            tail=b[k+1:]+b[:k]
            children=tuple(rooted(w,i) for w in tail)
            branches.append((len(b),min(children,children[::-1])))
        return tuple(sorted(branches))
    visited=set();components=[]
    for v in range(n):
        if v in visited:continue
        comp={v};todo=[v]
        while todo:
            x=todo.pop()
            for i in at[x]:
                for y in blocks[i]:
                    if y not in comp:comp.add(y);todo.append(y)
        visited|=comp;components.append(min(rooted(w,-1) for w in comp))
    deg=[sum(1 if len(blocks[i])==2 else 2 for i in at[v]) for v in range(n)]
    return tuple(sorted(components)),deg

def forests(n,c,r):
    levels={k:{} for k in range(c,n+1)};levels[c][()]=()
    for k in range(c,n):
        for blocks in levels[k].values():
            _,d=info(k,blocks)
            used=sum(len(b)>2 for b in blocks)
            for length in (2,3,5,7):
                if used+(length>2)>r or k+length-1>n:continue
                if k+length-1+2*(r-used-(length>2))>n:continue
                for v in range(k):
                    if d[v]+(1 if length==2 else 2)>4:continue
                    cand=blocks+((v,*range(k,k+length-1)),)
                    sig,_=info(k+length-1,cand)
                    levels[k+length-1].setdefault(sig,cand)
    return [bs for bs in levels[n].values() if sum(len(b)>2 for b in bs)==r]

def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default="g++")
    parser.add_argument("--work-dir", type=Path, default=None)
    args = parser.parse_args()
    records=[]
    for h in (1,2): # edges of H; H has four vertices
        for c in (2,3):
            if 3*c+2*h>11:continue
            r=h+c-1
            for bs in forests(9,c,r):
                edges=[]
                for b in bs:
                    if len(b)==2:edges.append(list(b))
                    else:edges.extend([b[i],b[(i+1)%len(b)]] for i in range(len(b)))
                records.append(dict(high_edges=h,components=c,blocks=bs,edges=edges))
    counts = Counter((r["high_edges"], r["components"]) for r in records)
    assert counts == {(1, 2):47, (1, 3):3, (2, 2):7}
    rows = []
    for i, r in enumerate(records):
        values = [i, r["high_edges"], len(r["edges"])]
        values.extend(v for pair in r["edges"] for v in pair)
        rows.append(" ".join(map(str, values)))
    with tempfile.TemporaryDirectory(dir=args.work_dir) as directory:
        program = Path(directory) / "check"
        source = Path(__file__).with_name("cactus_colour_check.cpp")
        subprocess.run([args.compiler, "-O3", "-std=c++20", str(source), "-o", str(program)], check=True)
        result = subprocess.run([program], input="\n".join(rows)+"\n", capture_output=True, text=True, check=True)
    summary = [list(map(int, row.split())) for row in result.stdout.splitlines()]
    assert len(summary) == 64
    sums = [sum(row[i] for row in summary) for i in range(3, 7)]
    assert sums == [822763, 822763, 0, 0], sums
    print(f"{len(records)} low-forest shapes, {len(summary)} high/low shape pairs")
    print(f"{sums[0]} assignments, {sums[1]} greedy extensions with all witness edges checked")


if __name__ == "__main__":
    main()
