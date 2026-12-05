"""Translate a positive-RUP proof into pivot-free, independently replayable resolution.
Original row numbers are retained. Each recomputed resolvent may strengthen its
advertised RUP clause. No clause from the generator is accepted as an axiom.
"""
import argparse
from array import array
import gzip
import json
from pathlib import Path


def convert(cnf, lrat):
    originals=[]
    for line in cnf.read_text().splitlines():
        if not line or line[0] in "pc":continue
        row=list(map(int,line.split()))
        assert row[-1]==0
        originals.append(frozenset(row[:-1]))
    clauses=list(originals)
    ids={i+1:i for i in range(len(clauses))}
    reason={}
    last=None
    opener=gzip.open if lrat.suffix==".gz" else open
    with opener(lrat,"rt") as fd:
        for line in fd:
            pieces=line.split()
            if not pieces:continue
            if pieces[1]=="d":
                for id_ in pieces[2:-1]:
                    old=ids.pop(int(id_),None)
                    if old is not None and old>=len(originals):
                        clauses[old]=None
                continue
            numbers=list(map(int,pieces))
            end=numbers.index(0,1)
            target=set(numbers[1:end])
            false=set(target)
            propagated=[]
            start=None
            for hinted in numbers[end+1:-1]:
                assert hinted>0
                j=ids[hinted]
                free=clauses[j]-false
                if not free:
                    start=j
                    break
                assert len(free)==1
                v=next(iter(free))
                assert -v not in false
                false.add(-v)
                propagated.append((v,j))
            assert start is not None
            chain=[start]
            out=set(clauses[start])
            for v,j in reversed(propagated):
                if -v not in out:continue
                assert {x for x in clauses[j] if -x in out}=={v}
                out.remove(-v)
                out.update(clauses[j]-{v})
                chain.append(j)
            assert out<=target
            last=len(clauses)
            ids[numbers[0]]=last
            clauses.append(frozenset(out))
            reason[last]=array('I',chain)
            if not out:break
    assert last is not None and not clauses[last]
    closure={last}
    for j in range(last,len(originals)-1,-1):
        if j in closure:closure.update(reason[j])
    n=len(originals)
    live=sorted(x for x in closure if x>=n)
    lut={x:n+i for i,x in enumerate(live)}
    chains=[[lut[y] if y>=n else y for y in reason[x]] for x in live]
    result={"original_rows":n,"replayed_learned":len(live),"used_input_rows":sum(i<n for i in closure),
            "resolutions":sum(len(c)-1 for c in chains),"longest_chain":max(map(len,chains))}
    return chains,result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for f in ("cnf","lrat","out"):p.add_argument(f,type=Path)
    a=p.parse_args()
    chains,stats=convert(a.cnf,a.lrat)
    a.out.write_bytes(gzip.compress(json.dumps(chains,separators=(",",":")).encode(),mtime=0))
    print(json.dumps(stats))
