"""Replay the nine exact signature-specific first gaps in the finite reduction."""
from functools import cache
from pathlib import Path
import json

@cache
def fib(n):
    if n < 2:
        return n
    return fib(n-1)+fib(n-2)

def window(sig, smax, tmax):
    cells = {}
    for s in range(2, smax+1):
        for t in range(2, tmax+1):
            if [fib(s)%2, fib(t)%2] == sig:
                cells.setdefault(fib(s)+fib(t)**2, [s,t])
    return cells

def verify(row):
    source, target, d = row["from"],row["to"],row["distance"]
    parity = (sum(source)+sum(target))%2
    assert parity == row["compatible_parity"] == d%2
    assert d>0 and d not in [fib(j) for j in range(11)] and d<fib(10)
    left,right = window(source,26,13),window(target,26,13)
    m = row["modulus"]
    left_res,right_res = {x%m for x in left},{x%m for x in right}
    assert sorted(left_res)==row["left_classes"] and sorted(right_res)==row["right_classes"]
    assert all((r+d)%m not in right_res for r in left_res)
    assert all(any((x+d)%k in {y%k for y in right} for x in left) for k in range(1,m))
    first = parity or 2
    assert [w[0] for w in row["witnesses"]]==list(range(first,d,2))
    for j,s,t,b,u in row["witnesses"]:
        assert min(s,t,b,u)>=2 and max(s,t,b,u)<=row["witness_max_index"]
        assert [fib(s)%2,fib(t)%2]==source and [fib(b)%2,fib(u)%2]==target
        assert fib(s)+fib(t)**2+j==fib(b)+fib(u)**2
    print(f'{source} -> {target}: first {d}, {len(row["witnesses"])} smaller witnesses; modulus {m}')

if __name__=="__main__":
    rows = json.loads((Path(__file__).parent/"signature-gaps.json").read_text())
    sigs = [(1,1),(1,0),(0,1)]
    assert [(tuple(r["from"]),tuple(r["to"])) for r in rows]==[(a,b) for a in sigs for b in sigs]
    for row in rows:
        verify(row)
