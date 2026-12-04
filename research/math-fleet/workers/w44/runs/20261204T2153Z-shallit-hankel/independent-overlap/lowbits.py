"""Least-significant-digit overlap test with ordinary carries and a borrow."""

from itertools import product
import json
from pathlib import Path


IMAGES = ((1,2), (2,3), (1,4), (3,2))
DIGITS = tuple(product((0,1), repeat=2))
STATES = tuple(product((0,1), (0,1,2), (0,1), range(1,5), range(1,5)))
INDEX = {s:i for i,s in enumerate(STATES)}
START = sum(1 << INDEX[0,0,0,x,y] for x,y in product(range(1,5), repeat=2) if x != y)
# The terminal high parts are the two remaining carries, at most 1 and 2.
TOP = (1,2,2)
END = sum(1 << i for i,(a,b,borrow,x,y) in enumerate(STATES)
          if borrow == 0 and x == TOP[a] and y == TOP[b])


def transitions(k,d):
    table = []
    for a,b,borrow,x,y in STATES:
        mask = 0
        for j in (0,1):
            pa,ra = divmod(k + j + a, 2)
            pb,rb = divmod(k + d + j + b, 2)
            nb = int(d < j + borrow)
            for i,ab in enumerate(IMAGES,1):
                if ab[ra] != x:
                    continue
                for h,cd in enumerate(IMAGES,1):
                    if cd[rb] == y:
                        mask |= 1 << INDEX[pa,pb,nb,i,h]
        table.append(mask)
    return table


TR = [transitions(k,d) for k,d in DIGITS]


def advance(mask, i):
    out = 0
    while mask:
        bit = mask & -mask
        out |= TR[i][bit.bit_length()-1]
        mask -= bit
    return out


def solve():
    todo = [(START,False)]
    antichain = [[START],[]]
    visited = 0
    for s,p in todo:
        if s not in antichain[p]:
            continue
        if p and not s & END:
            raise ValueError("Positive period with no mismatch")
        for i,(_,d) in enumerate(DIGITS):
            visited += 1
            t=advance(s,i); f=bool(p or d)
            if any(u & t == u for u in antichain[f]):
                continue
            antichain[f] = [u for u in antichain[f] if t & u != t] + [t]
            todo.append((t,f))
    assert any(u & START == u for u in antichain[0])
    for p, row in enumerate(antichain):
        for s in row:
            assert not p or s & END
            for i,(_,d) in enumerate(DIGITS):
                t = advance(s,i)
                assert any(u & t == u for u in antichain[bool(p or d)])
    return {"digits":"LSBF","states":len(STATES),"construction_transitions":visited,
            "closure_edges":4*sum(map(len,antichain)),
            "invariant":[[hex(s) for s in row] for row in antichain]}


if __name__ == "__main__":
    result=solve()
    Path(__file__).with_name("lowbits-invariant.json").write_text(
        json.dumps(result,separators=(",",":"))+"\n")
    print({k:v for k,v in result.items() if k!="invariant"})
    print("sizes",list(map(len,result["invariant"])))
