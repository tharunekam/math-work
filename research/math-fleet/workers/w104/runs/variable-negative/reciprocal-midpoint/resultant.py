"""Derive the midpoint trace-one eliminant as a binary polynomial determinant."""
from pathlib import Path
from collections import Counter
from functools import reduce
from operator import xor
import json
# Tuples represent powers of c, C, A=r^2+r+1 and B=R^2+R+1.
P=[(2,8,2,0),(2,0,2,0),(2,6,1,0),(2,2,1,0),(10,2,0,0),(2,2,0,0),(1,6,0,0),(1,2,0,0),(0,4,0,0),(0,0,0,0)]
Q=[(4,4,1,0),(4,0,1,0),(8,2,0,1),(0,2,0,1),(8,1,0,0),(3,4,0,0),(3,0,0,0),(2,6,0,0),(2,2,0,0),(0,1,0,0)]
def shifts(terms):
    return [(j,i+(a<<7)+(b<<12)) for i,j,a,b in terms]
def calc():
    det={0:1}
    for f,offset in [*((P,i) for i in range(6)),*((Q,i) for i in range(8))]:
        nxt={}
        for mask,d in det.items():
            if d==0:continue
            for j,k in shifts(f):
                bit=1<<(offset+j)
                if mask&bit:continue
                dest=mask|bit
                nxt[dest]=nxt.get(dest,0)^(d<<k)
        det=nxt
    h=det[(1<<14)-1]; terms=[]
    while h:
        v=(h&-h).bit_length()-1
        terms.append((v&127,(v>>7)&31,v>>12));h^=1<<v
    return terms
if __name__=='__main__':
    d=calc();print(len(d),min(i for i,a,b in d),max(i for i,a,b in d),max(a for i,a,b in d),max(b for i,a,b in d))
    (Path(__file__).parent/'resultant.json').write_text(json.dumps(d)+'\n')
def divide(poly, divisor):
    q=0
    while poly.bit_length()>=divisor.bit_length():
        d=poly.bit_length()-divisor.bit_length()
        poly ^= divisor<<d
        q ^= 1<<d
    assert poly==0
    return q
def reduced(terms):
    from collections import defaultdict
    rows=defaultdict(int)
    for i,a,b in terms:rows[a,b]^=1<<i
    output=[]
    for (a,b),p in rows.items():
        q=divide(p,(1<<40)|(1<<8))
        while q:
            d=(q&-q).bit_length()-1
            q^=1<<d;output.append((d,a,b))
    return sorted(output)
if __name__=='__main__':
    rows=reduced(calc());print('reduced',len(rows),max(x for x,a,b in rows))
    (Path(__file__).parent/'coefficients.inc').write_text(',\n'.join('{%d,%d,%d}'%row for row in rows)+'\n')
