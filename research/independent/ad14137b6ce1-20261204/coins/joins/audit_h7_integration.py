"""Independent two-dimensional budget replay of the height-seven receipt."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path
import json

from finite_height_seven import rooms


HERE=Path(__file__).resolve().parent
M=6
N=M+1
ALL=(1<<(N*N))-1
NOT_LAST_NEG=sum(((1<<M)-1)<<(N*p) for p in range(N))


def quadrant(p,n):
    return sum(((1<<N)-(1<<n))<<(N*i) for i in range(p,N))


def box(p,n):
    return sum(((1<<(n+1))-1)<<(N*i) for i in range(p+1))


@cache
def bounds(x,y):
    return box(x,y), sum(1<<(N*p+y) for p in range(N)), ((1<<N)-1)<<(N*x)


@cache
def odd(left,right,x,y):
    # Bit (p,n) means existence within the two coordinate budgets.
    # On adding a digit filter to the actual caps, then close upwards
    # again for callers asking about larger comparison budgets.
    valid, right_edge, top_edge=bounds(x,y)
    z=((left << N) | ((right & NOT_LAST_NEG) << 1)) & valid
    edge=z & right_edge
    for n in range(1,M-y+1):
        z |= edge << n
    edge=z & top_edge
    for p in range(1,M-x+1):
        z |= edge << (N*p)
    return z


@cache
def bad_count(caps):
    layer={(ALL,quadrant(1,0)):1}
    for x,y in caps:
        nxt=Counter()
        for (left,right),num in layer.items():
            k=odd(left,right,x,y)
            nxt[left,k]+=num
            nxt[k,right]+=num
        layer=nxt
    assert sum(layer.values())==1<<len(caps)
    return sum(num for (left,_),num in layer.items() if not left)


def main():
    rr=rooms()
    def lower(q,j):
        if q<=2:
            return F(0)
        if j<min(rr[q]):
            return F(9)
        old=rr[q][min(max(rr[q]),j)]
        return min(old,F(3,64)) if 64*q<=7*j else old
    for q in range(3,7):
        assert all(lower(q,j)>=lower(q,j+1) for j in range(min(rr[q]),128))
    receipt=json.loads((HERE/'height-seven-receipt.json').read_bytes())
    rows=receipt['rooms']
    future=F(3,64)
    tests=0
    for s in range(63,21,-1):
        item=rows[str(s)]
        B=1<<s
        W=int(item['W'])
        kind=item['kind']
        drop=max(lower(q,s-6+q) for q in range(3,7))
        if kind=='fingerprint':
            mr=sum((7-i)*comb(s,i) for i in range(7))
            assert W==(4**13-1)//3+2*mr*mr+1
            reserve=F(0)
        elif kind=='actual':
            reserve=F(item['reserve'])
            assert int(item['upper'])<W
        else:
            l=item['l']
            if kind=='allcaps':
                caps=((6,6),)*l
                reserve=F(1<<(l+1),B)+max(lower(q,s-l+q-1) for q in range(3,7))
            else:
                assert kind=='actualcaps'
                reserve=F(item['reserve'])
                cs=[]
                for e in reversed(range(l)):
                    vals=[]
                    for top in (l+1,l):
                        good=[q<=s-e and F(1<<top,B)+lower(q,s-e)<reserve for q in range(1,7)]
                        vals.append(next((i for i,v in enumerate(good) if not v),6))
                    cs.append(tuple(vals))
                caps=tuple(cs)
            assert bad_count(caps)==item['bad'],s
            assert int(item['upper'])<W
            tests+=1
        future=F(W+128,B)+max(future,drop,reserve)
        assert future==F(item['room']),s
    assert future==F(2582506491,2684354560)<F(98,100)
    print(f"{tests} cap rows match the independent 49-budget encoding; all 42 room recurrences match.")


if __name__=='__main__':
    main()
