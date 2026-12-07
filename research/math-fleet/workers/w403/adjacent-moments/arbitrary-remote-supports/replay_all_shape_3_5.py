"""Independent exhaustive all-shape factorial scan in unbounded Python integer arithmetic."""
from bisect import bisect_left,bisect_right
from functools import lru_cache
from itertools import combinations
from math import factorial
import json

BITS=88
E=46
G=1<<BITS
V=1<<E
TERMINAL=13_333_335


def moments(xs):
    c=[1]
    for t in xs:
        c.append(0)
        for j in range(len(c)-1,0,-1):
            c[j]+=t*c[j-1]
    return c


def build():
    rows=[]
    for n in (3,5):
        p=n+2
        for size in range(n):
            for marks in combinations(range(1,E+1),size):
                e=moments([V>>i for i in marks])
                num=sum(factorial(p-i)*z<<(E*(size-i)) for i,z in enumerate(e))
                mask=sum(1<<i for i in marks)
                for k in ((5,6) if n==3 else (11,)):
                    c=(num<<BITS)>>(1+k+E*size)
                    rows.append((c,n,mask,k))
    rows.sort()
    return rows


@lru_cache(maxsize=45_000)
def decoded(mask):
    xs=[i for i in range(1,E+1) if mask>>i&1]
    co=moments([1<<i for i in xs])
    target=sum(z*factorial(2+j)//2 for j,z in enumerate(co))
    weights=[1]
    selected=[]
    while True:
        old=sum(factorial(j)*z for j,z in enumerate(weights))
        diff=(target-old)% (2*V)
        if not diff:
            break
        e=(diff&-diff).bit_length()-1
        assert not selected or e>selected[-1]
        selected.append(e)
        weights.append(0)
        for j in range(len(weights)-1,0,-1):
            weights[j]+=weights[j-1]<<e
    vs=[V>>e for e in selected]
    first=sum(vs)
    second=(first*first-sum(t*t for t in vs))//2
    return first,second


def run():
    rows=build()
    centers=[r[0] for r in rows]
    z=G
    broad={3:0,5:0}
    left=[]
    for m in range(2,TERMINAL+1):
        v=z*m
        k=v.bit_length()-1-BITS
        z=(v+(1<<k)-1)>>k
        if m<2003 or not m%2:
            continue
        lo=z-3*m
        # The omitted exceptional mass is <=1/V. Every target center multiplier <=2.
        err=2*(G//V)+1
        start=bisect_left(centers,lo-err)
        stop=bisect_right(centers,z+(z+m-2)//(m-1))
        for i in range(start,stop):
            c,n,mask,phase=rows[i]
            broad[n]+=1
            try:
                first,second=decoded(mask)
            except Exception as exc:
                raise ValueError([m,n,mask]) from exc
            den=V*V*m*(m-1)
            down=den+first*V*(m-1)+second
            up=down+V*m+(V*V+m-1)//m
            if lo*down>(c+err)*den or z*up<c*den:
                continue
            left.append([n,m,mask,phase])
    print(json.dumps(dict(precision=BITS,prefix_cut=E,templates={n:sum(1 for row in rows if row[1]==n) for n in (3,5)},
                          tested=(TERMINAL-2003)//2+1,coarse=broad,refinement=left),sort_keys=True,indent=2))


if __name__=='__main__':
    run()
