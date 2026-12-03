"""Exact obstruction to covering [0,W) by aligned h=3 centers, independent of start."""
from itertools import combinations,combinations_with_replacement
from time import monotonic
import sys

def cover(s,W,limit=3000000):
    pats={sum(x) for i in range(3) for x in combinations([1<<b for b in range(s)],i)}
    forbidden={a-b for a in pats for b in pats if a>b}
    residual=sorted({sum(x) for i in range(3) for x in combinations_with_replacement([1<<b for b in range(s+1)],i)})
    # Normalized center can sit anywhere before its target, including the old center B.
    cv={}
    for t in range(W):
        for e in residual:
            c=t-e;cv[c]=cv.get(c,0)|(1<<t)
    ctr=sorted(cv);pos={c:i for i,c in enumerate(ctr)}
    cs=[cv[c] for c in ctr];co=[];tn=[0]*W
    for i,c in enumerate(ctr):
        b=1<<i
        for d in forbidden:
            for u in (c-d,c+d):
                if u in pos:b|=1<<pos[u]
        co.append(b)
        m=cs[i]
        while m:
            t=m&-m;m-=t;tn[t.bit_length()-1]|=1<<i
    ns=0
    def rec(left,av):
        nonlocal ns
        ns+=1
        if ns>limit:raise ValueError('limit')
        if not left:return ()
        m=left;k=10**9
        while m:
            t=m&-m;m-=t;p=tn[t.bit_length()-1]&av;xp=p.bit_count()
            if xp==0:return None
            if xp<k:k=xp;best=p
        # Try richest cover first for feasible models, exhaustive otherwise.
        while best:
            b=best&-best;best-=b;i=b.bit_length()-1
            ans=rec(left&~cs[i],av&~co[i]);
            if ans is not None:return (ctr[i],)+ans
        return None
    try:return rec((1<<W)-1,(1<<len(ctr))-1),ns
    except ValueError:return 'limit',ns

if __name__=='__main__':
    s,W=map(int,sys.argv[1:3]);tm=monotonic();ans,n=cover(s,W,int(sys.argv[3]) if len(sys.argv)>3 else 3000000);print(s,W,ans,n,monotonic()-tm)
