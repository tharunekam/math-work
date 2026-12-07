import collections, functools, fractions, itertools, math, sys, glob
from functools import lru_cache

@lru_cache(None)
def first(u,v):
    a,b,c,d = u
    A,B,C,D = v
    by=collections.defaultdict(lambda: collections.Counter())
    def cross(a,b,c,d,A,B,C,D,sgn):
        for si,us in ((0,1),(1,-2),(2,1)):
            for ri,vs in ((0,1),(1,2),(2,1)):
                by[b+si*d+D+ri*B][a+si*c+C+ri*A] += sgn*us*vs
    cross(a,b,c,d,A,B,C,D,1)
    cross(A,B,C,D,a,b,c,d,-1)
    for y in sorted(by):
        t={i:n for i,n in by[y].items() if n}
        if t:
            co=[t.get(i,0) for i in range(min(t),max(t)+1)]
            for root in (1,-1):
                while len(co)>1 and sum(x*root**i for i,x in enumerate(co))==0:
                    out=[co[-1]]
                    for k in co[-2:0:-1]:out.append(k+root*out[-1])
                    co=out[::-1]
            if co[-1]<0:co=[-x for x in co]
            return tuple(co)
    return ()

def same(p,q,row):
    def mon(a,b):return fractions.Fraction(p)**a*fractions.Fraction(q)**b
    rr,ss=mon(*row[:2]),mon(*row[2:])
    return (ss-1)**2*rr/((rr+1)**2*ss)
def load(path):
    lines=open(path).read().splitlines()
    out=[]
    for line in lines[1:]:
        l=list(map(int,line.split()));assert len(l)==24
        out.append(tuple(tuple(l[i:i+4]) for i in range(0,24,4)))
    return out

def quick(rows):
    assert len(set(same(2,3,r) for r in rows))>1
    polys=set(first(u,v) for u,v in itertools.combinations(rows,2));polys.discard(())
    for f in polys:
        if len(f)==1 and f[0] in (1,2,3,4,6,8,9,12,16):return True
    return False

if __name__=='__main__':
    for f in sorted(glob.glob('six-*-*.txt')):
        rows=load(f)
        if rows:print(f,len(rows),sum(quick(x) for x in rows),flush=True)
