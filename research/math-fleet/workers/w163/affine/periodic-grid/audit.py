"""Exact GF(2) consistency/rank for the repeated-sum mixed grid."""
from itertools import combinations
from random import Random

def rank_affine(rows):
    piv={}
    for x,b in rows:
        while x:
            i=x.bit_length()-1
            if i not in piv:
                piv[i]=(x,b); break
            y,c=piv[i]; x^=y; b^=c
        else:
            if b: return None
    return len(piv)

def test(a,b,r,seed,break_character=False,break_profile=False):
    rng=Random(seed); h=1<<r; mask=h-1
    # Quotient sets use independent coordinate blocks, so i+j is injective.
    A=[(i*h+u) for i in range(a) for u in range(h)]
    shift=max(1,(a-1).bit_length())+r
    B=[(j<<shift)+v for j in range(b) for v in range(h)]
    p=[0]+[rng.randrange(2) for _ in range(h-1)]
    chi=rng.randrange(h)
    q=[p[d]^((d&chi).bit_count()%2) for d in range(h)]
    if break_character:q[1]^=1
    def primitive(X,profile,step,broken):
        vals={}
        def f(x,y):
            i,j=sorted((x>>step,y>>step)); d=(x^y)&mask
            if i==j: return profile[d]^int(broken and i==1 and d==1)
            k=(i,j,d)
            if k not in vals: vals[k]=rng.randrange(2)
            return vals[k]
        return f
    alpha=primitive(A,p,r,break_profile); beta=primitive(B,q,shift,False)
    m=len(A); n=len(B); V=m*n; edgeids={}; rows=[]
    def edge(i,j,k,l,off):
        x=A[i]^B[j]; y=A[k]^B[l]; key=tuple(sorted((x,y)))
        assert x!=y
        e=edgeids.setdefault(key,len(edgeids)); rows.append(((1<<(i*n+j))^(1<<(k*n+l))^(1<<(V+e)),off))
    for j in range(n):
        for i,k in combinations(range(m),2):edge(i,j,k,j,alpha(A[i],A[k]))
    for i in range(m):
        for j,l in combinations(range(n),2):edge(i,j,i,l,beta(B[j],B[l]))
    E=b*(a*(a-1)//2)*h*h+a*(b*(b-1)//2)*h*h+a*b*h*(h-1)//2
    assert len(edgeids)==E
    rank=rank_affine(rows)
    if break_character or break_profile:
        assert rank is None, (a,b,r,seed,rank)
    else:
        assert rank is not None
        # Projection to graph bits has one-dimensional kernel (constant potential).
        assert V+E-rank-1==a*b*h-1,(a,b,r,seed,rank)
    return len(rows)

if __name__=='__main__':
    cases=rows=bad=0
    for a in range(1,5):
      for b in range(1,5):
       for r in range(4):
        for seed in range(5):
         rows+=test(a,b,r,seed);cases+=1
    for a,b in [(1,1),(2,3),(3,2),(4,4)]:
      for r in (2,3):
       for seed in range(5):
        rows+=test(a,b,r,seed,break_character=True);bad+=1
        if a>1:rows+=test(a,b,r,seed,break_profile=True);bad+=1
    print(dict(compatible_cases=cases,incompatible_cases=bad,equations=rows))
