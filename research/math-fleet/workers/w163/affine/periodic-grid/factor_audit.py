"""Independent exact linear systems for arbitrary quotient collisions."""
from itertools import combinations
from random import Random
from audit import rank_affine

def solve(A,B,alpha,beta):
    m,n=len(A),len(B); V=m*n; edges={}; rows=[]
    def add(i,j,k,l,c):
        x,y=A[i]^B[j],A[k]^B[l]; assert x!=y
        e=edges.setdefault(tuple(sorted((x,y))),len(edges))
        rows.append(((1<<(i*n+j))^(1<<(k*n+l))^(1<<(V+e)),c))
    for j in range(n):
        for i,k in combinations(range(m),2):add(i,j,k,j,alpha(A[i],A[k]))
    for i in range(m):
        for j,l in combinations(range(n),2):add(i,j,i,l,beta(B[j],B[l]))
    rank=rank_affine(rows); E=len(edges)
    return E,None if rank is None else V+E-rank-1,len(rows)

def test(A,B,r,rng,break_profile=False,consistent_base=False):
    h=1<<r; mask=h-1
    # Common normalized profiles by quotient direction. Independent base bits
    # may give inconsistent quotient problems: the reduction must preserve that.
    al={p:rng.randrange(2) for p in combinations(A,2)}
    be={p:rng.randrange(2) for p in combinations(B,2)}
    if consistent_base:
        globalbits={d:rng.randrange(2) for d in range(1,1<<max(max(A),max(B)).bit_length())}
        al={p:globalbits[p[0]^p[1]] for p in al}; be={p:globalbits[p[0]^p[1]] for p in be}
    diffs={x^y for x,y in list(al)+list(be)}
    profile={d:[0]+[rng.randrange(2) for _ in range(h-1)] for d in diffs}
    P=[0]+[rng.randrange(2) for _ in range(h-1)]; c=rng.randrange(h)
    chi=lambda d:(d&c).bit_count()%2
    Q=[P[d]^chi(d) for d in range(h)]
    def f(x,y,side):
        i,j=sorted((x>>r,y>>r)); d=(x^y)&mask
        if i==j:return (P if side==0 else Q)[d]
        out=(al if side==0 else be)[i,j]^profile[i^j][d]^(chi(d) if side==0 else 0)
        if break_profile and side==0 and (i,j)==next(iter(al)) and d==1:out^=1
        return out
    E0,L0,rows0=solve(A,B,lambda x,y:al[tuple(sorted((x,y)))],lambda x,y:be[tuple(sorted((x,y)))])
    X=[(i<<r)+u for i in A for u in range(h)];Y=[(j<<r)+v for j in B for v in range(h)]
    E,L,rows=solve(X,Y,lambda x,y:f(x,y,0),lambda x,y:f(x,y,1))
    n0=len({i^j for i in A for j in B})
    assert E==E0*h*h+n0*h*(h-1)//2
    if break_profile:assert L is None
    else:assert L==(None if L0 is None else L0+n0*(h-1)),(A,B,r,E0,L0,E,L)
    return L0,L,rows+rows0,n0<len(A)*len(B)

if __name__=='__main__':
    rng=Random(163); counts=dict(tested=0,consistent=0,inconsistent=0,collision_cases=0,equations=0,profile_mismatch=0)
    for dim in (2,3,4):
      for r in (0,1,2,3):
       for k in range(30):
        A=sorted(rng.sample(range(1<<dim),rng.randrange(1,min(5,1<<dim)+1)))
        B=sorted(rng.sample(range(1<<dim),rng.randrange(1,min(5,1<<dim)+1)))
        L0,L,rows,collision=test(A,B,r,rng,consistent_base=k%2==0)
        counts['tested']+=1;counts['consistent' if L is not None else 'inconsistent']+=1
        counts['collision_cases']+=collision;counts['equations']+=rows
    # A=B={0,1}: a horizontal and vertical quotient occurrence share the edge.
    for r in (1,2,3):
      for k in range(10):
        _,_,rows,_=test([0,1],[0,1],r,rng,break_profile=True,consistent_base=True)
        counts['profile_mismatch']+=1;counts['equations']+=rows
    print(counts)
