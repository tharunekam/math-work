"""Reconstruct the actual signed upper tail from a small set of vector marginals.

The original signed groups can have arbitrary composite levels. The reconstructed candidate search uses
only the projected histograms. The physical input supplies those histograms and
an independent comparison after reconstruction.
"""
import json
import sys
from collections import Counter


def prime(p):
    return p >= 3 and p % 2 == 1 and all(p % j for j in range(3, int(p**.5)+1, 2))


def direction_count(m, p):
    for k in range(3, p+2):
        if (m-1)*(m-2)*2 < k*(k-1)*(k-2):
            return k
    return None


def apply(A, v, p):
    a,b,c,d=A
    x,y=v
    return (a*x+b*y)%p, (c*x+d*y)%p


def solve_marginals(p, directions, projected, residue=None, step=1):
    m=sum(projected[0].values())
    # First two basis vectors determine a matrix on the supplied pair of images.
    candidates=[]
    incidence=[]
    cells={}
    for i,hist in enumerate(projected):
        for u,amount in hist.items():
            cells[i,u]=len(cells)
    demand=[amount for hist in projected for amount in hist.values()]
    for (a,c) in projected[0]:
        for (b,d) in projected[1]:
            if (a*d-b*c)%p!=1:continue
            A=(a,b,c,d)
            if residue is not None and any((x-y)%step for x,y in zip(A,residue)):continue
            hits=[cells.get((i,apply(A,v,p))) for i,v in enumerate(directions)]
            if None in hits:continue
            candidates.append(A)
            incidence.append(hits)
    vertices=[[] for _ in demand]
    for i,hits in enumerate(incidence):
        for j in hits:vertices[j].append(i)
    calls=0
    def search(state):
        nonlocal calls
        calls+=1
        while True:
            changed=False
            best=None
            for j,edges in enumerate(vertices):
                need=demand[j]-sum(state[i]==1 for i in edges)
                unknown=[i for i in edges if state[i]==-1]
                if need<0 or need>len(unknown):return None
                if not unknown:continue
                if need==0 or need==len(unknown):
                    fixed=int(need!=0)
                    for i in unknown:state[i]=fixed
                    changed=True
                elif best is None or len(unknown)<len(best):
                    best=unknown
            if changed:continue
            if best is None:
                result={candidates[i] for i,t in enumerate(state) if t==1}
                assert len(result)==m
                return result
            pivot=best[0]
            for bit in (0,1):
                clone=state.copy();clone[pivot]=bit
                answer=search(clone)
                if answer is not None:return answer
            return None
    answer=search([-1]*len(candidates))
    if answer is None:raise ValueError('unrealizable marginals')
    return answer,len(candidates),calls


def neighborhood(A,p):
    a,b,c,d=A
    for Y in [A,(-c,-d,a,b),(c,d,-a,-b),(a+c,b+d,c,d),(a-c,b-d,c,d),
              (b,-a,d,-c),(-b,a,-d,c),(a,b+a,c,d+c),(a,b-a,c,d-c)]:
        yield tuple(x%p for x in Y)


def check(p,rank,D,j,X):
    k=direction_count(len(X),p)
    if not k:return None
    directions=[(1,0),(0,1)]+[(1,i) for i in range(1,k-1)]
    assert len(set(directions))==k
    projected=[Counter(apply(A,v,p) for A in X) for v in directions]
    recovered,candidates,calls=solve_marginals(p,directions,projected)
    assert recovered==X
    closed={Y for A in recovered for Y in neighborhood(A,p)}
    outside=len(closed)-len(X)
    assert outside<=rank[j-1]
    return dict(n=p,j=j,D=D,mass=len(X),k=k,candidates=candidates,searchCalls=calls,
                lower=outside,sphere=rank[j],previous=rank[j-1],certificate=outside>=rank[j])


def data(path):
    for line in open(path):
        a=json.loads(line);p=a['n']
        if p<3:continue
        if 'selected' in a:
            rank=a['rank'];D=len(rank)-1;X=set()
            layers={}
            for j,*A in a['selected']:layers.setdefault(j,[]).append(tuple(A))
            for j in range(D,a['j']-1,-1):
                X.update(layers.get(j,[]))
                assert len(X)==sum(rank[j:])
                yield p,rank,D,j,X
        else:
            rank=a['signed'];D=len(rank)-1;X=set(map(tuple,a['terminal']))
            assert len(X)==rank[-1]
            yield p,rank,D,D,X



def factors(n):
    for p in range(2,n+1):
        if n%p or (p!=2 and not prime(p)):continue
        q=p
        while n%(q*p)==0:q*=p
        yield p,q

def collective(n,rank,D,j,X):
    best=None
    for p,q in factors(n):
        m=n//p
        grouped={}
        for A in X:
            coarse=tuple(a%m for a in A)
            grouped.setdefault(coarse,set()).add(tuple(a%q for a in A))
        masses=[len(xs) for xs in grouped.values()]
        k=direction_count(max(masses),p) if p>2 else (3 if max(masses)<(4 if q>2 else 3) else None)
        if k is None:continue
        score=(k,-p)
        if best is None or score<best[0]:best=score,p,q,m,grouped
    if best is None:return None
    (k,_),p,q,m,grouped=best
    dirs=[(1,0),(0,1)]+[(1,i) for i in range(1,k-1)]
    good=set()
    candidates=calls=0
    from math import gcd
    h=gcd(m,q)
    a=m//h
    b=q//h
    ai=pow(a,-1,b)
    for coarse,actual in grouped.items():
        projected=[Counter(apply(A,v,q) for A in actual) for v in dirs]
        answer,uncertain,visits=solve_marginals(q,dirs,projected,coarse,h)
        candidates+=uncertain;calls+=visits
        for M in answer:
            assert all((v-u)%h==0 for u,v in zip(coarse,M))
            good.add(tuple(u+m*(((v-u)//h*ai)%b) for u,v in zip(coarse,M)))
    assert good==X
    closed={B for A in good for B in neighborhood(A,n)}
    lower=len(closed)-len(X)
    assert lower<=rank[j-1]
    return dict(n=n,j=j,D=D,mass=len(X),p=p,q=q,coarse=m,k=k,slices=len(grouped),
                maxSlice=max(map(len,grouped.values())),candidates=candidates,searchCalls=calls,
                lower=lower,sphere=rank[j],previous=rank[j-1],certificate=lower>=rank[j])

if __name__=='__main__':
    seen=set()
    for path in sys.argv[1:]:
        for n,rank,D,j,X in data(path):
            if (n,j) in seen:continue
            seen.add((n,j))
            result=collective(n,rank,D,j,X)
            if result:print(json.dumps(result,separators=(',',':')),flush=True)
