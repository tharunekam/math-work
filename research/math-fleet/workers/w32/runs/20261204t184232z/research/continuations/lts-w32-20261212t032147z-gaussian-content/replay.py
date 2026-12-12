"""Separate Python/SymPy replay, using the observed prime blocks rather than JS search."""
from collections import Counter, defaultdict
from itertools import product
from math import gcd, prod
import json
from sympy import isprime
from sympy.polys.domains import ZZ_I

GRID = [
    (3, 3, 364, [[17, 29], [337, 349], [3533, 3541]]),
    (4, 2, 128, [[5, 13], [173, 181], [1861, 1873], [18773, 18793, 18797]]),
    (3, 4, 192, [[37, 41], [457, 461], [4657, 4673]]),
    (4, 3, 192, [[17, 29], [337, 349], [3533, 3541], [35461, 35509, 35521]]),
]
TAG = [
    ([(5, 13)], 2, 3, [[151841, 154181], [1545701, 1547261]]),
    ([(5, 29)], 3, 2, [[334661, 335821], [3365161, 3365741], [33663781, 33667261, 33667841]]),
    ([(5, 13)], 4, 2, [[66821, 67601], [679381, 680161], [6805501, 6806021, 6806801], [68071121, 68071901, 68072161, 68072681, 68073461]]),
    ([(5, 13), (17, 29)], 3, 2, [[16432035101, 16432547821], [164326888181, 164328554521], [1643287339721, 1643290800581, 1643290928761]]),
]

def grid(g, m, n):
    A, B = [], []
    for w in product(product(range(m), repeat=2), repeat=g):
        out = (B if sum(x+y for x,y in w) % 2 else A)
        out.append((w, (), 0))
    n = min(n, len(A), len(B))
    return [A[i*len(A)//n] for i in range(n)], [B[i*len(B)//n] for i in range(n)]

def tags(groups, g, k, control):
    ps = sum((list(pair) for pair in groups), [])
    T = prod(ps)
    A, B = [], []
    for t in range(2**len(groups)):
        bit = [(t >> j) & 1 for j in range(len(groups))]
        a = tuple(v for b in bit for v in (b,b))
        v = 2 if control else 1
        b = tuple(z for j in bit for z in ((v,0) if j else (0,v)))
        for out, residues in ((A,a), (B,b)):
            r = sum(s*(T//p)*pow(T//p,-1,p) for s,p in zip(residues,ps)) % T
            assert all(r % p == s for s,p in zip(residues,ps))
            rows = [(r+T*x,T*y) for x,y in product(range(k),repeat=2)]
            out.extend((w,residues,t) for w in product(rows,repeat=g))
    return A,B,ps,T

def replay(A,B,ps,m,blocks,require_cover):
    P = [prod(b) for b in blocks]
    Q = prod(P)
    C = 4*(m-1)**2
    for i, p in enumerate(P):
        assert p > C and all(gcd(p,q)==1 for q in P[:i])
        assert all(isprime(q) and q%4==1 and (q-1)%prod(ps)==0 for q in blocks[i])
        if i:
            assert p > C*sum(prod(P[:i])//q for q in P[:i])
    W = [Q//p for p in P]
    def coords(w):
        x = sum(u*s for (u,v),s in zip(w,W))
        y = sum(v*s for (u,v),s in zip(w,W))
        return x,y,x*x+y*y
    aa = [(w,tag,t,coords(w)) for w,tag,t in A]
    bb = [(w,tag,t,coords(w)) for w,tag,t in B]
    assert len(aa)==len(bb) and len({p[3][:2] for p in aa+bb})==len(aa)+len(bb)
    assert 100*max(p[3][2] for p in aa+bb)<Q*Q
    palette, content, sigs, fixed_labels = {}, {}, set(), defaultdict(set)
    gcd_labels = good = covered = checks = first_good = 0
    first_fibers, first_tag_good = Counter(), Counter()
    for i,(u,at,_,(ax,ay,an)) in enumerate(aa):
        for v,bt,t,(bx,by,bn) in bb:
            D = an+bn-2*(ax*bx+ay*by) # expanded norm, not squared-coordinate subtraction
            assert D>0
            gcd_labels=gcd(gcd_labels,D)
            d=tuple((x-X,y-Y) for (x,y),(X,Y) in zip(u,v))
            if d not in content:
                z=ZZ_I.zero
                for x,y in d:
                    z=ZZ_I.gcd(z,ZZ_I(x,y))
                N=int(z.x)**2+int(z.y)**2
                G=tuple(x*X+y*Y for j,(x,y) in enumerate(d) for X,Y in d[j:])
                content[d]=(N,G)
            N,G=content[d]
            assert palette.setdefault(D,G)==G
            # Also independently recompute the weighted Gram norm for each distinct displacement.
            if N==0:
                raise AssertionError('zero displacement')
            sig=tuple(a==b for a,b in zip(at,bt))
            forced=prod(p for p,s in zip(ps,sig) if s)
            if ps:
                sigs.add(sig)
            assert N%(forced**2)==0
            for p,s in zip(ps,sig):
                assert (D%p==0)==s
                if s:
                    assert D%(p*p)==0
                checks+=1
            if require_cover:
                assert forced>1
            covered+=forced>1
            good+=N==forced**2
            if i==0:
                fixed_labels[t].add(D)
                if N==forced**2:
                    first_good+=1
                    first_tag_good[t]+=1
                    first_fibers[D]+=1
    assert max(first_fibers.values(),default=0)<=8
    for d,(N,G) in content.items():
        value=sum((W[i]*W[j]*(1 if i==j else 2))*G0 for G0,(i,j) in zip(G,((i,j) for i in range(len(W)) for j in range(i,len(W)))))
        assert palette[value]==G
    return dict(n=len(aa),K=len(palette),edges=len(aa)*len(bb),gcd=str(gcd_labels),goodEdges=good,
                coveredEdges=covered,uniqueWords=len(content),goodAtFirstPin=first_good,
                goodByTag=dict(first_tag_good),pinLabelsByTag={t:len(v) for t,v in fixed_labels.items()},
                supportClasses=len(sigs),supportChecks=checks,maxGoodFiber=max(first_fibers.values(),default=0))

if __name__=='__main__':
    records=[]
    for g,m,n,blocks in GRID:
        A,B=grid(g,m,n)
        records.append(dict(kind='dense-or-sparse-grid',g=g,m=m,results=replay(A,B,[],m,blocks,False)))
    for groups,g,k,blocks in TAG:
        A,B,ps,T=tags(groups,g,k,False)
        C,D,_,_=tags(groups,g,k,True)
        rec=dict(kind='bilateral-tag-content',groups=groups,g=g,k=k,m=k*T,
                 construction=replay(A,B,ps,k*T,blocks,True),control=replay(C,D,ps,k*T,blocks,False))
        if len(groups)==1:
            L=2*k-1
            formula=2*L**(2*g)-(L*(L-1))**g+2*L**g-(L-1)**g
            rec['one_group_formula']=formula
            rec['strict_condition']=min(groups[0])>L
            assert rec['construction']['K']<=formula
            if rec['strict_condition']:
                assert rec['construction']['K']==formula
        records.append(rec)
    print(json.dumps(records,indent=2))
