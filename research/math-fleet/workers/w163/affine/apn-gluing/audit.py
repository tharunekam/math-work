"""Independent finite-field and tetrahedron checks. Analytic proof is separate."""
from collections import Counter
from itertools import combinations
import json

POLYS={1:3,2:7,3:11,4:19,5:37,6:67,7:131,8:283,9:515,10:1033}

def rank(rows):
    basis={}
    for r in rows:
        while r:
            i=r.bit_length()-1
            if i not in basis:
                basis[i]=r
                break
            r^=basis[i]
    return len(basis)

def field(d):
    q=1<<d;p=POLYS[d]
    def mul(x,y):
        z=0
        while y:
            if y&1:z^=x
            y>>=1;x<<=1
            if x&q:x^=p
        return z
    def power(x,k):
        r=1
        while k:
            if k&1:r=mul(r,x)
            x=mul(x,x);k>>=1
        return r
    inv=[0]+[power(x,q-2) for x in range(1,q)]
    assert all(mul(x,inv[x])==1 for x in range(1,q))
    def trace(x):
        r=x
        for _ in range(d-1):x=mul(x,x);r^=x
        assert r in (0,1)
        return r
    return q,mul,power,inv,trace

def plane(a,b,c):
    return tuple(sorted((a^b,a^c,b^c)))

def full_ranks(A):
    # Anchor tetrahedra span all tetrahedron rows by the five-vertex identity.
    P={plane(a,b,c) for a,b,c in combinations(A,3)}
    p={t:i for i,t in enumerate(sorted(P))}
    D={u:i for i,u in enumerate(sorted({u for t in P for u in t}))}
    rD=rank(sum(1<<D[u] for u in t) for t in P)
    a=A[0]
    rW=rank((1<<p[plane(a,b,c)])^(1<<p[plane(a,b,e)])^(1<<p[plane(a,c,e)])^(1<<p[plane(b,c,e)])
            for b,c,e in combinations(A[1:],3))
    return len(P),rD,rW,len(P)-rD-rW

counts=Counter()
for d in POLYS:
    q,mul,power,inv,tr=field(d)
    if d>=3:
        freqs=[(2**i-2**j)%(q-1) for i in range(d) for j in range(d) if i!=j]
        assert len(set(freqs))==d*(d-1) and 0 not in freqs
        assert len({s*2**i%(q-1) for i in range(d) for s in (-1,1)})==2*d
        counts['frequency_checks']+=len(freqs)
        A={u^inv[u] for u in range(1,q)}-{0}
        assert rank(A)==d
        for w in range(1,q):
            bw=power(inv[w],3)
            allowed=[]
            for z in range(q):
                bz=power(inv[z],3) if z else 0
                t=w^z;bt=power(inv[t],3) if t else 0
                if bw in (0,bt) or bw^bz in (0,bt):allowed.append(z)
            # This union slightly overcounts when z=0 or z=w, but is the exact
            # set of z individually consistent with b(w)=w^-3 and linearity.
            assert len(allowed)<=12
            counts['cubic_local_checks']+=q
    for lam in ([1] if d>=7 else list(range(1,q))):
        cube=[power(x,3) for x in range(q)]
        B=[x*q+cube[x] for x in range(q)]
        C=[x*q+(cube[x]^mul(lam,x)) for x in range(q)]
        rows=[];jseen=set();good=set()
        for u in range(1,q):
            v=mul(lam,inv[u])
            if u>=v:continue
            a=u^v;assert a and a not in good;good.add(a)
            assert tr(mul(lam,inv[mul(a,a)]))==0
            for x in range(q):
                if x>=x^a:continue
                y=x^a;r=x^u;s=x^v
                j=B[x]^B[y]
                assert j==C[r]^C[s] and j not in jseen
                jseen.add(j)
                rows.append((1<<x)^(1<<y)^(1<<(q+r))^(1<<(q+s)))
        J=q*(q-2)//4
        assert len(rows)==J==len(jseen) and len(good)==q//2-1
        assert all((a in good)==(tr(mul(lam,inv[mul(a,a)]))==0) for a in range(1,q))
        rr=rank(rows);assert rr==2*q-2-2*d
        delta=J-rr
        assert delta==q*q//4-5*q//2+2+2*d
        counts['cut_rows']+=len(rows);counts['cut_ranks']+=1;counts['direction_trace_checks']+=q-1
        if d<=5:
            db={x^y for x,y in combinations(B,2)};dc={x^y for x,y in combinations(C,2)}
            assert len(db)==len(dc)==q*(q-1)//2 and db&dc==jseen
            pb={plane(*t) for t in combinations(B,3)};pc={plane(*t) for t in combinations(C,3)}
            assert len(pb)==len(pc)==q*(q-1)*(q-2)//6 and not pb&pc
            counts['direct_direction_checks']+=len(db)+len(dc)
            counts['direct_plane_checks']+=len(pb)+len(pc)
        if d<=4 or (d==5 and lam==1):
            P,D,W,actual=full_ranks(B+[q*q+x for x in C]);assert actual==delta,(d,lam,P,D,W,actual,delta)
            counts['full_tetrahedron_rank_checks']+=1
            counts['anchored_tetrahedra']+=(2*q-1)*(2*q-2)*(2*q-3)//6
    if d<=5:
        allplanes=set()
        for lam in range(q):
            B=[x*q+(power(x,3)^mul(lam,x)) for x in range(q)]
            P={plane(*t) for t in combinations(B,3)}
            assert not allplanes&P
            assert all(len({u//q for u in t})==3 and all(u//q for u in t) for t in P)
            allplanes |= P
        assert len(allplanes)==q*q*(q-1)*(q-2)//6
        counts['partition_planes']+=len(allplanes)
print(json.dumps(dict(sorted(counts.items())),sort_keys=True))
