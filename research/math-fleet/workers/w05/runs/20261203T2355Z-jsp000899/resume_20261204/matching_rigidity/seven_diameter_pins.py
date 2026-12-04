"""Exact polynomial certificates for seven diameter-path anchors with two spare lengths."""
from collections import Counter,defaultdict
from itertools import combinations,product
from functools import lru_cache
import sympy as sp
v=sp.symbols('v')
def P(a):return sp.Poly(a,v,domain=sp.QQ)
T=[P(2),P(v)]
for j in range(2,7):T.append(P(v)*T[-1]-T[-2])
C=[P(2)-t for t in T]
M=[tuple(P(int(i==j)) for j in range(3)) for i in range(3)]
for j in range(4):
    M.append(tuple((P(v)+1)*(M[-1][i]-M[-2][i])+M[-3][i] for i in range(3)))
def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
@lru_cache(None)
def pos(f):
    if f.degree()<1:return False
    return bool(f.count_roots(-2,sp.Rational(-15,8)))
@lru_cache(None)
def oldgram(i,j,k,a,b,c):
    A,B,D=C[j-i],C[k-i],C[k-j]
    U=A+B-D;V=A+a-b;W=B+a-c
    return 8*A*B*a+2*U*V*W-2*A*W*W-2*B*V*V-2*a*U*U
def residues():
    out=defaultdict(set);ct=Counter()
    for idx in combinations(range(7),3):
        i,j,k=idx;x,y,z=M[i],M[j],M[k]
        d=det(x,y,z)
        assert not d.is_zero
        mult=[(det(q,y,z),det(x,q,z),det(x,y,q)) for q in M]
        for a,b,c in product(C[2:],repeat=3):
            ct['assignments']+=1
            G=oldgram(i,j,k,a,b,c)
            N=tuple(p*a+q*b+r*c for p,q,r in mult)
            reject=d*(N[0]+N[2]-P(v)*N[1]-2*d*(P(2)-P(v)))
            if reject.is_zero:
                ct['always circular']+=1;continue
            assert not G.is_zero
            f=G.sqf_part();f=f.exquo(f.gcd(reject))
            if not pos(f.monic()):continue
            rem=[q for q in range(7) if q not in idx]
            for inds in combinations(rem,3):
                g=P(1)
                for u,w in combinations(inds,2):
                    g=(g*(N[u]-N[w])).rem(f)
                    if g.is_zero:break
                if g.is_zero:continue
                for u in inds:
                    for old in C[2:]:
                        g=(g*(N[u]-d*old)).rem(f)
                        if g.is_zero:break
                    if g.is_zero:break
                f=f.gcd(g)
                if not pos(f.monic()):break
            for h,_ in f.factor_list()[1]:
                h=h.monic()
                if not pos(h):continue
                inv=sp.invert(d,h)
                L=tuple((n*inv).rem(h) for n in N)
                out[h].add(L)
    return out,ct
def clique(h,spokes):
    def red(g):return g.rem(h)
    T0=red(P(v));old={red(c) for c in C[1:]}
    den=sp.invert(P(2)-P(v),h)
    denB=sp.invert(P(4)-P(v)**2,h)
    sites=[]
    for L in spokes:
        if red(C[1]) in L or not any(L[j]!=L[0] for j in range(1,7)):continue
        k=red((L[0]+L[2]-T0*L[1])*den)
        sites.append((k,k-L[0],k-L[1],frozenset(L)-old))
    edges={}
    for i,j in combinations(range(len(sites)),2):
        k,a,b,S=sites[i];l,c,d,T=sites[j]
        if len(S|T)>2:continue
        B2=red((2*(a*c+b*d)-T0*(a*d+b*c))*denB)
        dist=red(k+l-2-B2)
        union=(S|T|{dist})-old
        if len(union)<=2:edges[i,j]=union
    stats=Counter()
    def go(row,rest,w):
        stats[len(row)]+=1
        for m,j in enumerate(rest):
            p=w|sites[j][3]
            for i in row:p|=edges[i,j]
            if len(p)<=2:go(row+(j,),[k for k in rest[m+1:] if (j,k) in edges],p)
    go((),list(range(len(sites))),frozenset())
    return len(sites), max(stats),dict(stats)

def order_eleven():
    from math import isqrt
    p,w=100057,12770
    assert all(p%j for j in range(2,isqrt(p)+1))
    assert w!=1 and pow(w,11,p)==1
    anchors=tuple((pow(w,j,p),pow(w,-j,p)) for j in range(11))
    old={(2-a-b)%p for a,b in anchors[1:6]}
    assert len(old)==5 and 0 not in old
    count=matches=0
    for (a0,b0),(a1,b1),(a2,b2) in combinations(anchors,3):
        A,B,C_,D=b1-b0,a1-a0,b2-b0,a2-a0
        inv=pow(A*D-B*C_,-1,p)
        for f,g,h in product(old,repeat=3):
            u=((f-g)*D-(f-h)*B)*inv%p
            v=(A*(f-h)-C_*(f-g))*inv%p
            count+=1
            if (u-a0)*(v-b0)%p==f:
                matches+=1
                assert (u,v) in anchors
    axes=[h for h in range(11) if len({min((j-h)%11,(h-j)%11) for j in range(7)})<=4]
    assert axes==[3,8,9]
    print('order-eleven assignments',count,'grid placements',matches,'admissible axes',axes)
def run():
    out,counts=residues()
    summary=Counter()
    for h,sites in out.items():
        if len(sites)<=5:
            summary[len(sites)]+=1
            continue
        n,m,hist=clique(h,sites)
        print('exceptional factor',h.as_expr(),'spoke vectors',len(sites),'noncentral nondiameter sites',n,'maximum joint set',m)
        assert h==P(v**4-4*v**2+1) and m==1
        summary[m]+=1
    print('three-hit assignments',dict(counts),'irreducible factors',len(out))
    print('joint noncentral off-circle pin bounds',dict(sorted(summary.items())))
    assert len(out)==74 and counts=={'assignments':4375,'always circular':90}
    assert summary=={1:27,2:39,3:6,4:2}
    order_eleven()
if __name__=='__main__':run()
