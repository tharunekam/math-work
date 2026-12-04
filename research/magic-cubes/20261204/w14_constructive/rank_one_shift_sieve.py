"""Disprove each of the two extra twists by its full rank-one group modulo a prime."""
from fractions import Fraction as F
from pathlib import Path
from sympy import primerange
from weighted_completion_verify import rc
here=Path(__file__).resolve().parent
ls=(here/'weighted_rank4_model.tsv').read_text().splitlines();d=int(ls[0]);p0,p1,p2,*K=[tuple(map(F,l.split())) for l in ls[1:]]
U=7*31*37*883*1063
Gs={1190104838:(F(474247201,49),F(5888808182447,343)),22611991922:(F(2864489744276662593,29653528804),F(4212413283025881814151658465,5106396967106408))}
rootpairs=[(rc(Q[1]+4*d),rc(Q[1]-4*d)) for Q in K[:2]]
def check(p,dc,G):
    c=U*U*(dc//980317)
    if 6*d*c%p==0:return None
    def m(v):return v.numerator*pow(v.denominator,-1,p)%p
    def pt(A):return None if A[0].denominator%p==0 else (m(A[0]),m(A[1]))
    def plus(a,b):
        if a is None:return b
        if b is None:return a
        x,y=a;u,v=b
        if x==u and (y+v)%p==0:return None
        s=(3*x*x*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
        z=(s*s-x-u)%p;return z,(s*(x-z)-y)%p
    g=pt(G);w=g;R={None}
    while w is not None:
        R.add(w);w=plus(w,g)
    ys={P[1] if P is not None else None for P in R}
    if len(ys)*len(ys)>24*p and p>120:return None
    Qs=list(map(pt,K));qpair=Qs[:2]
    if None in qpair:return None
    coeff=[]
    for r,s in rootpairs:
        if r.denominator%p==0 or s.denominator%p==0:return None
        N=r*r+r*s+s*s;scale=m(F(3*c,2*U**3)*N)
        if not scale or not m(N):return None
        coeff.append((m(r+s),m(N),scale))
    def ordinate(P,Q,cf):
        A,N,scale=cf;x,y=Q
        if P is None or P==(x,-y%p):return scale*3*A%p
        u,v=P
        slope=(-3*x*x*pow(2*y,-1,p)%p if u==x else (y-v)*pow(u-x,-1,p)%p)
        if slope==A:return None
        return scale*(6*N*pow(slope-A,-1,p)+3*A)%p
    H={None}
    for A in Qs:
        if A in H:continue
        B=A;es=list(H)
        while B not in H:
            es.extend(plus(S,B) for S in H);B=plus(B,A)
        H=set(es)
    V=pt(p0);before=len(H);one=two=0
    for T in H:
        P=plus(V,T)
        if ordinate(P,qpair[0],coeff[0]) in ys:
            one+=1
            if ordinate(P,qpair[1],coeff[1]) in ys:two+=1
    return len(R),before,one,two
for dc,G in Gs.items():
    assert G[1]**2==G[0]**3-432*dc*dc
    primes=list(primerange(5,4000))
    if dc==22611991922:primes=[29,*primes]
    for p in primes:
        ans=check(int(p),dc,G)
        if ans is not None and ans[-1]==0:
            print('EXCLUDED full twist',dc,'prime',p,'rank-one image order / pivot image / first slope / joint slopes',ans);break
    else:print('NOT EXCLUDED',dc)
