"""Sieve the finite S-unit classes of the moving two-column strip."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from sympy import primerange
from weighted_completion_verify import add,mul
here=Path(__file__).resolve().parent
ls=(here/'weighted_rank4_model.tsv').read_text().splitlines();d=int(ls[0]);p0,p1,p2,*K=[tuple(map(F,l.split())) for l in ls[1:]]
C0=(7*31*37*883*1063)**2
cs={C0*2**a*3**b*19**e*67**f*607**g for a,b,e,f,g in product(range(3),repeat=5)}
pr=[7,13,31,37,73,883,1033,1063]
def good(p):
 def plus(a,b):
    if a is None:return b
    if b is None:return a
    x,y=a;u,v=b
    if x==u and (y+v)%p==0:return None
    m=(3*x*x*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
    z=(m*m-x-u)%p;return z,(m*(x-z)-y)%p
 def red(P):return None if P[0].denominator%p==0 else tuple(a.numerator*pow(a.denominator,-1,p)%p for a in P)
 gs=list(map(red,K));H={None}
 if any(Q is None for Q in gs[:2]):raise ValueError("shift reduces to infinity")
 for G in gs:
    if G in H:continue
    A=G;R=list(H)
    while A not in H:R.extend(plus(P,A) for P in H);A=plus(A,G)
    H=set(R)
 classes=set();both=False;alltags={pow(t,(p-1)//3,p) for t in range(1,p)}
 for V in H:
    P=plus(V,red(p0))
    if P is None:
        classes.add(1);continue
    ts=set();finitezero=0
    for Q in gs[:2]:
        A=plus(P,Q)
        if A is None:ts.add(1);continue
        t=(A[1]-P[1])%p
        if t:ts.add(pow(t,(p-1)//3,p))
        else:finitezero+=1
    if finitezero==2:both=True
    if len(ts)<=1:classes|=ts if ts else alltags
 return classes,both
for p in [7]:
    def smooth(P):return P is None or P[0].denominator%p==0 or P[0].numerator%p!=0
    def t(P):
        if P is None:return 0
        v=-P[0]/P[1]
        return v.numerator*pow(v.denominator,-1,p)%p
    T=(F(0),F(4*d)); j=next(j for j in [0,1,2] if smooth(add(p0,mul(T,-j))))
    ss=list(map(t,K[:2]));tags=set()
    for a in range(p):
        w=[((a+s)**3-a**3)%p for s in ss]
        v={pow(z,(p-1)//3,p) for z in w if z}
        assert v
        if len(v)==1:tags|=v
    def unit(c):
        v=F(c,64*d*d) if j else F(c)
        assert v.numerator%p and v.denominator%p
        return (v.numerator*pow(v.denominator,-1,p))%p
    cs={c for c in cs if pow(unit(c),(p-1)//3,p) in tags}
    print('bad p',p,'local unit classes',sorted(tags),'remaining',len(cs))
for pp in [61]:
    p=int(pp)
    if p%3!=1 or p in pr:continue
    before=len(cs);tags,both=good(p)
    cs={c for c in cs if (both if c%p==0 else pow(c%p,(p-1)//3,p) in tags)}
    if len(cs)<before:print('good p',p,'unit classes',sorted(tags),'nonunits possible',both,'remaining',len(cs))
assert C0 in cs
ds=sorted((c//C0)*980317 for c in cs)
print('possible associated Fermat twist classes',len(ds),ds)
(here/'shift_candidate_twists.tsv').write_text(''.join(f'{x}\n' for x in ds))
