"""Certify a specialization on each two-free-phase centered-rim flat.

On a quadratic candidate line every marked spoke is affine in its signed
coordinate. Check that discriminants, and every named/zero/equal-spoke
comparison which vanishes at a residue root, vanish on precisely the
corresponding generic branch. The equality pattern then preserves each
site's canonical defining template and prevents false deduplication.
"""
from itertools import combinations,product,chain
from pathlib import Path
from random import Random
from collections import Counter
import json,runpy,sys
from flint import fmpz_mpoly_ctx,nmod_poly
trial=runpy.run_path(str(Path(__file__).with_name('one-relation-trial.py')))
ctx=fmpz_mpoly_ctx.get(('x','y','w'));x,y,w=ctx.gens();O=ctx.constant(0);I=ctx.constant(1)
rel=w*w-w+1
def check(model,p,alpha,beta):
    zeta=int(sorted(a for a,b in nmod_poly([1,-1,1],p).roots())[0])
    D=x*y
    if model=='radius': rim=[(D,D),(D*w,D*(1-w)),(D*x,y),(D*y,x)]
    if model=='isosceles':rim=[(D,D),(D*x,y),(y,D*x),(D*y,x)]
    if model=='trapezoid':rim=[(D,D),(D*x,y),(D*y,x),(D*D,I)]
    pts=[(O,O)]+rim
    val=lambda a:int(a(alpha,beta,zeta))%p
    zero=lambda a:not (a%rel)
    def NM(a):return a[0]*a[1]
    def dist(a,b):return (a[0]-b[0])*(a[1]-b[1])
    pairs=list(combinations(range(5),2));old=[]
    for i,j in pairs:
        h=dist(pts[i],pts[j])%rel
        if h not in old:old.append(h)
    hv=list(map(val,old));assert len(old)==(5 if model=='trapezoid' else 6)
    if len(set(hv))!=len(old) or 0 in hv:return None
    counts=Counter()
    def lines(i,j,t):
        a,b=pts[i],pts[j]
        return b[1]-a[1],b[0]-a[0],NM(b)-NM(a)+t
    def zero_tests(sp,kz,den):
        # Every comparison uses a common denominator and is affine in s.
        choices=[(z,v) for z,v in sp]
        choices+= [(z-n*den,v) for z,v in sp for n in old]
        choices+= [(z-u,v-t) for (z,v),(u,t) in combinations(sp,2)]
        for U,V in choices:
            a,b=val(U),val(V)
            if kz is None:
                if a==0 and not zero(U):return False
                counts['rational_spoke_tests']+=1
                continue
            q0,q1,q2,c0,c1,c2=kz
            R=(c0*b*b-c1*a*b+c2*a*a)%p
            if a==0 and b==0:
                if not zero(U) or not zero(V):return False
                counts['identically_zero_comparisons']+=1
            elif R==0:
                if not zero(q0*V*V-q1*U*V+q2*U*U):return False
                counts['one_root_comparisons']+=1
            counts['quadratic_spoke_tests']+=1
        return True
    def oldcircle(i,h,line):
        A,B,C=line
        if not val(A) or not val(B):return False
        X,Y=pts[i]
        q0=X*(B*Y-C)-B*h;q1=C-B*Y+A*X;q2=-A
        c0,c1,c2=map(val,(q0,q1,q2));disc=(c1*c1-4*c0*c2)%p
        if disc==0 and not zero(q1*q1-4*q0*q2):return False
        sp=[]
        for a,b in pts:
            sp.append(((h+a*b-X*Y)*B+(X-a)*C,(Y-b)*B-(X-a)*A))
        counts['quadratic_templates']+=1
        return zero_tests(sp,(q0,q1,q2,c0,c1,c2),B)
    for i,j in pairs:
        for h,g in product(old,repeat=2):
            if not oldcircle(i,h,lines(i,j,h-g)):return None
        for t in range(5):
            if t in (i,j):continue
            for h in old:
                if not oldcircle(t,h,lines(i,j,O)):return None
    free=set()
    def meet(l,r,tri):
        A,B,C=l;U,V,W=r
        d=A*V-B*U;X=C*V-B*W;Y=A*W-C*U
        if not val(d):
            if tri or not zero(d):return False
            if (val(X)==0 and val(Y)==0):
                if not zero(X) or not zero(Y):return False
                # Check pin incidence on a free line before charging capacity.
                for a,b in pts:
                    t=A*a+B*b-C
                    if val(t)==0 and not zero(t):return False
                if not val(B):return False
                free.add((val(A)*pow(val(B),-1,p)%p,val(C)*pow(val(B),-1,p)%p))
            return True
        sp=[((X-d*a)*(Y-d*b),O) for a,b in pts]
        counts['rational_templates']+=1
        return zero_tests(sp,None,d*d)
    for i,j,l in combinations(range(5),3):
        if not meet(lines(i,j,O),lines(i,l,O),True):return None
    for (i,j),(a,b) in combinations(pairs,2):
        if len({i,j,a,b})==4 and not meet(lines(i,j,O),lines(a,b,O),False):return None
    q=trial['grade'](model,p,alpha,beta)
    assert len(free)==len(q['free_lines'])
    return dict(cyclotomic_residue=zeta,guards=counts,**q)
if __name__=='__main__':
    model=sys.argv[1];rng=Random(132)
    for p in (1000003,1000033,1000039,1000081,1000099):
        for _ in range(6):
            a,b=rng.randrange(2,p-1),rng.randrange(2,p-1)
            ans=check(model,p,a,b)
            if ans and ans['bound']<17:
                print(json.dumps(ans,separators=(',',':')));sys.exit(0)
    raise ArithmeticError('no faithful sample found')
