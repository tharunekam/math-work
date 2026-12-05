"""Signed short elliptic-curve words over Q(k), with explicit integrality certificates."""
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations
from math import gcd,lcm,isqrt,prod
from pathlib import Path
import json,sys
import sympy as sp
from sympy.polys.fields import field
F,t=field('k',sp.QQ); V=sp.Symbol('k');out=Path(__file__).resolve().parent
def dense(v):
    p=sp.Poly(v.as_expr(),V,domain=sp.QQ);return list(reversed([Q(int(c.p),int(c.q)) for c in p.all_coeffs()]))
def evalp(p,k):
    w=0
    for a in reversed(p):w=w*k+a
    return w
def normalized(x):
    n,d=dense(x.numer),dense(x.denom);s=lcm(*(a.denominator for a in n+d));n=[int(c*s) for c in n];d=[int(c*s) for c in d]
    g=reduce(gcd,n+d);g=g if d[-1]>0 else -g
    return [a//g for a in n],[a//g for a in d]
def div(n,d):
    q=[Q(0)]*max(1,len(n)-len(d)+1);r=list(map(Q,n))
    while len(r)>=len(d) and any(r):
        a=r[-1]/d[-1];i=len(r)-len(d);q[i]+=a
        for j,v in enumerate(d):r[i+j]-=a*v
        while len(r)>1 and not r[-1]:r.pop()
    return q,r
def shifted(p,k):
    # Polynomial composition p(k+z), in ascending degree.
    a=[]
    for c in reversed(p):
        a=[c+k*(a[0] if a else 0)]+[a[i-1]+k*a[i] for i in range(1,len(a))]+([a[-1]] if a else [])
    return a
def pos(p,k):
    w=shifted(p,k);return w[0]>0 and min(w)>=0
def prime_sqrt(x):
    p=sp.Poly(x.as_expr(),V,domain=sp.QQ)
    a,fac=p.sqf_list();q=int(a.p);r=int(a.q);assert q>0 and isqrt(q)**2==q and isqrt(r)**2==r
    assert all(e%2==0 for _,e in fac)
    u=F.from_expr(sp.Rational(isqrt(q),isqrt(r))*prod(v.as_expr()**(e//2) for v,e in fac))
    assert u*u==x;return u
def family(name):
    k=t
    if name=='sadowski':
        b=k*k+2;c=(k*k+1)*(k**3-k*k+2*k-1)*(k**3+k*k+2*k+1);start=2
        xs=[k*k+1,k*(k-1)*(k*k-k+2),k*(k+1)*(k*k+k+2),k**6+2*k**4+k*k-2]
    else:
        b=k**4-3*k*k+1;c=k**6-7*k**4+13*k*k-3;start=3
        xs=[k*k-5,k*k-1,k**4-2*k**3-3*k*k+6*k-1,k**4+2*k**3-3*k*k-6*k-1]
    L=b*c;A=b+c+L;B=1+b+c;g=lambda x:(1+x)*(1+b*x)*(1+c*x);xx=[F.zero,*xs];yy=[prime_sqrt(g(v)) for v in xx]
    # Certify the ordering and positive signs used by the numeric seed convention.
    for z in [b-1,c-b]+[v-u for u,v in zip(xx,xx[1:])]+yy:
        p,q=normalized(z);assert q==[1] and pos(p,start)
    return start,b,c,xx,yy,L,A,B
def words():
    for i in range(5):
        for n in [1,2]:
            v=[0]*5;v[i]=n;yield v
    for i,j in combinations(range(5),2):
        for n in [1,-1]:
            v=[0]*5;v[i]=1;v[j]=n;yield v
def wordx(w,xx,yy,L,A,B):
    nz=[i for i in range(5) if w[i]];i=nz[0];x,y=xx[i],yy[i]
    if len(nz)==1 and w[i]==1:return x,y
    if len(nz)==1:
        s=(3*L*x*x+2*A*x+B)/(2*y);u=x
    else:
        j=nz[1];u=xx[j];s=(w[j]*yy[j]-y)/(u-x)
    z=(s*s-A)/L-u-x
    return z,s*(x-z)-y
def charts(name):
    s,b,c,X,Y,L,A,B=family(name)
    roots=[-F.one,-1/b,-1/c]
    fam=dict(family=name,start=s,b=normalized(b)[0],c=normalized(c)[0],roots_known=[normalized(k)[0] for k in X],ordinates=[normalized(k)[0] for k in Y])
    for w in words():
        P,Yp=wordx(w,X,Y,L,A,B);assert Yp*Yp==(1+P)*(1+b*P)*(1+c*P)
        for i in [-1,0,1,2]:
            if i<0:z=P
            else:
                e=roots[i];K=(e-roots[(i+1)%3])*(e-roots[(i+2)%3])
                if P==e:
                    yield fam,dict(word=w,torsion=i+1,infinity=True);continue
                z=e+K/(P-e)
                # Identity follows from K and the cubic's factored equation;
                # the independent numeric checker computes the full ordinate.
            n,d=normalized(z);r=dict(word=w,torsion=i+1,n=n,d=d)
            if z in X:r['known']=X.index(z)
            yield fam,r
def classify(f,r,cap=1000000):
    if 'infinity' in r:return dict(kind='infinity')
    N,D=r['n'],r['d'];start=f['start'];xx=f['roots_known']
    if 'known' in r:return dict(kind='known',mark_slot=r['known'])
    if len(D)==1:
        if len(N)==1 and (N[0]<=0 or N[0]%D[0]):return dict(kind='nonpositive_or_nonintegral_constant')
        if pos([-v for v in N],start):return dict(kind='always_negative_polynomial')
        return dict(kind='polynomial_unclassified')
    Qp,R=div(N,D);m=lcm(*(z.denominator for z in Qp));R=[int(z*m) if (z*m).denominator==1 else (_ for _ in ()).throw(ValueError) for z in R]
    assert any(R)
    rp=R if R[-1]>0 else [-u for u in R]
    test=[rp,D[:]]
    for j,a in enumerate(rp):test[1][j]-=a
    def certify(k):return all(pos(p,k) for p in test)
    hi=start
    while not certify(hi):hi*=2
    lo=start-1
    while hi-lo>1:
        mid=(hi+lo)//2
        if certify(mid):hi=mid
        else:lo=mid
    bound=hi
    poles=[];integers=[]
    if bound-start<=cap:
        for k in range(start,bound):
            a,b=evalp(N,k),evalp(D,k)
            if b==0:poles.append(k)
            elif a%b==0:
                value=a//b
                integers.append([k,value])
        kind='gap_complete'
    else:kind='cutoff_exceeds_cap'
    return dict(kind=kind,start=start,bound=bound,quotient=[[z.numerator,z.denominator] for z in Qp],m=m,scaled_remainder=R,poles=poles,integers=integers)
def main():
    counts={};famset={}
    with (out/'charts.jsonl').open('w') as h:
        for name in ['sadowski','andrasek']:
            for f,r in charts(name):
                famset[name]=f;r.update(family=name,certificate=classify(f,r));label=r['certificate']['kind'];counts[label]=counts.get(label,0)+1;h.write(json.dumps(r,separators=(',',':'))+'\n')
    (out/'families.json').write_text(json.dumps(famset,indent=2)+'\n');print(counts)
if __name__=='__main__':main()
