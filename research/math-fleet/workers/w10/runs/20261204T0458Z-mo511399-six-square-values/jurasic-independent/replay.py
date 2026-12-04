"""Direct Lucas filter, primitive integrality, 18 exact elliptic hits and modular separation."""
from fractions import Fraction
from math import gcd,isqrt,prod
from pathlib import Path
import json,hashlib

dest=Path(__file__).resolve().parent
src=dest.parent/'jurasic-2026'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()

def enumerate_rows():
    rows=[];expanded=[];pairs=0
    for r in range(2,501):
        D=r*r-1
        AB=[(a,D//a) for a in range(1,r) if D%a==0];pairs+=len(AB)
        U0,V0=1,0;U1,V1=r,1
        for n in range(2,65):
            U0,U1=U1,(2*r*U1-U0)%D
            V0,V1=V1,(2*r*V1-V0)%D
            for a,b in AB:
                for e in [-1,1]:
                    C=(a+b)*V1**2+2*e*U1*V1
                    g=gcd(gcd(a,b),C);assert g==gcd(gcd(a,b),2*n)
                    if (C-a-b)%D==0:rows.append((r,a,b,n,e))
                    if g*(C-a-b)%D==0:expanded.append((r,a,b,n,e))
    return sorted(rows),sorted(expanded),pairs

def add(P,Q,abc,p=None):
    a,b,c=abc;d=a*b*c;B=a*b+a*c+b*c;C=a+b+c
    if P is None:return Q
    if Q is None:return P
    x,y=P;z,w=Q
    cut=lambda q:q if p is None else q%p
    div=lambda n,m:Fraction(n,m) if p is None else n*pow(m,-1,p)%p
    if x==z:
        if cut(y+w)==0:return None
        slope=div(3*d*x*x+2*B*x+C,2*y)
    else:slope=div(y-w,x-z)
    u=cut(div(slope*slope-B,d)-x-z)
    return (u,cut(slope*(x-u)-y))

def fraction_to_mod(P,p):
    if P is None:return None
    return tuple(q.numerator*pow(q.denominator,-1,p)%p for q in map(Fraction,P))

def mod_separation(abc,Q,S):
    a,b,c=abc;d=prod(abc)
    for p in ((1<<31)-1,1000000007,1000000009):
        if not d*(a-b)*(b-c)*(a-c)%p:continue
        T=[None,(-Fraction(1,c),0),(-Fraction(1,b),0),(-Fraction(1,a),0)]
        T=[fraction_to_mod(R,p) for R in T];G=(0,1);H=fraction_to_mod(Q,p)
        assert add(H,H,abc,p)==fraction_to_mod(S,p)
        def table(B):
            A={0:None}
            for i in range(1,13):
                A[i]=add(A[i-1],B,abc,p)
                A[-i]=(A[i][0],-A[i][1]%p) if A[i] is not None else None
            return A
        gs=table(G);hs=table(H);xs=set()
        for i in range(-12,13):
            for j in range(-12+abs(i),13-abs(i)):
                r=add(gs[i],hs[j],abc,p)
                for h in T:
                    z=add(r,h,abc,p)
                    if z is not None:xs.add(z[0])
        if len(xs)==627:return p,len(xs)
    raise AssertionError('single-prime separation unavailable')

def row(data):
    r,a,b,n,sign=data['parameters'];D=a*b;assert D==r*r-1
    # Direct binomial expansion in the norm-one quadratic ring.
    from math import comb
    u=sum(comb(n,2*j)*r**(n-2*j)*D**j for j in range(n//2+1))
    v=sum(comb(n,2*j+1)*r**(n-2*j-1)*D**j for j in range((n-1)//2+1))
    c=(a+b)*v*v+sign*2*u*v;assert u*u-D*v*v==1
    assert data['original_triple']==[a,b,c]
    g=gcd(gcd(a,b),c);assert g==gcd(gcd(a,b),2*n)==data['scale']
    norm=[z//g for z in (a,b,c)];assert norm==data['triple'] and gcd(*norm)==1
    s,z=abs(u+sign*a*v),abs(u+sign*b*v)
    assert r*r==a*b+1 and s*s==a*c+1 and z*z==b*c+1
    d=a*b*c;X=1+r*s+s*z+z*r;Y=(r+s)*(r+z)*(s+z)
    assert list(map(int,data['half_Q']))==[X,Y]
    assert list(map(int,data['double_Q']))==[1,r*s*z]
    Q=Fraction(X,d),Fraction(Y,d);S=Fraction(1,d),Fraction(r*s*z,d)
    assert add(Q,Q,(a,b,c))==S
    t=(c-a-b)//D;base=a+b+c+2*d;known={g*t,g*(base-2*r*s*z),g*(base+2*r*s*z)}
    assert (c-a-b)%D==0 and len(known)==3 and min(known)>0
    assert known==set(data['known'])==set(map(int,data['positive']))
    for x,meta in data['positive'].items():
        x=int(x);v=prod(1+i*x for i in norm);assert isqrt(v)**2==v==int(meta['y'])**2
        u,j,h=meta['coefficients'];assert u==1 and (j,h) in [(2,0),(-2,0),(0,1)]
        R={2:S,-2:(S[0],-S[1]),0:None}[j]
        A=add((0,1),R,(a,b,c));A=add(A,(Fraction(-1,c),0) if h else None,(a,b,c))
        assert A[0]*g==x and abs(A[1])==int(meta['y'])
    p,count=mod_separation((a,b,c),Q,S)
    assert count==data['distinct_x_checked'] and data['radius']==12 and not data['new']
    return dict(parameters=data['parameters'],normalization=g,known=3,radius=12,distinct_abscissae=count,separating_prime=p)

if __name__=='__main__':
    small,expanded,count=enumerate_rows()
    raw=json.loads((src/'pair-family-results.json').read_text())
    assert small==sorted(tuple(r['parameters']) for r in raw['rows'])
    assert not raw['six_found']
    out=dict(sources={p.name:sha(p) for p in [src/'pair_family.py',src/'pilot.py',src/'saturated_pilot.py',src/'pair-family-results.json',src.parent/'elliptic-search'/'pell_ec.py']},
             factor_pairs=count,distinct_signed_exponents=count*2*63,models=[row(r) for r in raw['rows']],primitive_extended_count=len(expanded),primitive_extended_parameters=expanded)
    (dest/'replay.json').write_text(json.dumps(out,indent=2)+'\n')
    print('pairs',count,'original',len(small),'primitive',len(expanded))
