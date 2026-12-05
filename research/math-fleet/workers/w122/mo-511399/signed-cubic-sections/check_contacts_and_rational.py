"""Recheck every integral-root obstruction using exact resultants and an independent Pell descent."""
from collections import Counter
from functools import lru_cache
from math import gcd,isqrt,lcm
from fractions import Fraction
import json
from flint import fmpz,fmpq
from check_higher import P,Q,G,root,as_bivariate,as_univariate,limit,qvalue,tarski
from check_conic import hom,power_bound,pell_two_steps,assert_chart

def read(name):return json.loads((root/name).read_text())
def lines(name):return list(map(json.loads,(root/name).read_text().splitlines()))
def key(row):return tuple(row['nodes']),tuple(row['signs'])
@lru_cache(maxsize=None)
def orbit(exponent):return pell_two_steps(1<<exponent)
def parameters(B):
    return (p for p in orbit(B.bit_length()) if p[1]<=B)
def real_guard(guards):
    k=limit(guards);q=1<<k;u=isqrt(33*q*q)
    return fmpq(2*u-1,2*q),isqrt(7*q)+1
def reverse(p,n):return P([p[n-j] for j in range(n+1)])
def mark(t,s):
    return {0,t,(21*t+13-3*s)//2,4*t+1,(21*t+13+3*s)//2,(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)}
def finite_case(H,point):
    u,v,_,t,s=point;D=max(p.degree() for p in H)
    hh=P([hom(p,u,v,D) for p in H]);assert hh
    if hh.degree()<1:return
    content,factors=hh.factor();full=P([int(content)])
    for p,e in factors:
        full*=p**e
        if p.degree()==1:
            a,b=int(p[0]),int(p[1])
            if a%b==0:
                x=-a//b
                if x>0 and x not in mark(t,s):
                    y=(1+x)*(1+(12*t+7)*x)*(1+(12*t*t+19*t+8)*x)
                    assert isqrt(y)**2!=y,(t,x)
    assert hh==full
def divisor(H,cert):
    p=P(cert['factor']);deg=p.degree();C=H[0];n=max(q.degree() for q in H)
    assert deg>0 and all(q%p==0 for q in H[1:])
    R1=abs(int(p.resultant(C)));R2=abs(int(reverse(p,deg).resultant(reverse(C,n))))
    assert R1 and R2
    N=lcm(R1,R2);h,k=power_bound(p)
    B=max(isqrt(14*h*k)+1,int(fmpz(2*h*N).root(deg))+1)
    points=list(parameters(B));tested=[]
    for pt in points:
        z=hom(p,pt[0],pt[1],deg)
        if z==0 or N%z==0:tested.append(pt)
    return tested,len(points)
def square(H,cert):
    c,b,a=H;r=cert['order'];L=cert['scale'];p=P(cert['lift'])
    d=max(q.degree() for q in H)-2*r;ell=d//2+1
    assert L and d>=0 and p.degree()<=2*ell-1
    F,ago=divmod(b*b-4*a*c,G**(2*r));R,rem=divmod(L**2*F-p*p,G**ell)
    assert not ago and not rem and R and F.degree()<=2*d
    h,k=power_bound(p);B=isqrt(14*h*k)+1
    M=2*h*32**ell*sum(abs(int(v))*6**j for j,v in enumerate(R.coeffs()))
    c=abs(int(p[d+1]))*32**(d//2)
    if c:
        assert d%2==0;B=max(B,isqrt(14*c*(12*c+2))+1);M*=2*(12*c+2)
    B=max(B,int(fmpz(M).root(2*ell-d))+1)
    for a,e in R.factor()[1]:
        if a.degree()==1:
            z=Fraction(-int(a[0]),int(a[1]));B=max(B,z.denominator)
    return list(parameters(B))
def nonreal(H):
    c,b,a=H;D=b*b-4*a*c
    z,B=real_guard([D]);assert qvalue(D,z)<0
    return list(parameters(B))
def clustered(H,cert):
    h,d=cert['h'],cert['d'];ps=list(map(P,cert['coefficients']));assert h>0 and d>=0 and len(ps)==cert['K']+1
    assert all(d>=h*j and p.degree()<=2*(d-h*j) for j,p in enumerate(ps))
    N=[p*G**(h*j) for j,p in enumerate(ps)];den=G**d;L=32**d
    hp=as_bivariate(H);np=as_bivariate(N);dp=as_bivariate([den]);c,b,a=H
    guards=[a,b*b-4*a*c,4*c+2*b+a]
    for aux in (np,L*np+dp,L*np-dp):guards.append(as_univariate(hp.resultant(aux,1)))
    z,B=real_guard(guards);s=Q([qvalue(p,z) for p in H]);n=Q([qvalue(p,z) for p in N])
    half=fmpq(1,2);D=qvalue(den,z)
    assert s.degree()==2 and s.gcd(s.derivative()).degree()==0 and s.gcd(n).degree()==0
    assert tarski(s,Q([D**2])-(L*n)**2,half,None)==tarski(s,Q([1]),half,None)
    return list(parameters(B))
def split(H,fam):
    ns=list(map(P,fam['inputs']));den=P(fam['input_denominator'])
    C=P(fam['coefficient_denominator']);aa=list(map(P,fam['coefficients']))
    known=list(zip(ns,[den]*len(ns)))+list(zip([-C]*len(aa),aa))
    if len(H)==2:branches=[(-H[0],H[1])]
    else:
        c,b,a=H;s=(b*b-4*a*c).sqrt();branches=[(-b+s,2*a),(-b-s,2*a)]
    guards=[H[-1]];nonpositive=[]
    for p,q in branches:
        if any(p*v==q*u for u,v in known):continue
        g=p.gcd(q);p,q=p//g,q//g;guards.extend([p,q]);nonpositive.append((p,q))
    z,B=real_guard(guards)
    assert all(qvalue(p,z)*qvalue(q,z)<0 for p,q in nonpositive)
    return list(parameters(B))
def classify(H,v,fam):
    c=H[0]
    for h in H[1:]:c=c.gcd(h)
    assert c.degree()==0
    while len(H)>1 and not H[0]:H=H[1:]
    tag=v.get('method') or v['reason'];screen=0
    if tag=='divisor':
        pts,screen=divisor(H,v)
    elif tag=='constant after removing zero':
        assert len(H)==1 and H[0].degree()==0;pts=[]
    elif tag=='square gap':pts=square(H,v)
    elif tag=='negative discriminant':pts=nonreal(H)
    elif tag=='integral auxiliary function':pts=clustered(H,v)
    elif tag=='split':pts=split(H,fam)
    else:raise ValueError(tag)
    for point in pts:finite_case(H,point)
    return tag,len(pts),screen
def run():
    fam=read('five-conic-family.json');assert_chart(fam)
    cert={key(row):row['proof'] for row in lines('hermite-divisor.jsonl')}
    for name in ['hermite-remaining.jsonl','hermite-clusters.jsonl']:
        for r in lines(name):cert[key(r)]=r['proof']
    sets=[('contacts',[(list(map(P,r['H'])),cert[(tuple(a['nodes']),tuple(r['signs']))]) for a in lines('hermite-cubics.jsonl') for r in a['rows']])]
    rs=read('rational-interpolation.json');vs=read('rational-interpolation-checked.json')
    assert len(rs)==len(vs)==456 and all(v['id']==i for i,v in enumerate(vs))
    sets.append(('rational',[(list(map(P,row['K'])),v['classification']) for row,v in zip(rs,vs)]))
    receipt={}
    for name,entries in sets:
        done=Counter();finite=Counter();screen=0
        for k,(H,v) in enumerate(entries):
            method,count,filtered=classify(H,v,fam);done[method]+=1;finite[method]+=count;screen+=filtered
            if (k+1)%100==0:print(name,k+1,flush=True)
        receipt[name]=dict(identities=len(entries),methods=dict(done),finite_factorizations=dict(finite),divisor_parameters_screened=screen)
    assert receipt['contacts']['identities']==888
    receipt['new_positive_square_inputs']=[]
    print(receipt,flush=True)
    (root/'independent-interpolation-arithmetic.json').write_text(json.dumps(receipt,separators=(',',':'))+'\n')
if __name__=='__main__':run()
