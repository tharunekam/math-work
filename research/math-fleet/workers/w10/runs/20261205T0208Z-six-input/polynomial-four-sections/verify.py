"""Independent monic group law and exact polynomial certificates for stored charts."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd,isqrt,prod
from pathlib import Path
import json,sys
import sympy as sp
from sympy.polys.fields import field
F,t=field('u',sp.QQ);u=sp.Symbol('u');HERE=Path(__file__).resolve().parent
def val(p,k):return sum(v*k**j for j,v in enumerate(p))
def monic_add(P,R,A,B):
    if P is None:return R
    if R is None:return P
    x,y=P;z,w=R
    if x!=z:s=(y-w)/(x-z)
    elif y+w==0:return None
    else:s=(3*x*x+2*A*x+B)/(2*y)
    r=s*s-A-x-z
    return r,s*(x-r)-y
def linear_comb(g,w,T,A,B):
    P=T
    for (x,y),v in zip(g,w):
        G=(x,y if v>0 else -y)
        for _ in range(abs(v)):P=monic_add(P,G,A,B)
    return P
def curve(f,k,symbolic):
    b=val(f['b'],k);c=val(f['c'],k);L=b*c;A=b+c+L;B=L*(1+b+c);const=L*L
    X=[val(p,k) for p in f['roots_known']];Y=[val(p,k) for p in f['ordinates']]
    if not symbolic:Y=[isqrt((x+1)*(1+b*x)*(1+c*x)) for x in X]
    G=[(L*x,L*y) for x,y in zip(X,Y)];T=[None,(-L,0*k),(-c,0*k),(-b,0*k)]
    if not symbolic:
        G=[tuple(map(Q,p)) for p in G];T=[(Q(p[0]),Q(0)) if p else None for p in T]
    assert all(y*y==(1+x)*(1+b*x)*(1+c*x) for x,y in zip(X,Y))
    return L,A,B,G,T
def main(path=HERE):
    fs=json.loads((path/'families.json').read_text());charts=[json.loads(l) for l in (path/'charts.jsonl').read_text().splitlines()]
    seen=set();ones={};finite=0;symb=0;cases=0;integrals=0;out=[];holes=[]
    for name,f in fs.items():
        ones[name]=curve(f,t,True)
    @lru_cache(None)
    def concrete(name,k):return curve(fs[name],k,False)
    for row in charts:
        name=row['family'];w=row['word'];j=row['torsion'];s=row['certificate'];f=fs[name];start=f['start']
        key=(name,tuple(w),j);assert key not in seen;seen.add(key);L,A,B,G,T=ones[name]
        P=linear_comb(G,w,T[j],A,B)
        if row.get('infinity'):
            assert P is None and s['kind']=='infinity';symb+=1;continue
        N,D=row['n'],row['d'];assert P is not None and P[0]*val(D,t)==L*val(N,t);symb+=1
        kind=s['kind'];boundary=set()
        if kind=='gap_complete':
            K=s['bound'];q=[Q(*v) for v in s['quotient']];m=s['m'];rp=s['scaled_remainder']
            to_poly=lambda p:sp.Poly(val(p,u),u,domain=sp.QQ)
            assert m*to_poly(N)==m*to_poly(q)*to_poly(D)+to_poly(rp)
            assert all((m*z).denominator==1 for z in q)
            R=to_poly(rp);d=to_poly(D);R=R if R.LC()>0 else -R
            for z in [R,d-R]:
                c=z.shift(K);assert c.eval(0)>0 and min(c.all_coeffs())>=0
            finite+=K-start
            specialized=[];poles=[]
            for k in range(start,K):
                a,b=val(N,k),val(D,k)
                l,aa,bb,gs,ts=concrete(name,k);p=linear_comb(gs,w,ts[j],aa,bb)
                if b==0:assert p is None;poles.append(k);continue
                assert p and p[0]==l*Q(a,b)
                if a%b==0:
                    x=a//b;specialized.append([k,x])
                    if x>0:
                        y=abs(p[1]/l);abc=[1,val(f['b'],k),val(f['c'],k)]
                        assert y.denominator==1 and prod(1+z*x for z in abc)==y*y
                        if x not in [val(z,k) for z in f['roots_known']]:out.append(dict(family=name,k=k,abc=abc,x=x,y=int(y),word=w,torsion=j))
            assert poles==s['poles'] and specialized==s['integers'];integrals+=len(specialized)
            boundary|={start,K,max(start,K-1),K+1}
        elif kind=='known':
            assert val(N,t)==val(D,t)*val(f['roots_known'][s['mark_slot']],t)
        elif kind=='nonpositive_or_nonintegral_constant':assert len(N)==len(D)==1 and (N[0]*D[0]<=0 or N[0]%D[0])
        elif kind=='always_negative_polynomial':
            assert len(D)==1 and D[0]>0
            p=sp.Poly(-val(N,u),u).shift(start);assert p.eval(0)>0 and all(q>=0 for q in p.all_coeffs())
        else:holes.append([name,w,j,kind])
        for k in {start,start+1}|boundary:
            l,aa,bb,gs,ts=concrete(name,k);p=linear_comb(gs,w,ts[j],aa,bb);n,d=val(N,k),val(D,k)
            assert (p is None and not d) or (p is not None and d and p[0]*d==l*n);cases+=1
    radii={sum(map(abs,w)) for _,w,_ in seen}
    wanted={(fam,w,j) for fam in fs for w in product(range(-max(radii),max(radii)+1),repeat=5) if sum(map(abs,w)) in radii and next((v for v in w if v),0)>0 for j in range(4)}
    if radii=={3}: wanted.remove(('andrasek',(0,0,1,-1,-1),0))
    assert seen==wanted
    # Sadowski k=1 gives positive distinct slopes, although its four inputs coincide.
    name='sadowski';k=1;l,aa,bb,gs,ts=concrete(name,k);sm={}
    for fam,w,j in seen:
        if fam!=name:continue
        p=linear_comb(gs,w,ts[j],aa,bb)
        if p and p[0]>0 and (p[0]/l).denominator==1:
            x=int(p[0]/l);y=int(abs(p[1]/l));assert y*y==(1+x)*(1+3*x)*(1+10*x);sm[x]=y
    # Andrasek k=1 or 2 has a nonpositive or repeated coefficient.
    for k in [1,2]:
        abc=[1,val(fs['andrasek']['b'],k),val(fs['andrasek']['c'],k)]
        assert min(abc)<=0 or len(set(abc))<3
    result=dict(radii=sorted(radii),charts=symb,finite_tail_exceptions_tested=finite,finite_integral_chart_occurrences=integrals,
                extra_boundary_checks=cases,positive_not_original=out,unresolved=holes,sadowski_k1=sorted(sm.items()),
                status='complete' if not holes else 'partial')
    (path/'verify.json').write_text(json.dumps(result,indent=2)+'\n');print({k:(len(v)if k in ['positive_not_original','unresolved'] else v)for k,v in result.items()})
if __name__=='__main__':main(Path(sys.argv[1]) if len(sys.argv)>1 else HERE)
