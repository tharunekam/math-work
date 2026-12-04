#!/usr/bin/env python3
"""Four direct eight-input checks, including odd half-degree 35."""
import math,json,runpy
from pathlib import Path
t=runpy.run_path(str(Path(__file__).with_name('slope-nine-small.py')))
base,tr,tower,powf=(t[x] for x in ['base','tr','tower','power'])
def test(m,l):
 q=2**m;M=q+1;N=q*q-1
 assert M%l==0 and l in t['primes'](l)
 roots=[s for s in range(1,l) if (s*s+1)%l==0]
 assert len(roots)==2
 s=next(x for j in range(1000) for h in roots if (x:=l*j+h)<M and
    math.gcd(x,M)==1 and (math.gcd(x-1,M)==1 or math.gcd(x+1,M)==1))
 d=q-2+(q-1)*((-s-q+2)*pow(q-1,-1,M)%M)
 f,K=base(m);c=next(1<<j for j in range(m) if tr(1<<j,m,K))
 L=tower(m,K,c);pw=lambda a,j:powf(a,j,L); iv=lambda a:pw(a,N-1)
 div=lambda a,b:L(a,iv(b));v=next(v for j in range(1,500) if (v:=pw(q+j,N//l))!=1)
 u=iv(v^1);p=pw(u,d)^pw(u^1,d);V=div(pw(u,d),p);k=u^V
 assert pw(u,d*d)==u^1 and pw(u,q)==u^1 and pw(V,q)==V^1
 assert 0<p<q and 1<k<q and pw(V,d)==L(p,u^1)
 pairs=[(u,V),(u^1,V^1),(u,V^1),(u^1,V)]
 xs=[div(x,a^b) for a,b in pairs for x in (a,b)];out=K(K(p,k),k^1)
 vals=[pw(x,d)^pw(x^1,d) for x in xs];assert len(set(xs))==8 and vals==[out]*8
 return dict(m=m,ell=l,s=s,d=d,base_modulus=f,tower_constant=c,
    v=v,U=u,V=V,k=k,p=p,output=out,eight_inputs=xs,eight_derivatives=vals)
if __name__=='__main__':print(json.dumps([test(m,l) for m,l in [(2,5),(4,17),(10,41),(35,281)]],indent=2))
