"""Certify the transverse curve, Frobenius independence and 3-descent bound."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
import ast,sys
from sympy import primerange,isprime
from data import here
sys.path.insert(0,str(here.parent.parent/'root'));import fixed_ratio_selmer as er
def add(a,b,p):
 if a is None:return b
 if b is None:return a
 x,y=a;u,v=b
 if x==u and (y+v)%p==0:return None
 m=(3*x*x*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
 z=(m*m-x-u)%p;return z,(m*(x-z)-y)%p
def mul(a,n,p):
 R=None
 while n:
  if n%2:R=add(R,a,p)
  n//=2
  if n:a=add(a,a,p)
 return R
def run():
    lf=(here/'perp_rank2.tsv').read_text().splitlines();D=int(lf[0]);ps=[tuple(F(t) for t in l.split()) for l in lf[1:]]
    for l in (here/'perp12.log').read_text().splitlines():
        i,j,p,e,q,f=ast.literal_eval(l)
        if (i,j)==(2,11):break
    fs=dict(zip(p,e))
    for z,k in zip(q,f):fs[z]=fs.get(z,0)+k
    fs=sorted((z,k%3) for z,k in fs.items() if k%3)
    assert prod(z**k for z,k in fs)==D and all(isprime(z) for z,k in fs)
    er.factor_exact=lambda n:fs;cert=er.certificate(D);assert cert['rank_upper_bound']==2
    print('factorization',fs,'rank upper',cert['rank_upper_bound'],'matrix rank',cert['matrix_rank'])
    assert all(y*y==x**3-432*D*D for x,y in ps)
    rows=[]
    for p in primerange(7,1000):
        p=int(p)
        if p%3!=2 or (p+1)%5 or (p+1)%25==0 or D%p==0 or any(t.denominator%p==0 for a in ps for t in a):continue
        xs=[mul(tuple(t.numerator*pow(t.denominator,-1,p)%p for t in a),(p+1)//5,p) for a in ps]
        g=next((v for v in xs if v),None)
        if g is None:continue
        tab=[mul(g,k,p) for k in range(5)];r=list(map(tab.index,xs))
        if not rows or (rows[0][0]*r[1]-rows[0][1]*r[0])%5:
            rows.append(r);print('independence row',p,r)
        if len(rows)==2:break
    assert len(rows)==2
if __name__=='__main__':run()
