"""Sparse derived generalization of the credited Jurasic three-input identity.

For ab+1=r^2 and (U+V sqrt(ab))=(r+sqrt(ab))^n, put
c=(a+b)V^2+sign*2UV. This is a Diophantine triple when c>0.
c == a+b mod ab implies a further square input (c-a-b)/(ab).
The exact finite scan covers r<=500,n=2..64, both signs, all a<b.
It checks primitive normalization, including x not divisible by gcd(a,b,c).
"""
from pathlib import Path
from math import gcd,isqrt
import json,time
from saturated_pilot import search

def parameters(rmax=500,nmax=64):
 for r in range(2,rmax+1):
  D=r*r-1
  for a in range(1,isqrt(D)+1):
   if D%a:continue
   b=D//a
   if a>=b:continue
   for sign in (1,-1):
    for n in range(2,nmax+1):
     if ((a+b)*(n*n-1)+sign*2*r*n)%D==0:yield r,a,b,n,sign

def realize(r,a,b,n,sign):
 U,V=1,0
 for _ in range(n):U,V=r*U+a*b*V,U+r*V
 assert U*U-a*b*V*V==1
 c=(a+b)*V*V+sign*2*U*V
 assert c>a+b and (c-a-b)%(a*b)==0
 assert isqrt(a*c+1)**2==a*c+1 and isqrt(b*c+1)**2==b*c+1
 d=isqrt((a*b+1)*(a*c+1)*(b*c+1));base=a+b+c+2*a*b*c
 known=[base-2*d,(c-a-b)//(a*b),base+2*d]
 for x in known:assert x>0 and isqrt((a*x+1)*(b*x+1)*(c*x+1))**2==(a*x+1)*(b*x+1)*(c*x+1)
 return c,known

if __name__=='__main__':
 start=time.monotonic();rows=[]
 for row in parameters():
  r,a,b,n,sign=row;c,known=realize(*row)
  result=search(a,b,c,12,primitive=True)
  scale=gcd(gcd(a,b),c);expected={scale*x for x in known}
  result.update(parameters=list(row),known=sorted(expected),new=sorted(set(map(int,result['positive']))-expected))
  rows.append(result)
  print(json.dumps({'parameters':row,'coefficient_bits':c.bit_length(),'primitive_pair':result['triple'][:2],'distinct_x_checked':result['distinct_x_checked'],'positive_count':len(result['positive']),'new':result['new']}),flush=True)
 out={'rmax':500,'nmin':2,'nmax':64,'radius':12,'elapsed_seconds':time.monotonic()-start,'rows':rows,'six_found':any(len(r['positive'])>=6 for r in rows),'source_credit':'Ana Jurasic and Matej Jurasic original family a5,b115,n15; pair congruence extension and this bounded scan derived here.','scope':'Only selected Pell orbits and finite two-generator subgroup balls, not all integer points or a complete Mordell-Weil computation.'}
 Path(__file__).with_name('pair-family-results.json').write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps({'finished':True,'cases':len(rows),'seconds':out['elapsed_seconds'],'six_found':out['six_found']}))
