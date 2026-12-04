"""Small good-prime reduction certificates for the odd saturation of the three known generators."""
from pell_ec import known,pell
from math import isqrt
import json,sys

def add(p,q,A,B,m):
 if p is None:return q
 if q is None:return p
 x,y=p;z,w=q
 if x==z:
  if (y+w)%m==0:return None
  slope=(3*x*x+2*A*x+B)*pow(2*y,-1,m)%m
 else:slope=(w-y)*pow(z-x,-1,m)%m
 h=(slope*slope-A-x-z)%m
 return h,(slope*(x-h)-y)%m

def mul(k,p,A,B,m):
 r=None
 while k:
  if k&1:r=add(p,r,A,B,m)
  p=add(p,p,A,B,m);k//=2
 return r

def basisstep(row,rows,m):
 w=list(row)
 for i,r in rows:
  k=w[i];w=[(a-k*b)%m for a,b in zip(w,r)]
 first=next((i for i,x in enumerate(w) if x),None)
 if first is None:return False
 c=pow(w[first],-1,m)
 w=[x*c%m for x in w]
 for pos,(i,r) in enumerate(rows):
  k=r[first];rows[pos]=(i,[(a-k*b)%m for a,b in zip(r,w)])
 rows.append((first,w));rows.sort()
 return True

def certify(t,s,primes,ells):
 a,b,c=1,12*t+7,12*t*t+19*t+8;d=b*c;A=b+c+b*c;B=d*(1+b+c)
 discr=(b-c)*(b-d)*(c-d)*2
 xs=known(t,s);P=[]
 for i in (0,2,3):
  x=xs[i];sq=(x+1)*(b*x+1)*(c*x+1);y=isqrt(sq);assert y*y==sq
  P.append((d*x,d*y))
 spaces={l:[] for l in ells};cert={l:[] for l in ells}
 for p in primes:
  if all(len(v)==3 for v in spaces.values()):break
  if discr%p==0:continue
  es=[(-b)%p,(-c)%p,(-d)%p]
  N=1
  for x in range(p):
   z=(x-es[0])*(x-es[1])*(x-es[2])%p
   N+=1 if z==0 else (2 if pow(z,(p-1)//2,p)==1 else 0)
  for l in ells:
   if len(spaces[l])==3 or N%l or N%(l*l)==0:continue
   gen=[mul(N//l,(x%p,y%p),A,B,p) for x,y in P]
   anchor=next((q for q in gen if q),None)
   if anchor is None:continue
   logs={None:0};q=None
   for i in range(1,l):
    q=add(q,anchor,A,B,p);logs[q]=i
   row=[logs[q] for q in gen];before=len(spaces[l])
   if basisstep(row,spaces[l],l):cert[l].append(dict(p=p,N=N,row=row))
 return cert

if __name__=='__main__':
 n=int(sys.argv[1]);limit=int(sys.argv[2]);ells=[3,5,7,11,13]
 ps=[n for n in range(3,limit) if all(n%j for j in range(2,isqrt(n)+1))]
 rows=[{'t':str(t),'s':str(s),'certificates':certify(t,s,ps,ells)} for t,s in pell(n)]
 open(sys.argv[3],'w').write(json.dumps({'search_prime_upper':limit,'moduli':ells,'data':rows})+'\n')
 print('incomplete rank (disproved saturation only when an actual half or multiple found):',[(r['t'],l,len(proof)) for r in rows for l,proof in r['certificates'].items() if len(proof)<3])
