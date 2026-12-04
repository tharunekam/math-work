"""Independent finite regression of the exact projected-owner criterion."""
from math import gcd,lcm
import json
def powers(limit):
 out=[]
 for p in range(2,limit+1):
  if any(p%d==0 for d in range(2,int(p**.5)+1)):continue
  q=p
  while q<=limit:out.append((p,q));q*=p
 return sorted(out)
def sites(lo,hi,q):return range((lo+q-1)//q*q,hi+1,q)
def projected(n,m,k,l,q):
 a=n+m+2;z=n+m+k+l;b=m-n-k+1;y=m+l-n-1
 ss=sites(a,z,q);ds=sites(b,y,q)
 if q>=k+l-1:assert len(ss)<=1 and len(ds)<=1
 for s in ss:
  for d in ds:
   if (s//q-d//q)%2==0 and 2*n<s-d<=2*(n+k) and 2*m<s+d<=2*(m+l):return True
 return False
if __name__=='__main__':
 pp=powers(100);win=checks=reject=uniq=0;examples={}
 for k in range(1,8):
  for l in range(1,8):
   for n in range(21):
    for m in range(n+k,65):
     u=lcm(*range(n+1,n+k+1));v=lcm(*range(m+1,m+l+1));g=gcd(u,v)
     gs=lcm(*range(n+m+2,n+m+k+l+1));gd=lcm(*range(m-n-k+1,m+l-n))
     pproj=gcd(gs,gd);win+=1
     for p,q in pp:
      checks+=1;actual=(g%q==0);res=projected(n,m,k,l,q);assert actual==res,(n,m,k,l,p,q,g)
      if pproj%q==0 and not actual:
       reject+=1;uniq+=(q>=k+l-1)
       if k==l==5 and q>=k+l-1 and p%2 and 'odd_length5' not in examples:examples['odd_length5']=dict(n=n,m=m,k=k,l=l,p=p,q=q,common=g,projected=pproj)
       if k==l==5 and q>=k+l-1 and p==2 and 'two_length5' not in examples:examples['two_length5']=dict(n=n,m=m,k=k,l=l,p=p,q=q,common=g,projected=pproj)
 print(json.dumps(dict(windows=win,prime_power_tests=checks,projection_only_rejected=reject,unique_site_false_positives=uniq,examples=examples),indent=2))
