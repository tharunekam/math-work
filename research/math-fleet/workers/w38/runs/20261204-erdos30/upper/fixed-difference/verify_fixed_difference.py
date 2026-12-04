from fractions import Fraction as F
from itertools import combinations,product
import json,hashlib
cases=[];total=0
for t,B,r in [(2,4,2),(2,5,2),(2,6,3),(3,4,2)]:
 n=t*B;p=F(r,B);a=p*(1-p)/(B-1);delta=(2*p-1)/(B-2)
 C=[[p*(1-p) if z==v else -a if z//B==v//B else F(0) for v in range(n)] for z in range(n)]
 blocks=[list(combinations(range(b*B,(b+1)*B),r)) for b in range(t)]
 samples=[set().union(*ss) for ss in product(*blocks)]
 count=0
 for d in range(1,n):
  for seed in range(3):
   weights=[(7*i+3*seed)%11-5 for i in range(n-d)]
   f=[0]*n;h=[0]*n
   for i,c in enumerate(weights):
    f[i]+=c;f[i+d]+=c
    if i//B==(i+d)//B:h[i]+=c;h[i+d]+=c
   assert sum(x*x for x in f)<=4*sum(c*c for c in weights)
   assert sum(x*x for x in h)<=4*sum(c*c for c in weights)
   actual=[F(0)]*n
   for S in samples:
    q=sum(c for i,c in enumerate(weights) if i in S and i+d in S)
    for z in range(n):actual[z]+=(int(z in S)-p)*q
   actual=[x/len(samples) for x in actual]
   predicted=[sum(C[z][v]*(p*f[v]+delta*h[v]) for v in range(n)) for z in range(n)]
   assert actual==predicted,(t,B,r,d,seed)
   count+=1
 cases.append(dict(t=t,B=B,r=r,samples=len(samples),weighted_cases=count))
 total+=count
ap=[]
for n in [12,20,40,64]:
 mr=mc=0
 for d in range(1,n):
  rows=[0]*n;cols=[0]*(n-d)
  for i in range(n-d):
   for z in range(n):
    if z==i or z==i+d:continue
    u,v,w=sorted((z,i,i+d))
    if u+w==2*v:rows[z]+=1;cols[i]+=1
  mr=max(mr,max(rows));mc=max(mc,max(cols))
  assert max(rows)<=3 and max(cols)<=3
 ap.append(dict(n=n,max_AP_row=mr,max_AP_column=mc,differences=n-1))
result=dict(scope="Exact finite checks of the weighted hypergeometric covariance identity and AP repair incidence bounds; not a proof of the asymptotic theorem.",weighted_covariance_cases=total,weighted_degree_checks=2*total,block_laws=cases,AP_row_column_cases=ap,assertions="all passed")
print(json.dumps(result,indent=2))
