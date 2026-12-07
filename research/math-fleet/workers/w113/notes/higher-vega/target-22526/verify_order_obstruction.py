import json,sys
from math import lcm, factorial
from fractions import Fraction
from pathlib import Path
HERE=Path(__file__).resolve().parent
n=12;lim=1<<n
def adj(a,b):
 if a>b:return adj(b,a)
 if a==b:return 0
 if b<8:return int(3<=b-a<=5)
 if a<8:return int(b<14 and (b-8)%3==a//3)
 if b<14:return int(b-a in (1,5))
 if a<14:return int((a-8)%2==b-14)
 return 1
def cross(v,nb):
 s=sum(v);mass=[0]*lim;ee=[0]*lim
 for m in range(1,lim):
  bit=m&-m;i=bit.bit_length()-1;mass[m]=mass[m^bit]+v[i];ee[m]=ee[m^bit]+v[i]*mass[(m^bit)&nb[i]]
 for m in range(lim):
  r=s-2*mass[m]
  if r<=0:continue
  for j in range(n):
   if (m>>j)&1 or r>2*v[j]:continue
   e4=4*ee[m]+2*r*mass[m&nb[j]]
   yield m,j,e4
def run(U):
 assert U==2
 p=json.loads((HERE/'sharp-joins-2.json').read_text());W=p['extremeRays'];sites=p['sites'];idx=p['sharp']
 N=[sum(1<<j for j,k in enumerate(sites) if adj(i,k)) for i in sites]
 good=[[not ((m>>j)&1) for j in range(n)] for m in range(lim)]
 for i in idx:
  s=sum(W[i])
  minimum=None
  for m,j,e4 in cross(W[i],N):
   minimum=e4 if minimum is None else min(minimum,e4)
   if 50*e4!=4*s*s:good[m][j]=False
  assert 50*minimum==4*s*s
 source=json.loads((HERE/'full-order-obstruction-dual.json').read_text())
 dual=source['original_rays'];assert all(type(z) is int and z>0 for i,z in dual)
 tot=sum(z for i,z in dual)
 scales=[4*sum(W[i])**2 for i,z in dual];common=lcm(*scales);cost=[[0]*n for _ in range(lim)]
 for (i,z),d in zip(dual,scales):
  k=common//d*50*z
  for m,j,e4 in cross(W[i],N):cost[m][j]+=k*e4
 val=[None]*lim;val[-1]=0;cnt=[0]*lim;cnt[-1]=1;nxt=[None]*lim
 for m in range(lim-2,-1,-1):
  for j in range(n):
   k=m|1<<j
   if not good[m][j] or val[k] is None:continue
   cnt[m]+=cnt[k];v=cost[m][j]+val[k]
   if val[m] is None or v<val[m]:val[m]=v;nxt[m]=j
 m=0;order=[]
 while m!=lim-1:
  j=nxt[m];order.append(j);m|=1<<j
 result=Fraction(val[0],common*tot)
 assert result==Fraction(source['numerator'],source['denominator']) and result>1
 assert order==source['attaining_order'] and cnt[0]==source['sharp_compatible_orders']
 direct=Fraction()
 for i,z in dual:
  v=W[i];s=sum(v);rem=s;y=[0]*n
  for j in order:y[j]=min(2*v[j],rem);rem-=y[j]
  assert rem==0
  cost=sum(y[j]*y[k] for j in range(n) for k in range(j) if N[j]>>k&1)
  direct+=Fraction(50*z*cost,4*tot*s*s)
 assert direct==result
 return {'flag':U,'all_site_orders':factorial(n),'sharp_vertices':len(idx),'simultaneously_sharp_orders':cnt[0],
   'weighted_test_vertices':len(dual),'total_integer_dual_weight':tot,'normalized_minimum':str(result),
   'unordered_minimum':str(result/50),'strictly_above_one_fiftieth':True,'attaining_order':[sites[j] for j in order]}
if __name__=='__main__':print(json.dumps(run(2),indent=2))
