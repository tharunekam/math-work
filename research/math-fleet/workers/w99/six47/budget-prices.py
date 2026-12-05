"""Replay the accepted BudgetWalk.Market.Rebate proposal with complete prime rows."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from math import gcd,prod
from sympy import isprime
import sys,json,time
base=Path(__file__).resolve().parent
Q=1<<256;S=1<<56;fixed={5,7,11,13,17,19,23,31,37,43,47,137,547}
prime=lru_cache(maxsize=250000)(isprime)
@lru_cache(maxsize=120000)
def jump(p):
 for j in range(1,31):
  if prime(2*j*p-1):return j
 return 31
def div(a,b):return a//b if b else 0
def fee(j,p):return S*(j+1)//(j*(p+1))+1
def opts(entries,O):
 ps=[]
 for i,(x,w,k,j) in enumerate(entries):
  for y,v,l,m in entries[i+1:]:
   if gcd(w,v)>1:ps.append((min(fee(j,x),fee(m,y)),min(x,y),max(x,y)))
 return sorted(ps,key=lambda a:(-a[0],a[1],a[2]))
def candidate(N,t,O,requests):
 A=3*prod(O);B=1<<t;delta=max(0,A*Q-B*(Q+1));U=4+div((2*len(O)+4)*Q*A,delta);L=max(N,div(B,max(0,A-B))+1);H=8*U
 if U<=L:return (L,0,L,[],[])
 ds=[(1,())]
 for o in O:ds+=[(w*o,used+(o,)) for w,used in ds if 2*o*w<=H]
 xs=[]
 for w,used in ds:
  k=max(0,(H//w).bit_length()-1);requests[w]=max(requests.get(w,0),k)
  for n in range(max(1,((L+1)//w).bit_length()-1),k+1):
   p=(w<<n)-1
   if L<=p<H and p not in fixed and prime(p):
    kept=tuple(reversed([o for o in O if o not in used]))
    xs.append((p,w,kept,jump(p)))
 xs.sort(reverse=True);byP={x[0]:x for x in xs}
 X=Q*A*(H-1)**len(O)*(H-3); Y=(Q+1)*B*(H+1)**(len(O)+1);good=[]
 for e in xs:
  p,w,kept,j=e;X*=j*p-1;Y*=j*(p+1)
  if p<U and X<=Y:good.append(e)
 chosen={e[0] for e in good};V=min([U]+[e[0] for e in xs if e[0]<U and e[0] not in chosen]);bills=[]
 for x in reversed(good):
  v=x[0];ps=[y for y in xs if y[0]>=v]
  used=sum(fee(e[3],e[0]) for e in ps)+S*(2*len(O)+4)//(H+1)+1
  if Q*A*used<S*delta:V=v;break
  need=(Q*A*used-S*delta)//(Q*A)+1
  paid=set();sav=0;ds=[]
  for s,p,q in opts(ps,O):
   if p in paid or q in paid:continue
   ds.append((s,p,q));paid.update([p,q]);sav+=s
   if sav>=need or len(ds)>=3:break
  if sav>=need:V=v;bills=ds;break
 kids=[(p+1,t+((p+1)//w).bit_length()-1,(p,)+k) for p,w,k,j in good if p<V]
 return L,H,V,bills,kids
name=sys.argv[1];cap=int(sys.argv[2]);root={'47':(48,26,(3,11,13,31,37,47)),'47-after43':(48,28,(3,13,31,37,43,47)),'control':(48,27,(3,13,19,31,43,47))}[name]
stack=[(48,*root)];rows=[];requests={};start=time.monotonic()
while stack and len(rows)<cap:
 l,N,t,O=stack.pop()
 if not l:raise RuntimeError(('48-step depth exhausted',N,t,O))
 lo,h,v,b,kids=candidate(N,t,O,requests)
 rows.append((l,N,t,O,lo,h,v,b,len(kids)))
 stack.extend((l-1,*x) for x in reversed(kids))
 if len(rows)%1000==0:print('visited',len(rows),'pending',len(stack),'rows',len(requests),flush=True)
j={'root':root,'states':len(rows),'pending':stack,'max_depth':max(48-r[0] for r in rows),'prime_rows':len(requests),'wall_seconds':time.monotonic()-start,'status':'numeric-only','data':rows,'requests':requests}
(base/f'budget-{name}.json').write_text(json.dumps(j,separators=(',',':'))+'\n')
print(name,j['states'],len(stack),j['prime_rows'],j['wall_seconds'],flush=True)
