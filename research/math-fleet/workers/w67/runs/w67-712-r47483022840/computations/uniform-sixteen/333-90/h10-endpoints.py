from pathlib import Path
exec(Path(__file__).with_name('h10-single.py').read_text().split('for case in cases:check(case)')[0])
from functools import reduce
from functools import lru_cache
from fractions import Fraction
from math import lcm
import json
import sys
import gzip
mode='--replay' in sys.argv
certificate=Path(__file__).with_name('h10-integer-certificate.json.gz')
vectors=json.loads(gzip.decompress(certificate.read_bytes())) if mode else {}

@lru_cache(None)
def subtype(mult,n,w):
 kinds=sorted(set(mult));cnt=[mult.count(q) for q in kinds]
 return [vv for vv in product(*(range(x+1) for x in cnt)) if sum(vv)==n and sum(v*z for v,z in zip(vv,kinds))==w]

@lru_cache(None)
def common(mult,n,w,v,z):
 cnt=[mult.count(q) for q in sorted(set(mult))];out=set()
 for x in subtype(mult,n,w):
  for y in subtype(mult,v,z):
   lo=sum(max(0,a+b-c) for a,b,c in zip(x,y,cnt))
   hi=sum(min(a,b) for a,b in zip(x,y))
   out.update(range(lo,hi+1))
 return sorted(out)

def run(case):
 T,W,B,G,w,d=case;t=10-d;us=sorted(set(W));out=[];stats=Counter()
 for m in product(range(d+1),repeat=3):
  if sum(m)!=d:continue
  h=[d-x for x in m];opts=[]
  for i,u in enumerate(T):
   opt=[]
   for b in range(2,8):
    n=9-b-u
    for g in range(max(0,2*h[i]-4),min(3-u,G)+1):
     z=5*b-17-h[i]-c2(u+1)-g
     if 0<=n<=13 and sum(sorted(W)[:n])<=z<=(sum(sorted(W)[-n:]) if n else 0):opt.append((b,g,z,n))
   opts.append(opt)
  for opt in product(*opts):
   if sum(q[0] for q in opt)!=B or sum(q[1] for q in opt)!=G or sum(q[2] for q in opt)!=w:continue
   if any(T[i]==T[j] and (m[i],opt[i])>(m[j],opt[j]) for i in range(3) for j in range(i+1,3)):continue
   info={'m':m,'atoms':opt}
   cols=set();pairs=[(1,2),(0,2),(0,1)];st=[4+q[1]-2*h[i] for i,q in enumerate(opt)]
   for u in us:
    others=sorted(W);others.remove(u)
    for row in product(range(3),repeat=3):
     I=[int(x==1) for x in row];O=[int(x==2) for x in row];r=sum(I);o=sum(O);wt=sum(x*v for x,v in zip(T,O))
     for M in product(range(2),repeat=3):
      k=sum(M)
      if (r<2 and not k) or any(q and (I[i]*I[j] or m[slot]==0) for slot,(q,(i,j)) in enumerate(zip(M,pairs))):continue
      for a in range(t+1):
       hv=a+k
       for b in range(1,8):
        bw=b-(3-r-o);n=9-b-u-o
        if bw<1+a or n<0 or n>12 or 6+u-r<0:continue
        for g in range(max(0,2*hv-4),min(7-G,3-u)+1):
         wW=5*b-17-hv-c2(u+1)-g-wt
         if not sum(others[:n])<=wW<=(sum(others[-n:]) if n else 0):continue
         sv=4+g-2*hv; bounds=[]
         for i,q in enumerate(opt):
          Hiv=k-M[i];f=I[i]*(5+u)+O[i]*(5+T[i])
          ok=[]
          for c in common(tuple(others),q[3]-I[i],q[2]-u*I[i],n,wW):
           ordinary=q[1]+g-6+c+Hiv+f
           deficit=st[i]+sv-7+c+3*Hiv+f
           if 0<=ordinary<=min(3+12*q[1],3+12*g) and 0<=deficit<=12*min(st[i],sv):ok.append(deficit)
          if ok:bounds.append((min(ok),max(ok)))
         if len(bounds)<3:continue
         cols.add(tuple([int(u==z) for z in us]+I+O+[u*x for x in I]+list(M)+[a,b,g,c2(6+u-r)-c2(r)]+[I[i]*I[j] for i,j in pairs]+[lo for lo,hi in bounds]+[-hi for lo,hi in bounds]))
   target=[W.count(u) for u in us]+[q[3] for q in opt]+[6+u for u in T]+[q[2] for q in opt]+list(m)+[3*t,60-B,7-G,98+G+d-t]
   # Last three coordinates are common-predecessor counts; enumerate their integer targets.
   pred=[q[3] for q in opt]
   def subset_bounds(i,j):return range(max(0,pred[i]+pred[j]-13),min(pred[i],pred[j])+1)
   optc=[[] for _ in range(3)]
   for p,(i,j) in enumerate(pairs):
    for c in subset_bounds(i,j):
     slack=opt[i][1]+opt[j][1]-6+c+m[p]
     tt=st[i]+st[j]-7+c+3*m[p]
     if slack>=max(0,13-2*(10-h[i]-h[j]+m[p])) and 0<=tt<=12*min(st[i],st[j]):optc[p].append((c,slack,tt))
   mat=np.array(sorted(cols),dtype=int).T
   from scipy.optimize import milp,LinearConstraint,Bounds
   for cc in product(*optc):
    cs=[x for x,p,tj in cc];ps=[p for x,p,tj in cc];tt=[tj for x,p,tj in cc]
    if sum(ps)<max(G-1,9+G-2*t,9+12*G-66):continue
    if any(sum(ps)-ps[i]>3+12*opt[i][1] for i in range(3)):continue
    rhs=target+cs;stats['tested']+=1
    if not cols:stats['empty']+=1;continue
    ub=[12*st[i]-sum(tt)+tt[i] for i in range(3)];bb=ub+[-k for k in ub]
    key=json.dumps([T,m,opt,cs],separators=(',',':'))
    if mode:
     v=vectors.pop(key)
     assert all(q>=0 for q in v[-6:])
     assert all(sum(a*b for a,b in zip(v,c))>=0 for c in cols)
     assert sum(a*b for a,b in zip(v,rhs+bb))<0
     stats['lp']+=1;continue
    res=linprog(np.zeros(len(cols)),A_eq=mat[:-6],b_eq=rhs,A_ub=mat[-6:],b_ub=bb,bounds=(0,None),method='highs')
    if not res.success:
     N=len(rhs)+6
     dual=linprog(np.zeros(N),A_ub=np.vstack([-mat.T,rhs+bb]),b_ub=[0]*len(cols)+[-1],bounds=[(None,None)]*len(rhs)+[(0,None)]*6,method='highs')
     vv=[Fraction(x).limit_denominator(1000000) for x in dual.x]
     scale=lcm(*(x.denominator for x in vv));v=[int(x*scale) for x in vv]
     assert all(q>=0 for q in v[-6:]) and all(sum(a*b for a,b in zip(v,c))>=0 for c in cols) and sum(a*b for a,b in zip(v,rhs+bb))<0
     vectors[key]=v
     stats['lp']+=1;continue
    stats['integral-scan']+=1
    r=milp(np.zeros(len(cols)),integrality=np.ones(len(cols)),constraints=LinearConstraint(mat,rhs+[-np.inf]*6,rhs+bb),bounds=Bounds(0,np.inf),options={'time_limit':8})
    if r.status==2:stats['int-excluded']+=1;continue
    stats['int-candidates']+=1;out.append([info,cs,r.status])
    if len(out)>=3:return [stats,out]
 return [stats,out]
for i,case in enumerate(cases):
 print(i,json.dumps(run(case)),flush=True)
if mode:assert not vectors
else:certificate.write_bytes(gzip.compress(json.dumps(vectors,sort_keys=True,separators=(',',':')).encode(),mtime=0))
