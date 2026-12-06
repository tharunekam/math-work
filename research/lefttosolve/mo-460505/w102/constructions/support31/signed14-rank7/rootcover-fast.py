# Enumerate K4-generated hosts and screen their fixed short quadruples by a necessary weighted covering LP.
import itertools as it,json,collections,numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,coo_matrix,vstack,hstack
F=['1112121','1112212','1121112','1121221','1211111','1211222','1222122','1222211']; a=[1,2,1,2,2,1,2,1]
def norm(v):
 v=tuple(x%3 for x in v); k=next((x for x in v if x),0);return tuple(k*x%3 for x in v)
def plus(v,w,k=1):return norm(x+k*y for x,y in zip(v,w))
def im(v):return norm(t*sum(int(c)*x for c,x in zip(f,v)) for f,t in zip(F,a))
R0=[tuple(int(i==j) for i in range(7)) for j in range(7)]+[tuple(v) for v in json.load(open('graph14-4.json'))[3][1]]
R=[im(v) for v in R0]; weights=[4]*7+[2,2]+[5]*5
P7=[v for v in it.product(range(3),repeat=7) if next((x for x in v if x),0)==1];P=[im(v) for v in P7]; inv=dict(zip(P,P7)); Rset=set(R); E={plus(v,w,k) for v,w in it.combinations(R,2) for k in (1,2)}; X=sorted(set(P)-Rset-E); Xi={v:i for i,v in enumerate(X)}
# list all K4 hosts; any actual short quadrangle is among these.
Qall={}
for J in it.combinations(range(8),4):
 U={p for p in P if all(p[i]==0 for i in range(8) if i not in J)}; assert len(U)==13
 for q in it.combinations(sorted(U&set(X)),4):
  if any(plus(v,w,k) in q for v,w in it.combinations(q,2) for k in (1,2)):continue
  Qall[q]=U
print('K4 short caps',len(Qall),flush=True)
group=json.load(open('profiles-cert.json'))['group'];maps=[]
for perm,sign in group:
 def tr(v):
  w=[0]*7
  for j in range(7):w[perm[j]]=v[j]*sign[j]%3
  return im(w)
 maps.append({p:tr(inv[p]) for p in P})
for m in maps:
 assert {m[p] for p in R}==Rset
 assert all(weights[R.index(m[p])]==weights[i] for i,p in enumerate(R))
 assert all(m[p].count(0)==p.count(0) for p in P)
seen=set();reps=[]
for q,U in sorted(Qall.items()):
 if q in seen:continue
 o={tuple(sorted(m[p] for p in q)) for m in maps};assert o<=Qall.keys();seen.update(o);reps.append((q,U,len(o)))
print('orbits',len(reps),flush=True)
H=np.array(P7,dtype=np.int16); X7=np.array([inv[p] for p in X],dtype=np.int16); RR=np.array(R0,dtype=np.int16)
B=(H@X7.T%3==0).astype(np.int16); rw=(H@RR.T%3==0)@np.array(weights); base=np.maximum(0,(24-rw+2)//3); upper=(75-rw)//3
import sys,os
start_i=int(sys.argv[1]);end_i=int(sys.argv[2]);certs=[];surv=[]
for i,(q,U,size) in enumerate(reps):
 if not start_i<=i<end_i:continue
 fixed=Rset|set(q); forbidden={plus(v,w,k) for v,w in it.combinations(fixed,2) for k in (1,2)}|(U-set(q)); Y=[p for p in X if p not in forbidden]; ids=[Xi[p] for p in Y]; Ny=len(Y); yi={v:i for i,v in enumerate(Y)}
 # fixed short points are excluded from the line triple constraints: only other points compete.
 line_rows=set()
 for r in fixed:
  for p in Y:
   if p==r:continue
   l=tuple(sorted(yi[v] for v in {p,plus(p,r),plus(p,r,2)} if v in yi and v!=r))
   if len(l)>1:line_rows.add(l)
 line_rows=sorted(line_rows); rr=[k for k,l in enumerate(line_rows) for p in l]; cc=[p for l in line_rows for p in l]
 L=coo_matrix((np.ones(len(rr),dtype=np.int16),(rr,cc)),shape=(len(line_rows),Ny)).tocsr()
 contained=np.all(H@np.array([inv[p] for p in q],dtype=np.int16).T%3==0,axis=1); lo=np.maximum(0,(24+3*contained-rw+2)//3)
 A=vstack([csr_matrix(-B[:,ids]),csr_matrix(B[:,ids]),L,csr_matrix(np.eye(Ny,dtype=np.int16))]).tocsr(); b=np.r_[-lo,upper,np.ones(len(line_rows)+Ny,dtype=np.int64)]
 profs=[p for p in json.load(open('profiles-cert.json'))['survivors'] if sum(j*n for j,n in enumerate(p))>=68]
 S=np.array([[int(p.count(0)==j) for p in Y] for j in range(6)],dtype=np.int16)
 A=vstack([A,csr_matrix(S),csr_matrix(-S)]).tocsr()
 for prof in profs:
  bb=np.r_[b,prof,-np.array(prof)]
  M=hstack([A,csr_matrix(-np.ones((len(bb),1),dtype=np.int16))]).tocsr()
  r=linprog(np.r_[np.zeros(Ny),1],A_ub=M,b_ub=bb,bounds=(0,None),method='highs')
  if r.status==0 and r.fun>1e-9:
   y=np.maximum(0,np.rint(-r.ineqlin.marginals*10000000)).astype(np.int64)
   start=2*len(P7)+len(line_rows);y[start:start+Ny]+=np.maximum(0,-A.T@y)
   gap=int(bb@y)
   if gap<0:certs.append({'q':q,'orbit':size,'profile':prof,'gap':gap,'y':[[j,int(v)] for j,v in enumerate(y) if v]});continue
  surv.append({'q':q,'orbit':size,'profile':prof,'status':r.status})
 print(i,size,'certs',len(certs),'survivors',len(surv),flush=True)
 json.dump({'certificates':certs,'survivors':surv},open(f'rootcover-profile-{start_i}-{end_i}.json','w'))
print('FINISHED',len(certs),sum(c['orbit'] for c in certs),len(surv),sum(c['orbit'] for c in surv),flush=True)
