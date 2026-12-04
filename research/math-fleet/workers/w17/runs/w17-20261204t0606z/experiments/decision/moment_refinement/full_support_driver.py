"""Finite exact linear-moment separation for the literal 16-vertex Vega target.
All matrix cuts are exact linear necessary conditions for M = w w^T.
Numerical eigenvectors propose rational PSD tangents; exact arithmetic checks them.
SAT means a relaxation model. UNSAT still requires an independent certificate.
"""
from fractions import Fraction as F
from pathlib import Path
import argparse, ctypes as ct, ctypes.util, hashlib, json, math, multiprocessing as mp, os, re, time
N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
V=range(16);ALL=65535
bits=lambda s:[i for i in V if s>>i&1]
INDS=[s for s in range(1,65536) if all(not(s&N[i]) for i in bits(s))]
MAXI=[s for s in INDS if all(s>>i&1 or s&N[i] for i in V)]
ij=[(i,j) for i in V for j in range(i,16)]
col={(i,j):16+k for k,(i,j) in enumerate(ij)}
col.update({(j,i):x for (i,j),x in list(col.items())})
names=['w'+str(i) for i in V]+['p'+str(i) for i in range(136)]
assert len(MAXI)==30 and len(INDS)==442
def f(x):
 x=F(x)
 return str(x.numerator) if x.denominator==1 else '(/ '+str(x.numerator)+' '+str(x.denominator)+')'
def plus(a):
 a=list(a);return '0' if not a else a[0] if len(a)==1 else '(+ '+' '.join(a)+')'
def linear(c):
 return plus(names[i] if z==1 else f'(* {f(z)} {names[i]})' for i,z in sorted(c.items()) if z)
def sumrow(S):return {i:1 for i in bits(S)}
def combine(*rows):
 r={}
 for a,coef in rows:
  for i,z in a.items():r[i]=r.get(i,0)+coef*z
 return {i:z for i,z in r.items() if z}
def matprod(I,J):
 r={}
 for i in bits(I):
  for j in bits(J):
   k=col[i,j];r[k]=r.get(k,0)+1
 return r
def energy(I):
 return {col[i,j]:2 for i in bits(I) for j in bits(I&N[i]) if i<j}
def momentrow(I,j,kind):
 K=I&N[j]
 one=combine((energy(I),1),(sumrow(K),1),(matprod(I,K),-2))
 if kind=='paired':one=combine((one,1),(momentrow(ALL^I^(1<<j),j,'ordinary'),1))
 return one
def maskguard(I,j):return f'(and (<= {linear(sumrow(I))} (/ 1 2)) (>= {linear(sumrow(I|(1<<j)))} (/ 1 2)))'
def maskterm(I,j,kind):
 assert not I>>j&1
 return f'(=> {maskguard(I,j)} (> {linear(momentrow(I,j,kind))} {f(F(1 if kind=="ordinary" else 2,25))}))'
def p0row(S):return combine((energy(S),1),(energy(ALL^S),1))
def shoreterm(A,B):
 assert not A&B
 return f'(=> (and (<= {linear(sumrow(A))} (/ 1 2)) (<= {linear(sumrow(B))} (/ 1 2))) (or (> {linear(p0row(A))} (/ 2 25)) (> {linear(p0row(B))} (/ 2 25))))'
def tangentrow(v,t):
 r={}
 for i,j in ij:
  z=v[i]*v[j]*(1 if i==j else 2)
  if z:r[col[i,j]]=z
 for i in V:
  if v[i]*t:r[i]=-2*t*v[i]
 return r,-t*t
def backend(conn):
 lib=ct.CDLL(ctypes.util.find_library('z3') or 'libz3.so.4')
 lib.Z3_mk_config.restype=ct.c_void_p;lib.Z3_mk_context.argtypes=[ct.c_void_p];lib.Z3_mk_context.restype=ct.c_void_p
 lib.Z3_eval_smtlib2_string.argtypes=[ct.c_void_p,ct.c_char_p];lib.Z3_eval_smtlib2_string.restype=ct.c_char_p
 lib.Z3_get_full_version.restype=ct.c_char_p
 cfg=lib.Z3_mk_config();ctx=lib.Z3_mk_context(cfg)
 conn.send(lib.Z3_get_full_version().decode())
 while True:
  try:q=conn.recv()
  except EOFError:break
  if q is None:break
  try:r=lib.Z3_eval_smtlib2_string(ctx,q.encode()).decode().strip();conn.send(r)
  except BaseException as e:conn.send('EXCEPTION '+repr(e));break
def sxp(s):
 toks=re.findall(r'\(|\)|[^\s()]+',s);p=0
 def parse():
  nonlocal p
  t=toks[p];p+=1
  if t!='(':return t
  arr=[]
  while toks[p]!=')':arr.append(parse())
  p+=1;return arr
 r=parse();assert p==len(toks);return r
def rational(a):
 if isinstance(a,str):return F(a)
 if a[0]=='/' and len(a)==3:return rational(a[1])/rational(a[2])
 if a[0]=='-' and len(a)==2:return -rational(a[1])
 raise ValueError(a)
def parse_model(txt):
 z=sxp(txt);assert [v[0] for v in z]==names
 return [rational(v[1]) for v in z]
def oracle(values):
 D=math.lcm(*[v.denominator for v in values]);x=[int(v*D) for v in values];a=x[:16];M=[[x[col[i,j]] for j in V] for i in V]
 mass=[0]*65536;en=[0]*65536;rs=[[0]*65536 for i in V]
 for i in V:
  rr=rs[i]
  for s in range(1,65536):
   bit=s&-s;j=bit.bit_length()-1;rr[s]=rr[s^bit]+M[i][j]
 for s in range(1,65536):
  bit=s&-s;i=bit.bit_length()-1;t=s^bit
  mass[s]=mass[t]+a[i];en[s]=en[t]+2*rs[i][t&N[i]]
 c=[0]*65536;volume=[0]*65536;deg=[sum(M[i][j] for j in bits(N[i])) for i in V];qt=sum(deg)
 for s in range(1,65536):
  bit=s&-s;i=bit.bit_length()-1;t=s^bit;volume[s]=volume[t]+deg[i]
 for s in range(65536):c[s]=qt-2*volume[s]+2*en[s]
 INF=10**200;best=[c[s] if mass[s]*2<=D else INF for s in range(65536)];arg=list(range(65536))
 for i in V:
  bit=1<<i
  for s in range(65536):
   t=s^bit
   if s&bit and best[t]<best[s]:best[s]=best[t];arg[s]=arg[t]
 z,A,B=min((max(c[s],best[ALL^s]),s,arg[ALL^s]) for s in range(65536) if 2*mass[s]<=D)
 masks=[];single=None;pair=None;cnt=0
 for I in range(65536):
  m=mass[I]
  if 2*m>D:continue
  for j in bits(ALL^I):
   if 2*(m+a[j])<D:continue
   K=I&N[j];q=en[I]+mass[K]-2*sum(rs[k][I] for k in bits(K))
   J=ALL^I^(1<<j);L=J&N[j];q2=q+en[J]+mass[L]-2*sum(rs[k][J] for k in bits(L))
   cnt+=1
   if single is None or q<single[0]:single=q,I,j
   if pair is None or q2<pair[0]:pair=q2,I,j
 for kind,rr,limit in [('ordinary',single,1),('paired',pair,2)]:
  if rr[0]*25<=limit*D:masks.append([kind,rr[1],rr[2]])
 guards=[[A,B]] if 25*z<=2*D else []
 # Float eigenvectors are proposals only. Round to integer directions and use exact model checks.
 import numpy as np
 w=np.array([float(q) for q in values[:16]]);mf=np.array([[float(values[col[i,j]]) for j in V] for i in V])
 ev,vec=np.linalg.eigh(mf-np.outer(w,w));cuts=[];seen=set()
 for k,eig in enumerate(ev):
  if eig>=-1e-12:continue
  for scale in [8,32,128]:
   v=tuple(int(round(scale*y)) for y in vec[:,k])
   g=math.gcd(*v)
   if not g:continue
   v=tuple(i//g for i in v)
   if next(i for i in v if i)!=abs(next(i for i in v if i)):v=tuple(-i for i in v)
   if v in seen:continue
   seen.add(v);mean=sum(F(v[i])*values[i] for i in V);t=F(round(mean*4096),4096)
   if sum(v[i]*v[j]*values[col[i,j]] for i in V for j in V)<2*t*mean-t*t:
    cuts.append({'v':list(v),'t':str(t)});break
 return {'denominator':D,'feasible_masks':cnt,'single':[str(F(single[0],D)),single[1],single[2]],'paired':[str(F(pair[0],D)),pair[1],pair[2]],'shore':[str(F(z,D)),A,B],'mask_cuts':masks,'shore_cuts':guards,'psd_cuts':cuts,'min_eigenvalue_diagnostic':float(ev[0])}
def exact_validate(v,masks,shores,tangents):
 w=v[:16];M=[[v[col[i,j]] for j in V] for i in V]
 assert all(x>=0 for x in v) and sum(w)==1 and all(sum(M[i])==w[i] for i in V)
 mass=lambda S:sum(w[i] for i in bits(S));value=lambda r:sum(z*v[i] for i,z in r.items())
 assert all(mass(I)<F(2,5) for I in MAXI) and mass(255)<F(1,2) and mass(38144)<mass(27136)
 assert all(w[i]<F(1,5) for i in V)
 assert all(w[i]+w[j]>0 for i,j in [(8,9),(11,12),(9,14),(12,15)]) and value(energy(ALL))>F(4,25)
 for kind,I,j in masks:
  if mass(I)<=F(1,2)<=mass(I|(1<<j)):assert value(momentrow(I,j,kind))>F(1 if kind=='ordinary' else 2,25)
 for A,B in shores:
  if mass(A)<=F(1,2) and mass(B)<=F(1,2):assert max(value(p0row(A)),value(p0row(B)))>F(2,25)
 for x in tangents:
  r,b=tangentrow(x['v'],F(x['t']));assert value(r)>=b

from types import SimpleNamespace
a=SimpleNamespace(timeout_ms=3000)
rows=['(set-option :produce-proofs true)','(set-logic QF_LRA)',f'(set-option :timeout {a.timeout_ms})']
rows += [f'(declare-const {n} Real)' for n in names];rows += [f'(assert (>= {n} 0))' for n in names]
def A(expr):rows.append('(assert '+expr+')')
A('(= '+linear(sumrow(ALL))+' 1)')
for i in V:A('(= '+linear({col[i,j]:1 for j in V})+' w'+str(i)+')')
for I in MAXI:A('(< '+linear(sumrow(I))+' (/ 2 5))')
A('(< '+linear(sumrow(255))+' (/ 1 2))');A('(< '+linear(combine((sumrow(38144),1),(sumrow(27136),-1)))+' 0)')
for i,j in [(8,9),(11,12),(9,14),(12,15)]:A(f'(> (+ w{i} w{j}) 0)')
A('(> '+linear(energy(ALL))+' (/ 4 25))')
for i in V:A(f'(< w{i} (/ 1 5))')
for i in V:
 for S in MAXI:A('(<= '+linear(combine((matprod(1<<i,S),1),({i:1},F(-2,5))))+' 0)')
 A('(<= '+linear(combine((matprod(1<<i,255),1),({i:1},F(-1,2))))+' 0)')
 A('(<= '+linear(combine((matprod(1<<i,38144),1),(matprod(1<<i,27136),-1)))+' 0)')
 for j in V:A('(<= '+linear({col[i,j]:1,i:F(-1,5)})+' 0)')
for S in INDS:
 nb=0
 for i in bits(S):nb|=N[i]
 T=ALL^(S|nb)
 if not T:continue
 A('(< '+linear(combine((matprod(S,T),1),(sumrow(T),F(-1,10))))+' (/ 1 25))')
for c in range(65536):
 if c.bit_count()!=5 or any((N[v]&c).bit_count()!=2 for v in bits(c)):continue
 bad=sum(1<<i for i in V if (N[i]&c).bit_count()<=1);tw=ALL^(c|bad)
 A('(> '+linear(combine((sumrow(bad),13),(sumrow(tw),6)))+' (/ 2 5))')

# Products of known nonnegative affine forms yield additional valid linear moment rows.
forms=[({i:F(1)},F(0)) for i in V]+[({i:F(-1)},F(1,5)) for i in V]
forms += [({i:F(-1) for i in bits(S)},F(2,5)) for S in MAXI]
forms += [({i:F(-1) for i in bits(255)},F(1,2)),(combine((sumrow(27136),1),(sumrow(38144),-1)),F(0))]
seen_rlt=set();rlt_rows=[]
for ia,(aa,ac) in enumerate(forms):
 for ib,(bb,bc) in enumerate(forms[ia:],start=ia):
  rr={}
  for i,u in aa.items():
   for j,v in bb.items():rr[col[i,j]]=rr.get(col[i,j],0)+u*v
  for i in V:
   vv=ac*bb.get(i,0)+bc*aa.get(i,0)
   if vv:rr[i]=rr.get(i,0)+vv
  op='>'
  expression='('+op+' '+linear(rr)+' '+f(-ac*bc)+')'
  if expression in seen_rlt:continue
  seen_rlt.add(expression);A(expression);rlt_rows.append(expression)

from scipy.optimize import linprog
import numpy as np
def vec(expr):
 if isinstance(expr,str):
  if expr in names:
   d={names.index(expr):F(1)};return d,F(0)
  return {},F(expr)
 op=expr[0]
 if op=='+':
  d={};c=F(0)
  for x in expr[1:]:
   dd,cc=vec(x);c+=cc
   for k,v in dd.items():d[k]=d.get(k,0)+v
  return {k:v for k,v in d.items() if v},c
 if op=='*':
  p,q=expr[1:];d,c=vec(p);e,b=vec(q)
  assert not d or not e
  return ({k:v*b for k,v in d.items()},c*b) if d else ({k:c*v for k,v in e.items()},c*b)
 if op=='/':
  assert len(expr)==3
  return {},F(expr[1])/F(expr[2])
 raise ValueError(expr)
ineq=[];rhs=[];eq=[];eqr=[];strict=[]
for row in rows:
 if not row.startswith('(assert'):continue
 rel=sxp(row)[1];op=rel[0]
 assert op in ('>=','>','<','<=','=')
 d,c=vec(rel[1]);e,b=vec(rel[2]);v=[d.get(i,0)-e.get(i,0) for i in range(152)];bound=b-c
 if op in ('>=','>'):v=[-z for z in v];bound=-bound
 if op=='=':eq.append(v+[F(0)]);eqr.append(bound)
 else:
  st=F(1) if op in ('<','>') else F(0);ineq.append(v+[st]);rhs.append(bound);strict.append(bool(st))

from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.linalg import qr
from sympy import Matrix,Rational
import argparse,time
p=argparse.ArgumentParser();p.add_argument('--seconds',type=float,default=75);p.add_argument('--rounds',type=int,default=12);p.add_argument('--solve-seconds',type=float,default=4);p.add_argument('--seed');p.add_argument('--out',required=True);args=p.parse_args()
out=Path(args.out);out.mkdir(parents=True,exist_ok=True);start=time.monotonic()
BASE=[row[:] for row in ineq];RHS=rhs[:];EQ=[row[:] for row in eq];EQR=eqr[:]
masks=[];shores=[];tangents=[];events=[];last=None;terminal='initialized'
UP=[F(1,5)]*16+[F(1,25)]*136+[F(1,20)]
def newrow(c,threshold,strict=True):return [F(c.get(i,0)) for i in range(152)]+[F(1 if strict else 0)],F(threshold)
def guardchoices():
 gs=[]
 for kind,I,j in masks:
  gs.append([newrow(combine((sumrow(I),-1)),F(-1,2)),newrow(sumrow(I|(1<<j)),F(1,2)),newrow(combine((momentrow(I,j,kind),-1)),F(-1 if kind=='ordinary' else -2,25))])
 for A,B in shores:
  gs.append([newrow(combine((sumrow(A),-1)),F(-1,2)),newrow(combine((sumrow(B),-1)),F(-1,2)),newrow(combine((p0row(A),-1)),F(-2,25)),newrow(combine((p0row(B),-1)),F(-2,25))])
 return gs
def exactlp(ii,bb):
 rem=args.seconds-(time.monotonic()-start)
 if rem<=0:raise TimeoutError('overall time limit')
 r=linprog([0]*152+[-1],A_ub=np.array(ii,float),b_ub=np.array(bb,float),A_eq=np.array(EQ,float),b_eq=np.array(EQR,float),bounds=[(0,float(u)) for u in UP],method='highs',options={'time_limit':min(args.solve_seconds,rem)})
 if not r.success or r.x[-1]<1e-9:return None,{'lp_status':r.status,'margin':None if r.x is None else float(r.x[-1])}
 for lim in [1000000,1000000000]:
  x=[F(float(z)).limit_denominator(lim) for z in r.x]
  if all(sum(a*b for a,b in zip(v,x))==t for v,t in zip(EQ,EQR)) and all(sum(a*b for a,b in zip(v,x))<=t for v,t in zip(ii,bb)) and all(z>=0 for z in x):return x,{'rationalized':lim,'margin':str(x[-1])}
 nz=np.flatnonzero(r.x>1e-8);acts=EQ+[v for v,t in zip(ii,bb) if abs(float(t)-np.dot(np.array(v,float),r.x))<1e-8];actb=EQR+[t for v,t in zip(ii,bb) if abs(float(t)-np.dot(np.array(v,float),r.x))<1e-8]
 if abs(r.x[-1]-.05)<1e-8:acts.append([F(0)]*152+[F(1)]);actb.append(F(1,20))
 ar=np.array(acts,float)[:,nz];_,rr,piv=qr(ar.T,mode='economic',pivoting=True);ids=piv[:len(nz)]
 if np.linalg.matrix_rank(ar[ids])!=len(nz):return None,{'basis_failed':True}
 mat=Matrix([[Rational(acts[k][i].numerator,acts[k][i].denominator) for i in nz] for k in ids]);b=Matrix([Rational(actb[k].numerator,actb[k].denominator) for k in ids])
 xs=mat.inv(method='DM')*b;x=[F(0)]*153
 for i,z in zip(nz,xs):x[i]=F(int(z.p),int(z.q))
 good=all(sum(a*b for a,b in zip(v,x))==t for v,t in zip(EQ,EQR)) and all(sum(a*b for a,b in zip(v,x))<=t for v,t in zip(ii,bb)) and all(z>=0 for z in x)
 return (x if good else None),{'exact_basis':bool(good),'basis_dimension':len(nz),'margin':str(x[-1])}
def propose():
 gs=guardchoices()
 if not gs:return exactlp(BASE,RHS)
 nb=sum(map(len,gs));n=153+nb;aa=[row+[F(0)]*nb for row in BASE];rr=RHS[:];at=153;selected=[]
 for g in gs:
  inds=[]
  for row,b in g:
   B=F(1,100)+max(F(0),sum(max(F(0),z)*u for z,u in zip(row,UP))-b)
   v=row+[F(0)]*nb;v[at]=B;aa.append(v);rr.append(b+B);inds.append(at);at+=1
  v=[F(0)]*n
  for i in inds:v[i]=F(-1)
  aa.append(v);rr.append(F(-1));selected.append(inds)
 co=np.zeros(n);co[152]=-1;integrality=np.r_[np.zeros(153),np.ones(nb)]
 constraints=[LinearConstraint(np.array(aa,float),np.full(len(aa),-np.inf),np.array(rr,float)),LinearConstraint(np.array([row+[F(0)]*nb for row in EQ],float),np.array(EQR,float),np.array(EQR,float))]
 rem=args.seconds-(time.monotonic()-start)
 if rem<=0:raise TimeoutError('overall time limit')
 r=milp(co,integrality=integrality,bounds=Bounds(np.zeros(n),np.r_[np.array(UP,float),np.ones(nb)]),constraints=constraints,options={'time_limit':min(args.solve_seconds,rem),'mip_rel_gap':0.01})
 if r.x is None:return None,{'milp_status':r.status,'message':r.message}
 chosen=[next(k for k,i in enumerate(inds) if r.x[i]>.5) for inds in selected]
 ii=BASE[:];bb=RHS[:]
 for k,g in zip(chosen,gs):v,b=g[k];ii.append(v);bb.append(b)
 x,info=exactlp(ii,bb);return x,{'milp_status':r.status,'selected_branches':chosen,**info}
def snapshot():
 q=rows[:]
 for kind,I,j in masks:q.append('(assert '+maskterm(I,j,kind)+')')
 for A,B in shores:q.append('(assert '+shoreterm(A,B)+')')
 for x in tangents:
  v,b=tangentrow(x['v'],F(x['t']));q.append('(assert (>= '+linear(v)+' '+f(b)+'))')
 txt='\n'.join(q)+'\n(check-sat)\n';(out/'query.smt2').write_text(txt)
 result={'z3':'not used in proposal','rlt_rows':len(rlt_rows),'strict_rlt_rows':2080,'conditional_full_support_reduction':True,'initial_linear_rows':len(BASE)-len(tangents),'target_verified':False,'scope':'Floating MILP selects a branch; exact rational LP basis, all guards, and integer oracle rechecked. Each added PSD tangent is an integer direction and exact rational center. Assumes the additionally strict core/balance, justified by a proposed finite-closed-mask perturbation reduction; not yet a Lean-verified bridge. This is not a global UNSAT certificate.','terminal':terminal,'elapsed':round(time.monotonic()-start,3),'seed_counts':seed_counts,'events':events,'mask_cuts':masks,'shore_cuts':shores,'psd_tangents':tangents,'last_model':list(map(str,last)) if last is not None else None,'query_sha256':hashlib.sha256(txt.encode()).hexdigest()}
 (out/'result.json').write_text(json.dumps(result,indent=2)+'\n');return result
if args.seed:
 seed=json.loads(Path(args.seed).read_text())
 for kind,I,j in seed['mask_cuts']:
  assert kind in ('ordinary','paired') and 0<=I<=ALL and 0<=j<16 and not(I>>j&1);key=[kind,I,j]
  if key not in masks:masks.append(key)
 for A0,B0 in seed['shore_cuts']:
  assert 0<=A0<=ALL and 0<=B0<=ALL and not A0&B0;key=sorted([A0,B0])
  if key not in shores:shores.append(key)
 for x in seed['psd_tangents']:
  assert len(x['v'])==16 and all(type(q)is int for q in x['v'])
  x={'v':x['v'],'t':str(F(round(F(x['t'])*4096),4096))}
  if x in tangents:continue
  tangents.append(x);r,b=tangentrow(x['v'],F(x['t']));row,bb=newrow({i:-z for i,z in r.items()},-b,False);BASE.append(row);RHS.append(bb)
seed_counts=[len(masks),len(shores),len(tangents)]
try:
 snapshot()
 for k in range(args.rounds):
  x,info=propose();event={'iteration':k,'proposal':info};events.append(event)
  if x is None:terminal='proposal_unresolved';break
  assert x[-1]>0;last=x[:152];exact_validate(last,masks,shores,tangents);event['exact_model']=list(map(str,last));o=oracle(last);event['oracle']=o
  count=0
  for kind,I,j in o['mask_cuts']:
   key=[kind,I,j];assert key not in masks;masks.append(key);count+=1
  for A,B in o['shore_cuts']:
   key=sorted([A,B]);assert key not in shores;shores.append(key);count+=1
  for x in o['psd_cuts']:
   if x in tangents:continue
   r,b=tangentrow(x['v'],F(x['t']));assert sum(z*last[i] for i,z in r.items())<b
   tangents.append(x);row,bb=newrow({i:-z for i,z in r.items()},-b,False);BASE.append(row);RHS.append(bb);count+=1
  if count==0:terminal='surviving_psd_relaxation';break
  terminal='running';snapshot();print('round',k,'cuts',len(masks),len(shores),len(tangents),flush=True)
 else:terminal='round_limit'
except TimeoutError as exc:terminal='total_time_limit';events.append({'exception':str(exc)})
except BaseException as exc:terminal='error';events.append({'exception':repr(exc)});raise
finally:
 r=snapshot();print('RESULT',json.dumps({k:r[k] for k in ['terminal','elapsed','query_sha256']}),flush=True)
