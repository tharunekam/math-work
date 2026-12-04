#!/usr/bin/env python3
"""Generate a clone-capacity Farkas/RUP certificate. The independent Node checker needs no solver."""
import ctypes as ct, pathlib,collections,re,sys,json,math
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
from functools import lru_cache
V16=range(16)
def v(m):return np.array([(m>>i)&1 for i in V16])
w=json.load(open(sys.argv[1]))
assert w['degree']=='341/1000' and w['halfGrid']==1000
N=w['neighborMasks'];MAXI=w['maximalIndependentMasks']
cells=[tuple(sorted(map(tuple,c))) for s in w['witnesses'] for c in s['groupCovers']]
tests=sorted(set(t for c in cells for t in c))
A=[-v(1<<i) for i in V16]+[v(m) for m in N]+[v(m) for m in MAXI]+[v(255),v(38144)-v(27136),v(65535),-v(65535)]
B=[0]*16+[341]*16+[400]*30+[500,0,1000,-1000]
A=np.array(A);B=np.array(B)
class ProofSolver:
 def __init__(self):
  self.lib=ct.CDLL('libz3.so.4')
  self.lib.Z3_mk_config.restype=ct.c_void_p
  self.lib.Z3_mk_context.argtypes=[ct.c_void_p];self.lib.Z3_mk_context.restype=ct.c_void_p
  self.lib.Z3_set_param_value.argtypes=[ct.c_void_p,ct.c_char_p,ct.c_char_p]
  self.lib.Z3_eval_smtlib2_string.argtypes=[ct.c_void_p,ct.c_char_p];self.lib.Z3_eval_smtlib2_string.restype=ct.c_char_p
  conf=self.lib.Z3_mk_config();self.lib.Z3_set_param_value(conf,b'proof',b'true')
  self.context=self.lib.Z3_mk_context(conf);self.masks={}
 def run(self,s):
  result=self.lib.Z3_eval_smtlib2_string(self.context,s.encode()).decode().strip()
  if '(error' in result:raise RuntimeError(result)
  return result
def lin(a):
 lis=[f'w{i}' if n==1 else f'(- w{i})' for i,n in enumerate(a) if n]
 return lis[0] if len(lis)==1 else "(+ "+" ".join(lis)+")"
def setup():
 z=ProofSolver()
 def smt(s):return z.run(s)
 smt('(set-logic QF_LRA)')
 smt(''.join(f'(declare-const w{i} Real)'for i in range(16)))
 idx={t:i for i,t in enumerate(tests)}
 for a,b in zip(A,B):smt(f'(assert (<= {lin(a)} {b}))')
 for c in cells:smt('(assert (or '+' '.join(f'(< {lin(v(m))} {h})' for m,h in c)+'))')
 return z
dec={}; terms={}; forms={}; stmts={}; atoms=[];idx={}
theory=set();learn=[];counts=collections.Counter()
def parse(s):
 toks=iter(re.findall(r'\(|\)|[^()\s]+',s))
 def r(t):
  if t!='(':return t
  ans=[]
  for u in toks:
   if u==')':return tuple(ans)
   ans.append(r(u))
  raise ValueError("unclosed")
 return r(next(toks))
def V(i=16,k=0):
 t=[0]*17;t[i]=k;return tuple(t)
@lru_cache(None)
def term(x):
 if isinstance(x,str):
  if x in dec:return term(dec[x])
  if x.startswith('w'):return V(int(x[1:]),1)
  return V(16,int(Fraction(x)))
 op,*xs=x
 if op=='+':return tuple(map(sum,zip(*(term(y) for y in xs))))
 if op=='-':
  if len(xs)==1:return tuple(-i for i in term(xs[0]))
  return tuple(a-b for a,b in zip(term(xs[0]),term(xs[1])))
 if op=='*':
  a,b=map(term,xs)
  if any(a[:16]):a,b=b,a
  assert not any(a[:16]);return tuple(a[16]*i for i in b)
 raise ValueError(('term',x))
def atom(t):
 from functools import reduce
 g=reduce(math.gcd,t)
 assert g
 t=tuple(i//g for i in t)
 if t not in idx:idx[t]=len(atoms)+1;atoms.append(t)
 return idx[t]
@lru_cache(None)
def lit(x):
 if isinstance(x,str):
  if x in dec:return lit(dec[x])
  raise ValueError(('lit',x))
 typ,*zz=x
 if typ=='not':return -lit(zz[0])
 if typ in ['>=','<=','<','>']:
  l,r=map(term,zz);t=tuple(a-b for a,b in zip(l,r))
  if typ in ['<=','>']:t=tuple(-a for a in t)
  return atom(t)*(1 if typ in ['>=','<='] else -1)
 raise ValueError(('lit',x))
@lru_cache(None)
def clause(x):
 if isinstance(x,str):
  if x=='false':return ()
  if x in dec:return clause(dec[x])
 if isinstance(x,tuple) and x[0]=='or':return tuple(lit(q) for q in x[1:])
 return (lit(x),)
def canon(c):return tuple(sorted(set(c),key=lambda i:(abs(i),i)))
def proof(x):
 if isinstance(x,str):
  if x.startswith('@'):return stmts[x]
  raise ValueError(('proof-string',x))
 op,*xs=x
 if isinstance(op,tuple) and op[:2]==('_','th-lemma'):
  cc=list(clause(xs[-1]))
  for pr in xs[:-1]:
   prem=clause(proof(pr))
   assert len(prem)==1,(pr,prem)
   cc.append(-prem[0])
  c=canon(cc)
  if not any(-i in c for i in c):theory.add(c)
  return xs[-1]
 # Follow all nested proof expressions, ignoring well-typed rewrite/equality subexpressions.
 for y in xs[:-1]:
  if isinstance(y,tuple):
   if isinstance(y[0],tuple) or y[0] in ('lemma','unit-resolution','mp','trans','monotonicity','rewrite','hypothesis','asserted','symm'):proof(y)
 if op=='lemma':learn.append(canon(clause(xs[-1])))
 return xs[-1]
def input_cnf():
 out=[]
 for vs,b in zip(A,B):
  t=tuple(-int(a) for a in vs)+(int(b),)
  out.append((atom(t),))
 for c in cells:
  out.append(canon(-atom(tuple(map(int,v(m)))+(-h,)) for m,h in c))
 return out
def extract(raw_proof):
 ori=input_cnf()
 for i,line in enumerate(raw_proof.splitlines()[2:]):
  if line.startswith('(let (('):
   key,tail=line[7:].split(' ',1)
   expr=parse(tail)
   if key.startswith('@'):stmts[key]=proof(expr)
   else:dec[key]=expr
  else:
   assert line.startswith('(unit-resolution'),line[:100]
   proof(parse(line))
 print('INPUT',len(ori),'ATOMS',len(atoms),'THEORY',len(theory),'LEARN',len(learn),flush=True)
 return ori
def exact(c):
 # Negating atom T(x)>=0 gives T(x)<0, i.e. t.x < -constant. Negating its
 # negative gives T(x)>=0, i.e. -t.x<=constant.
 vv=[tuple((1 if i>0 else -1)*a for a in atoms[abs(i)-1]) for i in c];A=np.array(vv,dtype=int)
 rhs=-A[:,-1];mat=np.vstack([A[:,:16].T,np.ones(len(c),dtype=int)])
 target=[0]*16+[1];res=linprog(rhs,A_eq=mat,b_eq=target,bounds=(0,None),method='highs')
 if not res.success:return None
 def q(res):
  rats=[Fraction(float(a)).limit_denominator(10**7) for a in res.x]
  den=math.lcm(*(a.denominator for a in rats));z=[int(a*den) for a in rats]
  if any(sum(t*int(a) for t,a in zip(z,col))!=0 for col in A[:,:16].T):return None
  r=sum(t*int(b)for t,b in zip(z,rhs));s=sum(t for t,i in zip(z,c) if i>0)
  if r<0 or r==0 and s>0:return z
  return None
 o=q(res)
 if o is not None:return o
 res=linprog([-int(i>0)for i in c],A_eq=np.vstack([mat,rhs]),b_eq=target+[0],bounds=(0,None),method='highs')
 return q(res) if res.success else None
def build(d):
 clauses=[];occ=collections.defaultdict(list);units=[];known={}
 def add(c):
  k=len(clauses);clauses.append(c);known[tuple(sorted(c))]=k
  for x in c:occ[x].append(k)
  if len(c)==1:units.append(k)
  return k
 for c in d['original']:add(c)
 for c,z in d['theory']:add(c)
 def rup(c):
  why={-x:-1 for x in c};queue=list(why)
  # 0/1 input rows must also propagate without waiting for an external trigger.
  def reason(k):
   needed=set();stack=[k]
   while stack:
    i=stack.pop()
    if i in needed:continue
    needed.add(i)
    for lit in clauses[i]:
     r=why.get(-lit,-1)
     if r>=0:stack.append(r)
   return [x for x in order if x in needed]+[k]
  order=[]
  def one(k):
   u=0
   for lit in clauses[k]:
    if lit in why:return None
    if -lit not in why:
     if u:return None
     u=lit
   if u:
    why[u]=k;queue.append(u);order.append(k)
    return None
   return reason(k)
  for k in units:
   h=one(k)
   if h is not None:return h
  j=0
  while j<len(queue):
   l=queue[j];j+=1
   for k in occ[-l]:
    h=one(k)
    if h is not None:return h
  return None
 tc=[];pending=[]
 for c in [*d['learn'],[]]:
  if tuple(sorted(c)) in known:continue
  h=rup(c)
  if h is None:pending.append(c);continue
  tc.append([c,h]);add(c)
 for j in range(10):
  if not pending or () in known:break
  remained=[]
  for c in pending:
   if tuple(sorted(c)) in known:continue
   h=rup(c)
   if h is None:remained.append(c);continue
   tc.append([c,h]);add(c)
  if len(remained)==len(pending):break
  pending=remained
 print('RUP success',() in known,'learned',len(tc),'ungrounded',len(pending),'hints',sum(len(h)for c,h in tc),flush=True)
 if () not in known:return
 # Reachability pruning: retain exactly clauses supporting the final contradiction.
 n0=len(d['original']);n1=n0+len(d['theory']);used=set();stack=[known[()]]
 while stack:
  k=stack.pop()
  if k in used:continue
  used.add(k)
  if k>=n1:stack.extend(tc[k-n1][1])
 # Keep all official axioms to make their indexing canonical. Prune all other nodes.
 selected=sorted(set(range(n0)).union(used));ren={k:i for i,k in enumerate(selected)}
 tout=[d['theory'][k-n0] for k in selected if n0<=k<n1]
 r=[(c,[ren[h] for h in hints]) for k in selected if k>=n1 for c,hints in [tc[k-n1]]]
 out={'format':'vega-clone-farkas-rup-v1','atoms':d['atoms'],'theory':tout,'rup':r}
 print('pruned theory',len(tout),'derived',len(r),'hints',sum(len(h)for c,h in r),flush=True)
 return out

def main():
 z=setup()
 if z.run('(check-sat)')!='unsat':raise RuntimeError('candidate proof unavailable')
 ori=extract(z.run('(get-proof)'))
 tt=[];bad=[]
 for i,c in enumerate(sorted(theory,key=lambda x:(len(x),x))):
  ex=exact(c)
  if ex is None:bad.append(c)
  else:
   keep=[(j,n) for j,n in zip(c,ex) if n]
   tt.append(([j for j,n in keep],[n for j,n in keep]))
 print('checked linear',len(tt),'miss',len(bad),'projection columns',len(atoms),flush=True)

 d=dict(original=ori,atoms=atoms,theory=tt,learn=learn)
 cert=build(d)
 if cert is None:raise ValueError('could not derive empty clause')
 pathlib.Path(sys.argv[2]).write_text(json.dumps(cert,separators=(',',':')))
if __name__=='__main__':main()
