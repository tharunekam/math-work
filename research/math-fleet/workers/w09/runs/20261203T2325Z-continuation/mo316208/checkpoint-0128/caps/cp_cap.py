"""Full midpoint-balance cap with a common route depot enforcing acyclicity."""
import argparse,json,math,os,sys,time
from collections import defaultdict
from pathlib import Path
sys.path.insert(0,'/tmp/oma-w09-cpsat')
from ortools.sat.python import cp_model
from boundary import PACKET
from search_cap import goal,verify,HERE,candidates,tile_library
from search import moduli,simplify
from diagram_cap import blocked
from adaptive_cap import holes
from validate import validate

def model(C,budget,initial,tiles=False,flux=False):
 m=cp_model.CpModel();req=set(goal(C,None));V=sorted({v for v,k in req});roof=max(V);idx={v:i+1 for i,v in enumerate(V)};X={};arcs=[];out=defaultdict(list);inc=defaultdict(list);constant=m.new_constant(1)
 for S in range(1,2*roof):
  opts={}
  for d in range(1+(S%2==0),min(S,2*roof-S)+1,2):
   signs={0}
   for s in [-1,1]:
    a,b=(S+s*d)//2,(S-s*d)//2
    if (a,0) in req and (b,1) in req:signs.add(s)
   if len(signs)>1:opts[d]=signs
  if not opts:continue
  M=math.lcm(*opts);co={d:M//d for d in opts};simplify(opts,moduli(co,M),co)
  ds=[d for d in opts if len(opts[d])>1];M=math.lcm(*ds);terms=[]
  for d in ds:
   this=[]
   for s in sorted(opts[d]-{0}):
    a,b=(S+s*d)//2,(S-s*d)//2;v=m.new_bool_var('');X[a,b]=v;arcs.append((idx[a],idx[b],v));out[a].append(v);inc[b].append(v);this.append(v);terms.append((s*(M//d),v))
   if len(this)==2:m.add_at_most_one(this)
  if not terms:continue
  if sum(abs(w) for w,_ in terms)<2**60:
   m.add(sum(w*v for w,v in terms)==0)
  else:
   for mod in moduli({d:M//d for d in ds},M):
    ts=[(w%mod,v) for w,v in terms if w%mod];maxq=sum(w for w,v in ts)//mod
    q=m.new_int_var(0,maxq,'');m.add(sum(w*v for w,v in ts)==mod*q)
 by={ (C-a)%8:(a,b) for a,b in PACKET}
 def fn(v):
  a,b=by[v%8];return v+a-b
 known_into=set();Vs=set(V)
 for v in V:
  if (v,0) in req:continue
  w=fn(v);seen=set()
  while w not in Vs and w<=C+125:
   assert w not in seen;seen.add(w);w=fn(w)
  dest=idx[w] if w in Vs else 0
  arcs.append((idx[v],dest,constant))
  if dest:assert w not in known_into;known_into.add(w)
 for v in V:
  if (v,1) not in req and v not in known_into:arcs.append((0,idx[v],constant))
 Hi={};Ho={}
 for v,k in sorted(req):
  x=m.new_bool_var('')
  if k:arcs.append((0,idx[v],x));Hi[v]=x;inc[v].append(x)
  else:arcs.append((idx[v],0,x));Ho[v]=x;out[v].append(x)
 for v,k in req:m.add_exactly_one(inc[v] if k else out[v])
 m.add_multiple_circuit(arcs);m.add(sum(Hi.values())<=budget);m.minimize(sum(Hi.values()))
 if flux:
  m.add(sum(((a%2==0)-(b%2==0))*v for (a,b),v in X.items() if (a-b)%2)==(4 if C%2 else -4))
 if tiles:
  ev=tile_library(32,4);odd=json.loads((HERE/'fullodd63.json').read_text());catalog={frozenset(es) for es,_ in candidates(C,ev,odd,False,req)};hints=set()
  if initial is not None:
   groups=defaultdict(set)
   for a,b in initial:groups[a+b].add((a,b))
   hints={frozenset(g) for g in groups.values()};catalog|=hints
  supporters=defaultdict(list)
  for t in sorted(catalog,key=lambda t:sorted(t)):
   b=m.new_bool_var('');
   if initial is not None:m.add_hint(b,int(t in hints))
   for e in t:supporters[e].append(b)
  for e,x in X.items():m.add(sum(supporters[e])==x)
 if initial is not None:
  es=set(initial);incoming={b for a,b in es};outgoing={a for a,b in es}
  assert es<=set(X)
  for e,v in X.items():m.add_hint(v,int(e in es))
  for a,v in Hi.items():m.add_hint(v,int(a not in incoming))
  for a,v in Ho.items():m.add_hint(v,int(a not in outgoing))
 return m,X,Hi,Ho

class Accept(cp_model.CpSolverSolutionCallback):
 def __init__(self,C,arc,inp,oup,seed):super().__init__();self.C=C;self.arc=arc;self.inp=inp;self.oup=oup;self.seed=seed;self.best=None;self.count=0
 def on_solution_callback(self):
  es={e for e,x in self.arc.items() if self.value(x)};lost=[a for a,v in self.inp.items() if self.value(v)];C=self.C;raw=holes(C,es);assert sorted(lost)==sorted(i for i,k in raw if k);assert not blocked(C,es,0);self.count+=1;self.best=len(lost)
  rec={'C':C,'missing_in':len(lost),'edges':sorted(es),'seed':self.seed}
  with open(HERE/f'cp-partials-{C}-{self.seed}.jsonl','a') as f:print(json.dumps(rec),file=f)
  print('incumbent',C,len(lost),self.wall_time,flush=True)
  if not lost:
   sink=next(a for a,v in self.oup.items() if self.value(v));verify(C,es,sink);rec.update(sink=sink,verification=validate(C,es,sink=sink));(HERE/f'cp-candidate-{C}.json').write_text(json.dumps(rec,indent=2)+'\n');self.stop_search()

def main():
 p=argparse.ArgumentParser();p.add_argument('C',type=int);p.add_argument('--budget',type=int,default=0);p.add_argument('--seeds',nargs='*',default=[]);p.add_argument('--seconds',type=float,default=160);p.add_argument('--seed',type=int,default=1);p.add_argument('--workers',type=int,default=1);p.add_argument('--tiles',action='store_true');p.add_argument('--flux',action='store_true');p.add_argument('--log',action='store_true');a=p.parse_args();initial=None;budget=a.budget
 for n in a.seeds:
  for line in Path(n).read_text().splitlines():
   d=json.loads(line)
   if d['C']==a.C:
    es={tuple(e) for e in d['edges']}
    if a.flux and sum((u%2==0)-(v%2==0) for u,v in es)!=(4 if a.C%2 else -4):continue
    if initial is None or len(es)>len(initial):initial=es
 if initial is not None:budget=min(budget,sum(k for v,k in holes(a.C,initial)))
 m,X,i,o=model(a.C,budget,initial,a.tiles,a.flux);err=m.validate();assert not err,err
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=a.seconds;solver.parameters.num_search_workers=a.workers;solver.parameters.random_seed=a.seed;solver.parameters.log_search_progress=a.log;solver.parameters.max_presolve_iterations=2;cb=Accept(a.C,X,i,o,a.seed);st=solver.solve(m,cb)
 row={'C':a.C,'initial_budget':budget,'tiles':a.tiles,'flux':a.flux,'seed':a.seed,'edge_variables':len(X),'status':solver.status_name(st),'seconds':solver.wall_time,'incumbents':cb.count,'best_holes':cb.best,'best_bound':solver.best_objective_bound};s=json.dumps(row);print(s,flush=True)
 with open(HERE/'cp-cap.jsonl','a') as f:print(s,file=f)
if __name__=='__main__':main()
