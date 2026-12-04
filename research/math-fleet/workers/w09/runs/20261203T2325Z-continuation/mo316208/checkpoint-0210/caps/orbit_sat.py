"""Jointly solve for a free cap and a repeating family of neutral patterns at its inward end."""
import argparse,json,random,sys,time
from collections import defaultdict
from pathlib import Path
sys.path.insert(0,'/tmp/oma-w09-cpsat')
from ortools.sat.python import cp_model
from search_cap import HERE,tile_library
from verify_orbit import certify

def make(B,q,tiles,one):
 m=cp_model.CpModel();D=max(max(a,b) for row in tiles for a,b in row);H=B+D+q-1;slots=defaultdict(list);rows=[];drift=[];quots=defaultdict(list)
 for p in range(B+q):
  repeat=p>=B
  for es in tiles:
   if repeat and (len({a%q for a,b in es})!=len(es) or len({b%q for a,b in es})!=len(es)):continue
   x=m.new_bool_var('');row=tuple((p+a,p+b) for a,b in es);rows.append((x,p,row));
   for a,b in row:
    if repeat:
     for u in range(a,H+1,q):slots[u,0].append(x)
     for v in range(b,H+1,q):slots[v,1].append(x)
     quots[a%q,b%q].append(x)
    else:slots[a,0].append(x);slots[b,1].append(x)
   if repeat:drift.append((sum(b-a for a,b in es),x))
 sinks={i:m.new_bool_var('') for i in range(B+D)};m.add_exactly_one(sinks.values())
 for i,x in sinks.items():slots[i,0].append(x)
 for i in range(H+1):
  for k in (0,1):m.add_exactly_one(slots[i,k])
 m.add(sum(w*x for w,x in drift)==-q)
 if one:
  rs=[]
  for (a,b),xs in quots.items():
   v=m.new_bool_var('');m.add(sum(xs)==v)
   if a==b:m.add(v==0)
   else:rs.append((a,b,v))
  m.add_circuit(rs)
 return m,rows,sinks

def search(q,a,tiles):
 t0=time.monotonic();m,rows,sinks=make(a.B,q,tiles,a.one);count=0;winds=[];seen=set();sol=cp_model.CpSolver();sol.parameters.num_search_workers=1;sol.parameters.random_seed=a.seed;sol.parameters.max_presolve_iterations=2;sol.parameters.cp_model_probing_level=1;status='UNKNOWN'
 while time.monotonic()-t0<a.seconds:
  sol.parameters.max_time_in_seconds=max(.05,a.seconds-(time.monotonic()-t0));st=sol.solve(m)
  if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):status=sol.status_name(st);break
  sel=[(x,p,es) for x,p,es in rows if sol.value(x)];sink=next(i for i,x in sinks.items()if sol.value(x));pre=[e for x,p,es in sel if p<a.B for e in es];per=[(u-a.B,v-a.B) for x,p,es in sel if p>=a.B for u,v in es];cert=certify(a.B,q,sink,pre,per,True);count+=1;winds.append(cert.get('windings',cert.get('windings_inward')))
  if cert['status']=='VERIFIED':
   data={'base':a.B,'q':q,'sink':sink,'prefix':pre,'period':per,'windings':cert['windings_inward'],'verification':cert,'search':vars(a)}
   with open(HERE/'capped-orbits.jsonl','a') as f:print(json.dumps(data),file=f)
   status='SAT';break
  if cert['status']=='BAD_WIND':
   off={u%q:v-u for u,v in per};rem=set(range(q))
   while rem:
    r=min(rem);u=r;cy=set()
    while u%q in rem:rem.remove(u%q);cy.add(u%q);u+=off[u%q]
    if u==r:
     cut=[x.Not() for x,p,es in sel if p>=a.B and any((u-a.B)%q in cy for u,v in es)];m.add_bool_or(cut)
  else:
   m.add_bool_or([x.Not() for x,p,es in sel]+[sinks[sink].Not()])
 line=json.dumps({'q':q,'B':a.B,'r':a.r,'k':a.k,'rows':len(rows),'one':a.one,'covers':count,'observed_winds':winds[:12],'result':status,'seconds':round(time.monotonic()-t0,3)});print(line,flush=True)
 with open(HERE/'orbit-sat.jsonl','a') as f:print(line,file=f)

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('q',nargs='+',type=int);p.add_argument('--B',type=int,default=30);p.add_argument('--r',type=int,default=24);p.add_argument('--k',type=int,default=4);p.add_argument('--odd',type=int,default=63);p.add_argument('--oddk',type=int,default=6);p.add_argument('--one',action='store_true');p.add_argument('--seconds',type=float,default=45);p.add_argument('--seed',type=int,default=241);a=p.parse_args();even=tile_library(a.r,a.k);odd=[t for t in json.loads((HERE/'fullodd63.json').read_text()) if len(t)<=a.oddk and abs(t[-1])<=a.odd];tiles=[]
 for den,lib in [(1,even),(2,odd)]:
  for t in lib:
   R=abs(t[-1]);
   for s in [-1,1]:tiles.append(tuple(((R+s*d)//den,(R-s*d)//den)for d in t))
 for q in a.q:search(q,a,tiles)
