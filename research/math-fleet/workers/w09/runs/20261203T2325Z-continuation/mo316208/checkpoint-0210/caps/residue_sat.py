"""Complete-scope exact-rational residue SAT for one frozen-packet cap size."""
import argparse,collections,json,math,pathlib,subprocess,tempfile,time
from search_cap import HERE,goal,verify
from diagram_cap import blocked
from validate import validate
from search import Formula,moduli,simplify,encode_residue,CADICAL

def at_most(f,items,k):
 if k>=len(items):return
 if not k:
  f.clauses.extend([[-v] for v in items]);return
 prev=[]
 for x in items:
  cur=[f.fresh() for j in range(min(k,len(prev)+1))]
  f.clauses.append([-x,cur[0]])
  for j,u in enumerate(prev):
   f.clauses.append([-u,cur[j]])
   if j+1<k:f.clauses.append([-x,-u,cur[j+1]])
   else:f.clauses.append([-x,-u])
  prev=cur

def build(C,free_sink=False,*,required=None,forbidden=frozenset(),hole_budget=None,vertex_holes=None,group_choices=None,group_literals=None):
 req=set(goal(C,None if free_sink else 0) if required is None else required);roof=max((i for i,k in req),default=0);f=Formula();keys={};slots=collections.defaultdict(list)
 for s in range(1,2*roof):
  ds=range(1+(s%2==0),min(s,2*roof-s)+1,2)
  orientations={}
  for d in ds:
   signs={0}
   for sign in [-1,1]:
    a=(s-d*sign)//2;b=(s+d*sign)//2
    if (a,0) in req and (b,1) in req and (a,b) not in forbidden: signs.add(sign)
   if len(signs)>1:orientations[d]=signs
  if not orientations:continue
  M=math.lcm(*orientations)
  co={d:M//d for d in orientations};ms=moduli(co,M)
  simplify(orientations,ms,co);edges={}
  for d,options in orientations.items():
   for sign in sorted(options-{0}):
    a=(s-d*sign)//2;b=(s+d*sign)//2;v=f.fresh()
    edges[d,sign]=keys[a,b]=v;slots[a,0].append(v);slots[b,1].append(v)
   if len(options)==3:f.clauses.append([-edges[d,1],-edges[d,-1]])
  for m in ms:encode_residue(f,orientations,edges,co,m)
 sinks={}
 if hole_budget is not None:
  holes=[]
  for i,k in sorted(req):
   v=f.fresh();slots[i,k].append(v)
   if k:holes.append(v)
  at_most(f,holes,hole_budget)
 elif free_sink:
  for i,k in req:
   if k==0 and i%2==C%2:
    v=f.fresh();sinks[i]=v;slots[i,0].append(v)
  f.exactly_one(list(sinks.values()))
 if vertex_holes is not None:
  vacancy=[]
  for i,k in sorted(req):
   if k or (i,1) not in req:continue
   v=f.fresh();vacancy.append(v);slots[i,0].append(v);slots[i,1].append(v)
  at_most(f,vacancy,vertex_holes)
 if group_choices is not None:
  selectors=[]
  for es in group_choices:
   x=f.fresh();selectors.append(x);group_literals[x]=es
   for a,b in es:slots[a,0].append(x);slots[b,1].append(x)
  f.exactly_one(selectors)
 for slot in req:f.exactly_one(slots[slot])
 return f,keys,sinks

def main():
 p=argparse.ArgumentParser();p.add_argument('--free-sink',action='store_true');p.add_argument('sizes',nargs='+',type=int);p.add_argument('--seconds',type=int,default=15);p.add_argument('--seed',type=int,default=1);p.add_argument('--log',required=True);args=p.parse_args()
 for C in args.sizes:
  start=time.monotonic();f,keys,sinks=build(C,args.free_sink);covers=0;status='UNKNOWN'
  with tempfile.TemporaryDirectory() as temp:
   cnf=pathlib.Path(temp)/'r.cnf'
   while True:
    f.save(cnf);rem=args.seconds-(time.monotonic()-start)
    if rem<=0:break
    try:z=subprocess.run([CADICAL,'-q',f'--seed={args.seed}',str(cnf)],capture_output=True,timeout=rem)
    except subprocess.TimeoutExpired:break
    if z.returncode==20:status='UNSAT';break
    if z.returncode!=10:raise RuntimeError((z.returncode,z.stderr))
    assign={int(x)for l in z.stdout.splitlines() if l.startswith(b'v ') for x in l[2:].split() if int(x)>0}
    es=[ab for ab,v in keys.items()if v in assign];sink=next((i for i,v in sinks.items()if v in assign),0);verify(C,es,sink);covers+=1;cycles=blocked(C,set(es),sink)
    if not cycles:
     verification=validate(C,es,sink=sink)
     status='SAT';(HERE/('candidate-'+str(C)+'.json')).write_text(json.dumps({'C':C,'sink':sink,'edges':es,'verification':verification},indent=2)+'\n');break
    if covers==1:(HERE/('degreeonly-'+str(C)+'.json')).write_text(json.dumps({'C':C,'sink':sink,'edges':es,'variable_arc_cycle_cuts':cycles})+'\n')
    for cyc in cycles:f.clauses.append([-keys[e] for e in cyc])
  out=dict(C=C,free_sink=args.free_sink,vars=f.n,arcs=len(keys),clauses=len(f.clauses),status=status,covers=covers,seconds=round(time.monotonic()-start,3))
  row=json.dumps(out);print(row,flush=True)
  with open(args.log,'a')as log:print(row,file=log)
if __name__=='__main__':main()
