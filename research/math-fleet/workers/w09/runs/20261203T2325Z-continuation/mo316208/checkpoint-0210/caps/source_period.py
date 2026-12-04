"""Full source-periodic semi-infinite cap model with all midpoint equations across its seam."""
import argparse,json,math,os,shutil,subprocess,tempfile,time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from search_cap import HERE
from search import Formula,CADICAL,moduli,simplify,encode_residue
from verify_orbit import certify

def build(B,q,D):
 f=Formula();X={};sinks={};vars_by=defaultdict(list)
 def canonical(u):return u if u<B else B+(u-B)%q
 for c in range(B+q):
  for d in range(-D,D+1):
   if not d or c+d<0:continue
   z=f.fresh();X[c,d]=z;vars_by[c].append(z)
  if c<B:sinks[c]=f.fresh();vars_by[c].append(sinks[c])
  f.exactly_one(vars_by[c])
 f.exactly_one(list(sinks.values()))
 # All high incoming equations repeat every q after every possible predecessor is periodic.
 for v in range(B+D+q):
  incoming=[]
  for d in range(-D,D+1):
   u=v-d
   if u>=0 and (canonical(u),d) in X:incoming.append(X[canonical(u),d])
  f.exactly_one(incoming)
 for S in range(1,2*B+D+2*q+1):
  opts={};arcs={}
  for d in range(1+(S%2==0),min(S,D)+1,2):
   signs={0}
   for s in [-1,1]:
    a,b=(S-s*d)//2,(S+s*d)//2;v=X.get((canonical(a),s*d))
    if v is not None:signs.add(s);arcs[d,s]=v
   if len(signs)>1:opts[d]=signs
  if not opts:continue
  M=math.lcm(*opts);co={d:M//d for d in opts};ms=moduli(co,M);simplify(opts,ms,co)
  for (d,s),x in arcs.items():
   if s not in opts[d]:f.clauses.append([-x])
  for d,ss in opts.items():
   if len(ss)==3:f.clauses.append([-arcs[d,-1],-arcs[d,1]])
  for m in ms:encode_residue(f,opts,arcs,co,m)
 return f,X,sinks,canonical

def normal(B,q,nxt):
 groups=defaultdict(list)
 for x in range(B,B+q):
  y=x+nxt[x];t=(x+y)//(2*q);groups[(x+y)%(2*q)].append((x-t*q,y-t*q))
 per=[]
 for r,g in groups.items():
  assert not sum(Fraction(1,u-v) for u,v in g);left=min(z for e in g for z in e);t=-( (left-B)//q )*q
  per.extend((u+t-B,v+t-B)for u,v in g)
 cut={(B+u)%q:B+u for u,v in per};pre=[]
 for x in range(max(cut.values())+1):
  if x>=cut[x%q]:continue
  j=x if x<B else B+(x-B)%q
  if j in nxt:pre.append((x,x+nxt[j]))
 return pre,per

def run(q,args):
 B,D=args.B,args.D;t0=time.monotonic();f,X,sinks,can=build(B,q,D);ct=0;status='UNKNOWN';Z=0
 with tempfile.TemporaryDirectory()as tmp:
  while (rem:=args.seconds-(time.monotonic()-t0))>0:
   cnf=Path(tmp)/'source.cnf';f.save(cnf)
   try:z=subprocess.run([args.solver,'-q',f'--seed={args.seed}',str(cnf)],capture_output=True,timeout=rem)
   except subprocess.TimeoutExpired:break
   if z.returncode==20:status='UNSAT';break
   assert z.returncode==10;ass={int(x) for l in z.stdout.splitlines() if l.startswith(b'v ')for x in l.split()[1:] if int(x)>0};nxt={u:d for (u,d),x in X.items() if x in ass};sink=next(s for s,x in sinks.items() if x in ass);ct+=1;pre,per=normal(B,q,nxt);v=certify(B,q,sink,pre,per,True)
   if v['status']=='VERIFIED':
    status='SAT';data={'base':B,'q':q,'sink':sink,'prefix':pre,'period':per,'windings':v['windings_inward'],'verification':v,'search':vars(args)}
    with open(HERE/'capped-orbits.jsonl','a')as out:print(json.dumps(data),file=out)
    break
   if v['status']=='BAD_WIND':
    remr=set(range(B,B+q));added=0
    while remr:
     first=min(remr);now=first;cy=[]
     while can(now) in remr:
      u=can(now);remr.remove(u);d=nxt[u];cy.append(X[u,d]);now+=d
     if now==first:f.clauses.append([-x for x in cy]);added+=1
    assert added;Z+=added
   else:
    # There is a cap-touching finite cycle. Keep its actual edges as a short cut.
    H=B+(q+6)*D+3*q+30;seen=set();nc=0
    for u in range(H+1):
     loc={};x=u
     while 0<=x<=H and x not in loc and x not in seen and can(x) in nxt:loc[x]=len(loc);x+=nxt[can(x)]
     if x in loc:
      vv={X[can(w),nxt[can(w)]]for w,j in loc.items() if j>=loc[x]};f.clauses.append([-y for y in vv]);nc+=1
     seen.update(loc)
    assert nc
 line=json.dumps({'q':q,'B':B,'D':D,'variables':f.n,'arc_variables':len(X),'models':ct,'zero_wind_cuts':Z,'status':status,'seconds':round(time.monotonic()-t0,2)});print(line,flush=True)
 with open(HERE/'source-period-search.jsonl','a')as out:print(line,file=out)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('q',nargs='+',type=int);p.add_argument('--B',type=int,default=32);p.add_argument('--D',type=int,default=63);p.add_argument('--seconds',type=float,default=100);p.add_argument('--seed',type=int,default=865);p.add_argument('--solver',default=os.environ.get('CADICAL') or shutil.which('cadical') or CADICAL);a=p.parse_args()
 for q in a.q:run(q,a)
