"""Complete-scope exact-rational residue SAT for one frozen-packet cap size."""
import argparse,collections,json,math,pathlib,subprocess,tempfile,time
from search_cap import HERE,goal,verify
from search import Formula,moduli,simplify,encode_residue,CADICAL

def build(C,free_sink=False):
 req=set(goal(C,None if free_sink else 0));roof=max(i for i,k in req);f=Formula();keys={};slots=collections.defaultdict(list)
 for s in range(1,2*roof):
  ds=range(1+(s%2==0),min(s,2*roof-s)+1,2)
  orientations={}
  for d in ds:
   signs={0}
   for sign in [-1,1]:
    a=(s-d*sign)//2;b=(s+d*sign)//2
    if (a,0) in req and (b,1) in req: signs.add(sign)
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
 if free_sink:
  for i,k in req:
   if k==0 and i%2==C%2:
    v=f.fresh();sinks[i]=v;slots[i,0].append(v)
  f.exactly_one(list(sinks.values()))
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
    es=[ab for ab,v in keys.items()if v in assign];sink=next((i for i,v in sinks.items()if v in assign),0);verify(C,es,sink);covers+=1;nxt=dict(es);visited=set();cycles=[]
    for a in nxt:
     if a in visited:continue
     local=[];s=set();x=a
     while x in nxt and x not in s and x not in visited:s.add(x);local.append(x);x=nxt[x]
     if x in s:cycles.append(local[local.index(x):])
     visited.update(local)
    if not cycles:
     status='SAT';(HERE/('candidate-'+str(C)+'.json')).write_text(json.dumps({'C':C,'sink':sink,'edges':es},indent=2)+'\n');break
    if covers==1:(HERE/('degreeonly-'+str(C)+'.json')).write_text(json.dumps({'C':C,'sink':sink,'edges':es,'cycles':cycles})+'\n')
    for cyc in cycles:f.clauses.append([-keys[a,nxt[a]] for a in cyc])
  out=dict(C=C,free_sink=args.free_sink,vars=f.n,arcs=len(keys),clauses=len(f.clauses),status=status,covers=covers,seconds=round(time.monotonic()-start,3))
  row=json.dumps(out);print(row,flush=True)
  with open(args.log,'a')as log:print(row,file=log)
if __name__=='__main__':main()
