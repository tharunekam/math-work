"""Try a single odd connector and independently neutralize both even-jump parities."""
import argparse,json,random,subprocess,tempfile,time
from collections import Counter,defaultdict
from pathlib import Path
from search_cap import HERE,candidates,verify,goal,tile_library
from residue_sat import build
from search import CADICAL
from validate import validate
from diagram_cap import blocked

def components(C,es):
    remaining=set(goal(C,None))-{s for a,b in es for s in [(a,0),(b,1)]}
    out=[]
    for p in [1-C%2,C%2]:
        req={(a//2,k) for a,k in remaining if a%2==p};free=p==C%2
        f=sum((1 if not k else -1) for a,k in req if a%2==0)
        if not free and f%4 or free and f%4 not in (0,1):return None
        # Subtracting an unknown OUT makes this scaled parity condition necessary.
        sink_parity=0 if f%4==1 else 1
        out.append((p,req,free,sink_parity))
    return out

def getchild(C,part,secs,seed):
    p,req,free,sp=part;f,keys,sinks=build(sp,free,required=req);last=time.monotonic();sols=[]
    with tempfile.TemporaryDirectory() as t:
        cnf=Path(t)/'c.cnf'
        while True:
            f.save(cnf);rem=secs-(time.monotonic()-last)
            if rem<=0:return 'UNKNOWN',sols
            try:z=subprocess.run([CADICAL,'-q',f'--seed={seed}',str(cnf)],capture_output=True,timeout=rem)
            except subprocess.TimeoutExpired:return 'UNKNOWN',sols
            if z.returncode==20:return 'UNSAT',sols
            if z.returncode!=10:raise RuntimeError((z.returncode,z.stderr))
            vals={int(x) for l in z.stdout.splitlines() if l.startswith(b'v ') for x in l[2:].split() if int(x)>0};es={e for e,v in keys.items() if v in vals};sx=next((i for i,v in sinks.items() if v in vals),None);lift={(2*a+p,2*b+p) for a,b in es};cs=blocked(C,lift,0)
            if not cs:sols.append((lift,None if sx is None else 2*sx+p));return 'SAT',sols
            for c in cs:f.clauses.append([-keys[(a//2,b//2)] for a,b in c]);

def main():
    o=argparse.ArgumentParser();o.add_argument('Cs',nargs='+',type=int);o.add_argument('--odds',default='/tmp/mo316208-upper-odd87.json');o.add_argument('--seconds',type=float,default=150);o.add_argument('--per',type=float,default=1.5);o.add_argument('--seed',type=int,default=884);o.add_argument('--mixed',type=int,default=0);o.add_argument('--trials',type=int,default=100);a=o.parse_args();odd=[t for t in json.loads(Path(a.odds).read_text()) if len(t)<=8];t0=time.monotonic();rng=random.Random(a.seed);work=[];counts=Counter();childcount=0
    for C in a.Cs:
        req=goal(C,None);rs=candidates(C,[],odd,False,req)
        variants=[es for es,f in rs if f==(4 if C%2 else -4)]
        if a.mixed:
            q=set(req);demand=[sum(1-2*k for v,k in q if v%4==p) for p in [0,1]];pools=defaultdict(list)
            mix,unused=[],None
            for es,fl in candidates(C,tile_library(min(35,(C+5)//2),4),[],False,req):
                if len({a%2 for a,b in es})!=2:continue
                eff=tuple(sum((u%4==p)-(v%4==p) for u,v in es)%4 for p in [0,1]);
                if eff!=(0,0):pools[eff].append(es)
            attempts=set()
            for _ in range(a.trials*10):
                es=list(rng.choice(variants));used={t for u,v in es for t in [(u,0),(v,1)]};raw=[demand[p]-sum((u%4==p)-(v%4==p) for u,v in es) for p in [0,1]];raw[C%2]-=rng.randrange(2)
                need=[(p,raw[p]%4) for p in [0,1] if raw[p]%4]
                if len(need)>a.mixed:continue
                for p,value in need:
                    key=(value,0) if p==0 else (0,value);choices=pools[key];placed=False
                    if choices:
                        for j in range(20):
                            extra=rng.choice(choices);slots={t for u,v in extra for t in [(u,0),(v,1)]}
                            if slots&used:continue
                            es.extend(extra);used|=slots;placed=True;break
                    if not placed:break
                else:
                    key=tuple(sorted(es));parts=components(C,es)
                    if key in attempts or parts is None:continue
                    attempts.add(key);work.append((C,es,parts))
                    if len(attempts)>=a.trials:break
        else:
            for es in variants:
                parts=components(C,es)
                if parts is not None:work.append((C,es,parts))
    rng.shuffle(work);work.sort(key=lambda w:len(w[1])+rng.uniform(-3,3));print('compatible choices',len(work),flush=True)
    for C,base,parts in work:
        if time.monotonic()-t0>a.seconds:break
        sol=[]
        for k,part in enumerate(parts):
            st,ls=getchild(C,part,a.per,a.seed);counts[k,st]+=1
            if not ls:break
            sol.append(ls[0]);childcount+=1
            with open(HERE/'split-child.jsonl','a') as f:print(json.dumps({'C':C,'connector':base,'p':part[0],'edges':sorted(ls[0][0]),'sink':ls[0][1]}),file=f)
        if len(sol)==2:
            es=set(base)|sol[0][0]|sol[1][0];sink=sol[1][1];verify(C,es,sink);cy=blocked(C,es,sink)
            if not cy:
                data={'C':C,'sink':sink,'edges':sorted(es),'verification':validate(C,es,sink=sink)};(HERE/f'split-candidate-{C}.json').write_text(json.dumps(data,indent=2)+'\n');counts['full','SAT']+=1;break
            counts['full','CYCLIC']+=1
    line=json.dumps({'seconds':round(time.monotonic()-t0,2),'Cs':a.Cs,'mixed':a.mixed,'admissible_split_variants':len(work),'counts':{str(k):v for k,v in counts.items()},'signed_child_covers':childcount});print(line,flush=True)
    with open(HERE/'split-cap.jsonl','a') as out:print(line,file=out)
if __name__=='__main__':main()
