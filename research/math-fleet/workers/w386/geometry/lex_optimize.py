"""Shrink only reflection-augmented proofs, retaining the original geometry and exact symmetry-premise IDs."""
import json,sys,gzip,time
from pathlib import Path
from lex import build,CERT
sys.path.insert(0,str(CERT));from core_minimize import search,evaluate,encode_trace
Q=Path(__file__).resolve().parent
def run(mode):
 data,_=build(mode);lines=data.decode().splitlines();count,base=map(int,lines[0].split()[2:]);rows=[(None,tuple(map(int,l.split()[:-1]))) for l in lines[1:]];initial=json.load(open(Q/(mode+'-cert.json')));best=4*initial['inputs']+2*initial['literals']+initial['hints']; path=Q/(mode+'-optimized.lrat.gz'); seedp=Q/(mode+'.lrat.gz');trace=path if path.exists() else seedp;current=set()
 for l in gzip.open(trace,'rt'):
  ns=list(map(int,l.split()));z=ns.index(0); current.update(j for j in ns[z+1:-1] if j<=base)
 stats={'mode':mode,'cnf_sha256':initial['cnf_sha256'],'input_sha256':initial['gzip_sha256'],'trials':[]}; dest=Q/(mode+'-optimization.json')
 if dest.exists():
  stats=json.loads(dest.read_bytes());best=stats.get('best',{}).get('score',best)
 for seed in (0,3,6,9,12,16,24,5,8,13):
  if any(t['seed']==seed for t in stats['trials']):continue
  t0=time.monotonic();out=search(rows,count,sorted(current),seed,32);t={'seed':seed,'selected':len(current),'elapsed':round(time.monotonic()-t0,2)}
  if out:
   ins,steps,total=out;t.update(evaluate(ins,steps));t['total_replayed']=total;t['extra_used']=sum(v>35750 for v in ins)
   if t['score']<best:
    # Strictly replay from unchanged input clauses; the upstream routine may strip already satisfied hints.
    known={j:rows[j-1][1] for j in ins}
    for i,cl,hs in steps:
     assigned={-x for x in cl}
     for j,r in enumerate(hs):
      c=known[r];assert not any(x in assigned for x in c);u=[x for x in c if -x not in assigned]
      if j==len(hs)-1:assert not u
      else:assert len(u)==1;assigned.add(u[0])
     known[i]=cl
    assert steps[-1][1]==();buf,binfo=encode_trace(steps);tmp=path.with_suffix('.tmp');tmp.write_bytes(buf);tmp.replace(path);stats['best']={**t,**binfo,'complete_strict_replay':True};best=t['score']
   if len(ins)<len(current):current=set(ins)
  stats['trials'].append(t);tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(stats,indent=2)+'\n');tmp.replace(dest);print(mode,t,'best',best,flush=True)
if __name__=='__main__':
 for m in sys.argv[1:]:run(m)

