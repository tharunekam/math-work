"""Greedily remove groups of original cube literals, verifying every accepted exclusion on source geometry."""
from pathlib import Path
import json,subprocess,tempfile,gzip,hashlib,time
D=Path(__file__).resolve().parent;R=D.parents[1];sha=lambda b:hashlib.sha256(b).hexdigest()
form=R/'input/inputs/formula.cnf';assert sha(form.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
with tempfile.TemporaryDirectory() as t:
 t=Path(t);prod=t/'solve';check=t/'check';out=t/'tree'
 for file,exe in [('original_tree.cpp',prod),('checked_tree.cpp',check)]:subprocess.run(['g++','-O3','-std=c++20',str(R/file),'-o',str(exe)],check=True)
 memo={}
 def run(guard,budget=18001):
  key=tuple(guard)
  if key in memo and (memo[key]['verified'] or memo[key]['budget']>=budget):return memo[key]
  before=time.monotonic();p=subprocess.run([str(prod),str(form),str(out),str(budget),*map(str,guard)],capture_output=True,text=True)
  result=json.loads(p.stdout);assert (p.returncode==0)==result['complete']
  rec=dict(guard=guard,budget=budget,verified=result['complete'],visits=result['visits'],seconds=round(time.monotonic()-before,3))
  if rec['verified']:
   raw=out.read_bytes();audit=json.loads(subprocess.check_output([str(check),str(form),str(out),*map(str,guard)],text=True))
   assert audit['verified'] and len(raw)==2*audit['operations']
   packed=gzip.compress(raw,6,mtime=0);keyhash=sha(json.dumps(guard).encode())[:16];fname='g'+str(len(guard))+'-'+keyhash+'.ptree.gz';(D/fname).write_bytes(packed)
   rec.update(file=fname,raw_sha256=sha(raw),compressed_sha256=sha(packed),audit=audit)
   print(len(guard),guard,audit['unit_conflicts'],flush=True)
  memo[key]=rec;(D/'minimized.json').write_text(json.dumps(list(memo.values()),separators=(',',':'))+'\n')
  return rec
 for k in ['fourteen','fifteen']:
  meta=json.loads((R/'strengthened/second-round'/k/'compact/lean-independent.json').read_bytes());old=meta['guard'];reds=[v for v in old if v>0];blues=[v for v in old if v<0]
  probes=[reds,[x for x in old if x>0 or x in blues[::2]],[x for x in old if x>0 or x in blues[1::2]]]
  for keep in (1,2):
   for off in range(len(blues)):
    kept=set(blues[(off+i)%len(blues)] for i in range(keep));probes.append([v for v in old if v>0 or v in kept])
  successes=[e for g in probes if (e:=run(g))['verified']]
  if not successes:successes=[run(old,40001)]
  assert any(r['verified'] for r in successes)
  g=min((r for r in successes if r['verified']),key=lambda r:(len(r['guard']),r['visits']))['guard']
  while True:
   trials=[run([x for x in g if x!=v]) for v in g]
   wins=[s for s in trials if s['verified']]
   if not wins:break
   g=min(wins,key=lambda r:r['visits'])['guard']
  print('MINIMUM OF GREEDY PATH',k,g,flush=True)
