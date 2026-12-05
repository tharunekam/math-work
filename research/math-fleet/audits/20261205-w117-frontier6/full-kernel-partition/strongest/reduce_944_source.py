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
   packed=gzip.compress(raw,6,mtime=0);keyhash=sha(json.dumps(guard).encode())[:16];fname='g'+str(len(guard))+'-'+keyhash+'.ptree.gz';(D/'historical-six'/'weaker'/fname).write_bytes(packed)
   rec.update(file=fname,raw_sha256=sha(raw),compressed_sha256=sha(packed),audit=audit)
   print(len(guard),guard,audit['unit_conflicts'],flush=True)
  memo[key]=rec;(D/'historical-six/weaker944-search.json').write_text(json.dumps(list(memo.values()),separators=(',',':'))+'\n')
  return rec

 import random
 (D/'historical-six'/'weaker').mkdir(exist_ok=True)
 ds=json.loads((D/'historical-six/direct944-search.json').read_bytes())[1:]
 ds.sort(key=lambda r:(len(r['guard']),r['visits']))
 seeds=[ds[i]['guard'] for i in [0,1,3,8]];rng=random.Random(944)
 best=[]
 for ix,seed in enumerate(seeds):
  g=seed.copy(); perm=seed.copy();rng.shuffle(perm);perm.sort(key=lambda x:x>0)
  for k in perm:
   nxt=[x for x in g if x!=k]
   if run(nxt,6001)['verified']:g=nxt
  for k in g.copy():
   nxt=[x for x in g if x!=k]
   if run(nxt,64001)['verified']:g=nxt
  best.append(g);(D/'historical-six/weaker944-best.json').write_text(json.dumps(best,indent=2)+'\n')
