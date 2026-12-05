"""Greedily remove groups of original cube literals, verifying every accepted exclusion on source geometry."""
from pathlib import Path
import json,subprocess,tempfile,gzip,hashlib,time
D=Path(__file__).resolve().parent;R=D.parents[1];sha=lambda b:hashlib.sha256(b).hexdigest()
form=R/'input/inputs/formula.cnf';assert sha(form.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
with tempfile.TemporaryDirectory() as t:
 t=Path(t);prod=t/'solve';check=t/'check';out=t/'tree'
 import shutil,os
 cache=Path('/dev/shm/w117-f6-remote-verified/bound-source-tools')
 for source,exe,k in [('original_tree.cpp',prod,'solve'),('checked_tree.cpp',check,'check')]:
  if (cache/k).is_file():shutil.copy(cache/k,exe)
  else:subprocess.run(['g++','-O3','-std=c++20',str(R/source),'-o',str(exe)],check=True)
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
   packed=gzip.compress(raw,6,mtime=0);keyhash=sha(json.dumps(guard).encode())[:16];fname='g'+str(len(guard))+'-'+keyhash+'.ptree.gz';(D/'historical-six'/'six-new'/fname).write_bytes(packed)
   rec.update(file=fname,raw_sha256=sha(raw),compressed_sha256=sha(packed),audit=audit)
   print(len(guard),guard,audit['unit_conflicts'],flush=True)
  memo[key]=rec;(D/'historical-six/six-new-historical-search.json').write_text(json.dumps(list(memo.values()),separators=(',',':'))+'\n')
  return rec

 report=json.loads((D/'historical-six/new-source-cuts-2191.json').read_bytes())
 (D/'historical-six'/'six-new').mkdir(exist_ok=True)
 for q in report['newly_closed']:
  if q['kind']=='external1098' and q['index']==944:continue
  run(q['guard'],640001)
