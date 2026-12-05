"""Test whether each guard atom is still needed for the actual fixed proof tree."""
from pathlib import Path
import gzip,hashlib,json,resource,subprocess,time
D=Path(__file__).resolve().parent;R=D.parent
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha((R/'checked_tree.cpp').read_bytes())=='060f7a9261e09828764f53b7fb061bed1206f3c642a3b0ecb27e7388b4580d33'
formula=R/'input/inputs/formula.cnf';assert sha(formula.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
exe=R/'checked_tree_clean'
def no_core():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
report={}
for case,source,key in [('rTTTTT','direct17-projection.json','minimum_input_guard'),('rFTTTT','rFTTTT/generation.json','reduced')]:
 rec=json.loads((R/'fast-propagation'/source).read_bytes());base=rec[key]
 p=R/'complete-checked'/(case+'.ptree.gz');meta=json.loads((R/'complete-checked'/(case+'-verified.json')).read_bytes())
 raw=gzip.decompress(p.read_bytes());assert sha(raw)==meta['raw_tree_sha256']
 tape=Path('/tmp')/('w117-f6-subset-'+case+'.u16');tape.write_bytes(raw)
 memo={};traces=[]
 def test(guard):
  k=tuple(guard)
  if k not in memo:
   start=time.monotonic();r=subprocess.run([str(exe),str(formula),str(tape),*map(str,guard)],capture_output=True,text=True,preexec_fn=no_core)
   memo[k]=dict(guard=list(k),exit=r.returncode,seconds=round(time.monotonic()-start,5),result=json.loads(r.stdout) if r.stdout.strip() else None,diagnostic=r.stderr.strip()[:650])
  return memo[k]['exit']==0
 assert test(base)
 for order in [base,base[::-1]]:
  cur=base[:]
  for v in order:
   cand=[x for x in cur if x!=v]
   if test(cand):cur=cand
  traces.append(cur)
 report[case]=dict(fixed_tree_sha256=sha(raw),minimum_for_original_guard_reconstruction=base,greedy_cores=traces,individual_trials=list(memo.values()))
 (D/'subset-trials.json').write_text(json.dumps(report,indent=2)+'\n')
 print(case,len(base),[(len(c),c) for c in traces],flush=True)
