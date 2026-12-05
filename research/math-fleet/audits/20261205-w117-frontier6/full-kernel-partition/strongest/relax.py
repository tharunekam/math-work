"""Find and independently replay further original-only global exclusions after deleting guard assumptions."""
from pathlib import Path
import hashlib,gzip,json,subprocess,tempfile,time
D=Path(__file__).resolve().parent;R=D.parents[1]
sha=lambda b:hashlib.sha256(b).hexdigest()
src=R/'input/inputs/formula.cnf';assert sha(src.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
records=[]
def keep():
 (D/'deletions.json').write_text(json.dumps(records,indent=2)+'\n')
with tempfile.TemporaryDirectory() as td:
 td=Path(td);out=td/'proof';prod=td/'solve';check=td/'check'
 for inp,exe in [(R/'original_tree.cpp',prod),(R/'checked_tree.cpp',check)]:
  subprocess.run(['g++','-O3','-std=c++20',str(inp),'-o',str(exe)],check=True)
 def try_guard(tag,base,dropped,cap):
  guard=[k for k in base if k!=dropped];t=time.monotonic()
  res=subprocess.run([str(prod),str(src),str(out),str(cap),*map(str,guard)],text=True,capture_output=True)
  v=json.loads(res.stdout);assert (res.returncode==0)==v['complete']
  rec=dict(tag=tag,baseline_guard=base,delete=dropped,guard=guard,cap=cap,search=v,seconds=round(time.monotonic()-t,3))
  if v['complete']:
   raw=out.read_bytes();v2=json.loads(subprocess.check_output([str(check),str(src),str(out),*map(str,guard)],text=True));assert v2['verified'] and len(raw)==2*v2['operations']
   archive=gzip.compress(raw,6,mtime=0);name=tag+'-without-'+str(dropped)+'.ptree.gz';(D/name).write_bytes(archive)
   rec.update(verified=v2,proof_raw_sha256=sha(raw),proof_gzip_sha256=sha(archive),file=name);print(tag,dropped,'won',v2['unit_conflicts'],flush=True)
  records.append(rec);keep();return rec
 for name,num in [('fourteen',14),('fifteen',15)]:
  meta=json.loads((R/'strengthened/second-round'/name/'compact/lean-independent.json').read_bytes())
  g=meta['guard'];assert len(g)==num and sha(gzip.decompress((R/'strengthened/second-round'/name/'verified.ptree.gz').read_bytes()))==meta['original_postfix_sha256']
  for l in sorted(g,key=lambda z:(z>0,-abs(z))):try_guard(name,g,l,12001)
