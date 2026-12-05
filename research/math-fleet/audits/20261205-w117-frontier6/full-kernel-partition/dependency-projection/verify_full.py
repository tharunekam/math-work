"""Project the complete original guard, then check every retained leaf on the unaugmented source."""
from pathlib import Path
import gzip,hashlib,json,subprocess,tempfile,time
D=Path(__file__).resolve().parent
R=D.parents[1]
sha=lambda b:hashlib.sha256(b).hexdigest()
formula=R/'input/inputs/formula.cnf'
assert sha(formula.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
assert sha((R/'checked_tree.cpp').read_bytes())=='060f7a9261e09828764f53b7fb061bed1206f3c642a3b0ecb27e7388b4580d33'
with tempfile.TemporaryDirectory() as folder:
 w=Path(folder)
 for inp,out in [(D/'project.cpp',w/'project'),(R/'checked_tree.cpp',w/'check')]:
  subprocess.run(['g++','-O3','-std=c++20',str(inp),'-o',str(out)],check=True)
 for tag in ['rTTTTT','rTTTFT','rFTTTT','r']:
  p=R/'complete-checked'
  meta=json.loads((p/(tag+('-joined.json' if tag=='r' else '-verified.json'))).read_bytes())
  raw=gzip.decompress((p/(tag+'.ptree.gz')).read_bytes())
  assert sha(raw)==meta['raw_tree_sha256']
  (w/'source').write_bytes(raw);before=time.monotonic()
  cmd=[str(w/'project'),str(formula),str(w/'source'),str(w/'result'),*map(str,meta['guard'])]
  rec=json.loads(subprocess.check_output(cmd,text=True));pcost=time.monotonic()-before
  assert set(rec['root_support'])<=set(meta['guard'])
  before=time.monotonic();checked=json.loads(subprocess.check_output([str(w/'check'),str(formula),str(w/'result'),*map(str,rec['root_support'])],text=True))
  assert checked['verified'] and checked['operations']==rec['projected_ops']
  result=(w/'result').read_bytes();packed=gzip.compress(result,6,mtime=0)
  o=dict(source_sha256=sha(raw),source_guard=meta['guard'],formula_sha256=sha(formula.read_bytes()),project_cpp_sha256=sha((D/'project.cpp').read_bytes()),projected_sha256=sha(result),projected_gzip_sha256=sha(packed),project_seconds=round(pcost,3),check_seconds=round(time.monotonic()-before,3),projection=rec,independent_check=checked)
  (D/(tag+'.ptree.gz')).write_bytes(packed);(D/(tag+'-independent.json')).write_text(json.dumps(o,indent=2)+'\n')
  print(tag,rec['source_ops'],rec['projected_ops'],len(rec['root_support']),checked['total_hints'],flush=True)
