"""Fresh, exhaustive three-implementation replay of the final four-maximum section."""
from pathlib import Path
from tempfile import TemporaryDirectory
import collections, hashlib, json, os, shutil, subprocess, sys
base=Path(__file__).resolve().parent
sources=['low-pairs-284.py','last-two-284.py','independent-low-pairs-284.mjs','complete-pairs-284.py','independent-affine-284.cpp','symmetry-284.json','last-two-284.txt']
digest=lambda b:hashlib.sha256(b).hexdigest()
with TemporaryDirectory() as tmp:
 p=Path(tmp)
 for x in sources:shutil.copyfile(base/x,p/x)
 def run(*args):
  return subprocess.run(args,cwd=p,check=True,text=True,capture_output=True).stdout
 run(sys.executable,'low-pairs-284.py');run(sys.executable,'last-two-284.py')
 collision=json.loads((p/'low-pairs-284.json').read_text());assert [r['id'] for r in collision if r['witness'] is None]==[312,458]
 data=json.loads((p/'last-two-284.json').read_text())
 assert [[r['id'],*r['points']] for r in data]==[list(map(int,l.split())) for l in (p/'last-two-284.txt').read_text().splitlines()]
 js=json.loads(run('node','independent-low-pairs-284.mjs'));assert js['remaining']==[312,458]
 compiler=run('c++','--version').splitlines()[0]
 run('c++','-std=c++17','-O3','-Wall','-Wextra','-Werror','independent-affine-284.cpp','-o','audit')
 cp=subprocess.run([str(p/'audit')],cwd=p,input=(p/'last-two-284.txt').read_bytes(),check=True,capture_output=True)
 cpp=cp.stdout.decode().splitlines()
 assert cpp==['312 options 17116 chosen-family 43 oriented-roots 294 nodes 27965 terminals 17095 found 0','458 options 16982 chosen-family 47 oriented-roots 284 nodes 30871 terminals 18670 found 0']
 native=[]
 for idx,total,nodes in [(312,147,8440),(458,142,9306)]:
  raw=run(sys.executable,'complete-pairs-284.py',str(idx),'0','1000','1000000')
  out=[json.loads(l) for l in raw.splitlines() if l.startswith('{')];head,*rows=out
  assert head['roots']==total and [r['root'] for r in rows]==list(range(total))
  assert all(r['status']=='excluded' for r in rows) and sum(r['nodes'] for r in rows)==nodes
  native.append(dict(section=idx,roots=total,nodes=nodes,max_individual_nodes=max(r['nodes'] for r in rows),full_stdout_sha256=digest(raw.encode())))
 print(json.dumps(dict(scope='regular ternary completion, weight-twelve pivot, nonpivot weights (9,1,23,4)',base_commit='386128975a01070768611bf2df7cdb5e00920305',initial_section_count=1008,collision_obstructions=1006,independent_sections=js,cpp=cpp,python=native,compiler=compiler,js=run('node','--version').strip(),python_version=sys.version,source_sha256={x:digest((p/x).read_bytes()) for x in sources},collision_ledger_sha256=digest((p/'low-pairs-284.json').read_bytes()),status='excluded'),indent=2))
