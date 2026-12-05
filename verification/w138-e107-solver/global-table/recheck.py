"""Fresh kernel replay of the complete W138 clause table using the pinned upstream Lean."""
from pathlib import Path
import argparse,hashlib,json,os,re,shutil,subprocess,time,tempfile
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--lean',default='lean');p.add_argument('--output',type=Path)
 p.add_argument('--stage',type=Path);a=p.parse_args()
 path=Path(__file__).resolve().parent
 receipt=json.loads((path/'TABLE_RECEIPT.json').read_text())
 version=subprocess.check_output([a.lean,'--version'],text=True).strip()
 if receipt['lean'] not in version or receipt['lean_commit'] not in version:raise RuntimeError(version)
 entries={r['module']:r for r in receipt['modules']}
 source=path/'src'
 def run(stage):
  stage.mkdir(exist_ok=True,parents=True)
  checked=[];ready=set()
  def one(m):
   if m in ready:return
   f=source/(m+'.lean');info=entries[m]
   if sha(f)!=info['source_sha256']:raise RuntimeError(m+' source digest mismatch')
   for dep in re.findall(r'(?m)^import (W138\w+)$',f.read_text()):one(dep)
   dst=stage/f.name;shutil.copyfile(f,dst);obj=dst.with_suffix('.olean')
   command=[a.lean,'-j1','-DwarningAsError=true','-o',obj.name,dst.name];begin=time.monotonic()
   q=subprocess.run(command,cwd=stage,env={**os.environ,'LEAN_PATH':str(stage.resolve())+os.pathsep+os.environ.get('LEAN_PATH','')},text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
   if q.returncode or q.stdout:raise RuntimeError((m,q.returncode,q.stdout))
   ready.add(m);checked.append(dict(module=m,sha256=sha(dst),olean_sha256=sha(obj),command=command,seconds=round(time.monotonic()-begin,3),exit=q.returncode,stdout=q.stdout))
   print(m,checked[-1]['seconds'],flush=True)
  one('W138Raw');assert ready==set(entries)
  result=dict(version=version,modules=checked,canonical_candidate_sha256=receipt['input_sha256'],literal_table_values=receipt['numbers'])
  if a.output:a.output.write_text(json.dumps(result,indent=2)+'\n')
 if a.stage:run(a.stage.resolve())
 else:
  with tempfile.TemporaryDirectory() as td:run(Path(td))
if __name__=='__main__':main()
