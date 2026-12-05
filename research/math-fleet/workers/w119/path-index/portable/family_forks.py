"""Inspect a published family in shallow immutable fork heads, retaining the exact inspected OIDs."""
import argparse, tempfile, subprocess as sp,json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('manifest',type=Path)
parser.add_argument('family')
parser.add_argument('output',type=Path)
args=parser.parse_args()
def one(row):
 n,repo,sha=row
 with tempfile.TemporaryDirectory(prefix='oma-lean-paths-fork-',dir='/dev/shm') as tmp:
  git=['git','-c','pack.threads=1','--git-dir='+tmp]
  sp.run(['git','init','--bare','-q',tmp],check=True)
  sp.run(git+['remote','add','origin','https://github.com/'+repo+'.git'],check=True)
  try:
   sp.run(git+['fetch','--quiet','--no-tags','--no-auto-maintenance','--depth=1','--filter=blob:none','origin',sha],check=True,timeout=90,capture_output=True)
   result=[]
   for d in ('proofs','reductions'):
    found=sp.run(git+['ls-tree',sha+':'+d],check=True,capture_output=True)
    for line in found.stdout.splitlines():
     mode,kind,blob,leaf=line.split(None,3)
     if leaf.startswith(args.family.encode()):
      result.append([d+'/'+leaf.decode(),blob.decode()])
   return [n,repo,sha,result]
  except Exception as exc:return [n,repo,sha,{'error':str(exc)[:195]}]
rows=json.loads(args.manifest.read_text())
out=[]
with ThreadPoolExecutor(max_workers=3) as pool:
 for row in pool.map(one,rows):
  out.append(row)
  args.output.write_text(json.dumps(out,separators=(',',':')))
  print(row[0],row[3] if isinstance(row[3],dict) else [(p,b) for p,b in row[3] if '.R1.H1' in p],flush=True)
