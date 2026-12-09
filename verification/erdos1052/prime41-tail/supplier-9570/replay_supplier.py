"""Rebuild the 305 original supplier equalities and their terminal theorem on Lean 4.33.1."""
import argparse,hashlib,json,os,shutil,subprocess,sys
from pathlib import Path
root=Path(__file__).resolve().parent
arg=argparse.ArgumentParser()
arg.add_argument('--original-sources',action='store_true',help='also compile the six archived original project sources')
arg.add_argument('--out',type=Path,default=Path('build'))
args=arg.parse_args()
binary=subprocess.check_output(['lean','--version'],text=True)
if '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in binary:raise SystemExit(binary)
out=args.out.resolve();out.mkdir(exist_ok=True,parents=True)
source=root/'sources'
env={**os.environ,'LEAN_PATH':str(out)}
def h(path):return hashlib.sha256(path.read_bytes()).hexdigest()
for r,want in json.loads((root/'sha256.json').read_text()).items():
 if h(root/r)!=want:raise SystemExit('Integrity check failed for '+r)
def check(name):
 subprocess.run(['leanchecker','-v',name],cwd=out,env=env,check=True)
def compile_module(name,body):
 (out/(name+'.lean')).write_text(body)
 subprocess.run(['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],cwd=out,env=env,check=True)
 check(name)
if args.original_sources:
 for mod in ['Support53791Supplier','Support53791Tables','Support53791RuleData','Support53791RuleInstance','Support53791RuleWords','Support53791RulePacked']:
  compile_module(mod,(root/'original-source'/(mod+'.lean')).read_text())
else:
 for f in (root/'independent-original').glob('ErdOriginalReplay.*'):
  if f.suffix!='.lean':shutil.copy2(f,out/f.name)
 check('ErdOriginalReplay')
 compile_module('ErdSupplierObjects','module\nprelude\npublic import ErdOriginalReplay\n')
mods=[f'SupplierCell{i:03}' for i in range(305)]+['SupplierRoot9570']+[f'Support53791RuleBand{i}' for i in range(10)]+['Support53791RuleProof']
for mod in mods:
 body=(source/(mod+'.lean')).read_text()
 if args.original_sources:
  # Retain every theorem statement and every proof. Original predecessors use Lean's legacy module format.
  body=body.replace('module\nprelude\n','',1).replace('public import','import').replace('public section\n','').replace('import ErdSupplierObjects','import Support53791RulePacked')
 compile_module(mod,body)
print('Verified all 305 cells, ten bands, root check and exact supplierRules.')
