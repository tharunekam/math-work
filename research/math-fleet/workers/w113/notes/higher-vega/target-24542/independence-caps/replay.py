"""Reconstruct each closed independence cap and verify the physical lottery on all pairs."""
from pathlib import Path
import hashlib,json,os,subprocess,sys,tempfile
d=Path(__file__).resolve().parent
name=Path(sys.argv[1]).resolve()if len(sys.argv)>1 else d/'orders-at-eleven-thirtieths.json'
proof=json.loads(name.read_bytes())
partition='roots' in proof
leaves=proof['leaves'] if partition else proof
with tempfile.TemporaryDirectory()as base:
 p=Path(base)
 subprocess.run(['node',d/('emit-partition.mjs' if partition else 'emit-cap-generators.mjs'),p,name],check=True)
 exe=p/'check'
 subprocess.run([os.environ.get('CXX','c++'),'-std=c++20','-O3','-UNDEBUG',d/'verify-cap-orders.cpp','-o',exe],check=True)
 for id,row in leaves.items():
  rules=p/(id+'.rules');v=p/(id+'.txt');orders=row['orders']
  rules.write_text(str(len(orders))+'\n'+''.join(' '.join(map(str,[t]+o))+'\n'for t,o in orders))
  assert hashlib.sha256(v.read_bytes()).hexdigest()==row['primitive_generators_sha256']
  got=json.loads(subprocess.check_output([exe,v,rules]));assert got==row['checked']
  print(id,got,flush=True)
