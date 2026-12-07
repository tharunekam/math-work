from pathlib import Path
import gzip,json,subprocess,tempfile,sys,hashlib
root=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory()as path:
 d=Path(path);exe=d/'scan';subprocess.run(['g++','-O3','-march=native','-std=c++20',root/'one_edge.cpp','-o',exe],check=True)
 summary=[]
 for n,where,expected in [(14,sys.argv[1],(34458,0,0)),(15,sys.argv[2],(23712,257,417))]:
  b=Path(where).read_bytes();b=gzip.decompress(b)if b.startswith(b'\x1f\x8b')else b
  p=subprocess.run([exe,str(n),'7'],input=b,capture_output=True,check=True)
  stats={k:int(v)for k,v in (e.split('=')for e in p.stderr.decode().split())}
  assert tuple(stats[k]for k in ['parents','flagged_parents','one_edge_flags'])==expected
  summary.append(dict(order=n,sha256=hashlib.sha256(b).hexdigest(),**stats))
  if n==15:
   word=d/'witnesses.tsv';word.write_bytes(p.stdout)
   subprocess.run([sys.executable,root/'make.py',word,d],check=True)
   for f in ['example.json','Marked272Example.lean']:assert (d/f).read_bytes()==(root/f).read_bytes()
print(json.dumps(summary,indent=2))
