"""Verify a generated variant against pinned upstream lint under its canonical filename."""
from pathlib import Path
import sys,subprocess,json,hashlib,lzma
cand,repo,out=map(Path,sys.argv[1:]);out.mkdir(exist_ok=True,parents=True);proof=next((repo/'proofs').glob('Erdos107*'))
orig=proof.read_bytes()
try:
    proof.write_bytes(cand.read_bytes());cmd=['python','-I','tools/lint.py','proofs/'+proof.name,'data/catalog.json'];q=subprocess.run(cmd,cwd=repo,text=True,capture_output=True)
finally:
    proof.write_bytes(orig)
r=dict(base=subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip(),bytes=cand.stat().st_size,source_sha256=hashlib.sha256(cand.read_bytes()).hexdigest(),command=cmd,exit=q.returncode,stdout=q.stdout,stderr=q.stderr)
(out/'official-lint.json').write_text(json.dumps(r,indent=2)+'\n')
(out/(proof.name+'.xz')).write_bytes(lzma.compress(cand.read_bytes(),preset=9));print(q.returncode,r['bytes'],r['source_sha256']);raise SystemExit(q.returncode)
