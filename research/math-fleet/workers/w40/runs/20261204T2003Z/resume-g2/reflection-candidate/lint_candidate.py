"""Verify official lint in a detached upstream checkout and record its base."""
from pathlib import Path
import hashlib,json,subprocess,shutil,sys
r=Path(__file__).resolve().parent;proof=next(r.glob('Erdos107*.lean'));p=Path(sys.argv[1]).resolve()
def git(*cmd):return subprocess.run(['git','-C',str(p),*cmd],text=True,capture_output=True,check=True).stdout
dst=p/'proofs'/proof.name;dst.parent.mkdir(exist_ok=True)
prior=git('status','--porcelain');assert prior in ('','?? proofs/'+dst.name+'\n','?? proofs/\n'),prior
assert git('ls-files','--','proofs/'+dst.name)==''
shutil.copyfile(proof,dst)
cmd=['python','-I','tools/lint.py','proofs/'+dst.name,'data/catalog.json']
q=subprocess.run(cmd,cwd=p,text=True,capture_output=True)
d=dict(base=git('rev-parse','HEAD').strip(),status_before=prior,status_after=git('status','--porcelain'),command=cmd,exit=q.returncode,
       stdout=q.stdout,stderr=q.stderr,source_sha256=hashlib.sha256(proof.read_bytes()).hexdigest(),bytes=proof.stat().st_size,
       lint_blob=git('rev-parse','HEAD:tools/lint.py').strip(),target_reduction_blob=git('rev-parse','HEAD:reductions/'+proof.name.removesuffix('.H1.lean')+'.lean').strip())
(r/'official-lint.json').write_text(json.dumps(d,indent=2)+'\n');print(q.returncode,q.stdout[:1800],q.stderr[:200]);raise SystemExit(q.returncode)
