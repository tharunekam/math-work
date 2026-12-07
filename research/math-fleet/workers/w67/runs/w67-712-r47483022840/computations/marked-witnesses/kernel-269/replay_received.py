"""Replay any self-contained marked-finite module receipt bundle in a fresh directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha1
import argparse,json,subprocess,os

def blob(path):
    b=path.read_bytes()
    return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
p=argparse.ArgumentParser()
p.add_argument('lean',type=Path)
p.add_argument('source',type=Path,help='root containing the FleetHelpers directory')
p.add_argument('receipt',type=Path,help='JSON array of previously verified modules in import order')
args=p.parse_args()
compiler=args.lean.resolve();source=args.source.resolve();receipts=json.loads(args.receipt.read_text())
revision=subprocess.run([compiler,'--githash'],check=True,text=True,capture_output=True).stdout.strip()
assert revision=='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
with TemporaryDirectory()as tmp:
    work=Path(tmp)
    env=dict(os.environ,LEAN_PATH=str(work))
    for old in receipts:
        mod=Path(*old['module'].split('.'))
        inp=(source/mod).with_suffix('.lean');out=(work/mod).with_suffix('.olean')
        assert old['source_git_blob']==blob(inp) and old['lean_git']==revision and old['exit_status']==0
        out.parent.mkdir(parents=True,exist_ok=True)
        run=subprocess.run([compiler,'-j','1','-R',source,'-o',out,inp],env=env,capture_output=True,text=True)
        assert run.returncode==0,(mod,run.stdout,run.stderr)
        assert run.stdout==old['stdout'] and run.stderr==old['stderr'],(mod,run.stdout,run.stderr)
        print(old['module'],run.returncode,flush=True)
