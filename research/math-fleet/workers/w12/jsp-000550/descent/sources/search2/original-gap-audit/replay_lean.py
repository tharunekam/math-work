"""Rebuild the imported local proof and check the determinant certificate in a clean directory."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--runner',type=Path,default=HERE/'../../../runtime-audit/run_lean.py')
    ap.add_argument('--transport',type=Path,default=HERE/'../../c/Transport.lean')
    args=ap.parse_args()
    inputs=[args.transport.resolve(),HERE/'TwoPrimePowerObstruction.lean']
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp);proofs=[]
        for src in inputs:
            copy=root/src.name;shutil.copyfile(src,copy)
            run=subprocess.run([sys.executable,str(args.runner.resolve()),str(copy),'-o',str(copy.with_suffix('.olean'))],text=True,capture_output=True)
            if run.returncode:
                sys.stderr.write(run.stdout+run.stderr)
                sys.exit(run.returncode)
            rec=json.loads(copy.with_suffix('.lean.receipt.json').read_text())
            assert rec['exit_code']==0 and sha(src)==rec['source_sha256_before']==rec['source_sha256_after']
            assert not rec['runtime_lock_busy']
            proofs.append({'source':src.name,'sha256':sha(src),'exit_code':0,'log':copy.with_suffix('.lean.log').read_text()})
        result={'lean_version':rec['lean_version'],'mathlib':rec['mathlib_commit'],'formal_conjectures':rec['formal_conjectures_commit'],'proofs':proofs}
        print(json.dumps(result,indent=2))

if __name__=='__main__':main()
