"""Re-extract and kernel-check the exact primitive shift equalities in the submission."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time

def sha(b):
    return hashlib.sha256(b).hexdigest()
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',required=True,type=Path)
    parser.add_argument('--source',type=Path,default=Path(__file__).resolve().parent/'certificate/proofs/oeis-a262982.R2.H1.lean')
    parser.add_argument('--receipt',required=True,type=Path)
    args=parser.parse_args()
    lean=args.lean.resolve()
    source=args.source.read_text()
    header='prelude\nimport Init.Data.Nat.Bitwise.Basic\nimport Init.Data.Nat.Gcd\nimport Init.Data.List.Basic\nimport Init.TacticsExtra\nimport Init.Omega\n'
    header+=source[source.index('noncomputable def cop'):source.index('private theorem cop_succ')]
    header+=source[source.index('noncomputable def orSh'):source.index('private theorem orSh_cons')]
    groups=source[source.index('def ys0'):source.index('def YS')].strip().split('\n\n')
    assert len(groups)==32
    rows=[]
    with tempfile.TemporaryDirectory(dir=args.receipt.parent,prefix='native-shifts-')as tmp:
        for i,group in enumerate(groups):
            text=(header+group).replace('ℕ','Nat');f=Path(tmp)/f'shift{i}.lean';f.write_text(text)
            start=time.monotonic();run=subprocess.run([lean,f],capture_output=True)
            row={'part':i,'exit':run.returncode,'stdout':run.stdout.decode(),'stderr':run.stderr.decode(),'seconds':time.monotonic()-start,'sha256':sha(text.encode())}
            rows.append(row);assert run.returncode==0 and not(run.stdout or run.stderr),row
    out={'source_sha256':sha(source.encode()),'lean':subprocess.check_output([lean,'--version'],text=True).strip(),'blocks':rows}
    args.receipt.write_text(json.dumps(out,indent=2)+'\n')
    print(len(rows),'source-bound kernel checks passed')
if __name__=='__main__':main()
