"""Compare all 589 field-coordinate rows and the complete non-image GP transcript."""
from pathlib import Path
import sys,subprocess
gp=sys.argv[1]
r=subprocess.run([gp,'-fq','-s','255M','transfer.gp'],capture_output=True,timeout=1200)
assert r.returncode==0 and not r.stderr,(r.returncode,r.stderr[:750])
lines=r.stdout.splitlines(keepends=True);pre=b''.join(v for v in lines if v.startswith((b'BOUND ',b'CRT ',b'CONTROL ',b'ALL ABSOLUTE NORMS ')));rows=[v[6:] for v in lines if v.startswith(b'IMAGE ')]
from hashlib import sha256
(P:=Path(__file__).resolve().parent/'checkpoint17-replay'/'transfer-complete-stdout.sha256').write_text(sha256(r.stdout).hexdigest()+'\n')
assert len(rows)==589 and b''.join(rows)==Path('images.jsonl').read_bytes() and pre==Path('reconstruction.txt').read_bytes()
sys.stdout.buffer.write(pre)
