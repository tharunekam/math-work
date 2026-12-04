"""Replay archived PARI/GP and Python exact-output certificates for ratio 4."""
from argparse import ArgumentParser
from pathlib import Path
import os
import subprocess
import sys
import shutil
import tempfile

root=Path(__file__).resolve().parent
lane=root.parents[1]
parser=ArgumentParser()
parser.add_argument("--gp",required=True)
gp=Path(parser.parse_args().gp).resolve()
env=dict(os.environ)
lib=gp.parent.parent/'lib/x86_64-linux-gnu'
if lib.is_dir():
    env['LD_LIBRARY_PATH']=str(lib)+':'+env.get('LD_LIBRARY_PATH','')
def check(cmd, expected):
    s=subprocess.run(cmd,capture_output=True,env=env)
    if s.returncode or s.stderr:
        raise SystemExit(s.stderr.decode())
    if s.stdout!=(root/expected).read_bytes():
        raise SystemExit(f"receipt mismatch in {expected}")
    print("verified", expected)
std=[str(gp),'-q','-s','600M']
even=lane/'general/ratio2/twist4-certificate/even.gp'
next_ratio=lane/'c/next-ratio'
check(std+[str(root/'trace.gp')],'trace.txt')

for test in ['dup_samples','pole','height_bits']:
    check(std+[str(even),str(root/(test+'.gp'))],test+'.txt')
with tempfile.TemporaryDirectory() as tmp:
    work=Path(tmp)
    shutil.copy(root.parent/'ratio32-arch/duplication.py', work/'duplication.py')
    shutil.copy(root/'dup_samples.txt', work/'dup_samples.txt')
    check([sys.executable,str(work/'duplication.py')],'duplication.json')
check([sys.executable,str(root/'height_verify.py')],'heights.json')
