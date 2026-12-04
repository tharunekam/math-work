"""Replay the coefficient-6 or coefficient-12 exact arithmetic packet."""
from argparse import ArgumentParser
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import shutil
shared=Path(__file__).resolve().parent
p=ArgumentParser()
p.add_argument('coefficient',type=int,choices=[6,12])
p.add_argument('--gp',required=True)
arg=p.parse_args()
case=shared.parent/f"ratio{arg.coefficient}-arch"
gp=Path(arg.gp).resolve(); env=dict(os.environ)
lib=gp.parent.parent/'lib/x86_64-linux-gnu'
if lib.is_dir(): env['LD_LIBRARY_PATH']=str(lib)+':'+env.get('LD_LIBRARY_PATH','')
def check(cmd, expected):
    s=subprocess.run(cmd,capture_output=True,env=env)
    if s.returncode or s.stderr:
        raise SystemExit(s.stderr.decode())
    if s.stdout!=(case/expected).read_bytes():
        raise SystemExit("receipt mismatch in "+expected)
    print("verified",expected)
std=[str(gp),'-q','-s','600M',str(case/'parameters.gp')]
check(std+[str(shared/'trace.gp')],'trace.txt')
even=shared.parent/'ratio2/twist4-certificate/even.gp'
for test,f in [('samples','dup_samples'),('pole','pole'),('controls','height_bits')]:
    check(std+list(map(str,[even,shared/'kummer.gp',shared/(test+'.gp')])),f+'.txt')
with tempfile.TemporaryDirectory() as tmp:
    tmp=Path(tmp)
    shutil.copy(shared.parent/'ratio32-arch/duplication.py',tmp/'duplication.py')
    shutil.copy(case/'dup_samples.txt',tmp/'dup_samples.txt')
    check([sys.executable,str(tmp/'duplication.py')],'duplication.json')
check([sys.executable,str(shared/'height_verify.py'),str(arg.coefficient)],'heights.json')
