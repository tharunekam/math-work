"""Replay finite nonperiodicity and geometric-simplicity witnesses in a clean directory."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

lane = Path(__file__).resolve().parents[2]
general = lane/'general'
args = ArgumentParser()
args.add_argument('--gp',default='gp')
gp = args.parse_args().gp
reports = []


def run(command, cwd, input_bytes=None):
    proc = subprocess.run(command,cwd=cwd,input=input_bytes,stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE,env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'),
                          check=True)
    assert not proc.stderr,proc.stderr
    return proc.stdout


def verify(label, out, path):
    assert out==path.read_bytes(),label
    reports.append(dict(witness=label, expected_sha256=sha256(out).hexdigest()))


with TemporaryDirectory() as tempdir:
    temp=Path(tempdir)
    for label, directory in (('five:2','ratio2/nonmatching/gaudron-review'),
                              ('five:3/2','ratio32-arch'),('five:4','ratio4-arch'),
                              ('five:6','ratio6-arch'),('five:12','ratio12-arch')):
        p=general/directory
        inputs=[p/'trace.gp'] if (p/'trace.gp').is_file() else [p/'parameters.gp',general/'ratio6_12-arch-shared/trace.gp']
        out=run([gp,'-q','-f'],temp,b'\n'.join(f.read_bytes() for f in inputs))
        verify(label,out,p/'trace.txt')
    p=general/'length6-arch'
    verify('six:all four signed traces',run([sys.executable,p/'trace_check.py'],temp),p/'trace.json')
    for name in ['endomorphism_check.py','jacobian_rank_lower.py','verify_jacobian_rank_lower.py']:
        shutil.copyfile(general/name,temp/name)
    run([sys.executable,temp/'endomorphism_check.py'],temp)
    verify('geometric endomorphism certificates',(temp/'endomorphism_check.json').read_bytes(),general/'endomorphism_check.json')

print(json.dumps(reports,indent=2))
