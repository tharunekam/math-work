"""Verify the eight global point squareclasses and the entire joint linear algebra."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
GENERAL = HERE.parents[1]/'general'
parser = argparse.ArgumentParser()
parser.add_argument('--gp',required=True)
args = parser.parse_args()
setup = ['ratio2/classes.gp','ratio2/pair.gp','ratio2/shared45.gp','ratio2/outer_fields.gp',
         'ratio2/matching-descent/global.gp','../c/ratio2-controls/known_controls.gp',
         '../c/ratio2-controls/elliptic_controls.gp','ratio2/field36-work/halves.gp']
p=subprocess.run([args.gp,'-fq','-s','510M',*setup,str(HERE/'squares.gp')],
                 cwd=GENERAL,text=True,capture_output=True,check=True)
if p.stderr:
    raise RuntimeError(p.stderr)
lines=[s for s in p.stdout.splitlines(keepends=True) if s.startswith('JOINT CONTROL EXACT ')]
assert len(lines)==8 and ''.join(lines)==(HERE/'squares.txt').read_text()
p=subprocess.run([sys.executable,str(HERE/'joint.py')],capture_output=True,check=True)
assert not p.stderr and p.stdout==(HERE/'joint.json').read_bytes()
print('OK eight global square identities, local sums and norm obstruction')
