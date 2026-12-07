"""Reconstruct all twelve exact rows and independently check every guarded arithmetic implication."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
prev=here.parent/'per-exponent'
positive=here.parents[2]
def only_source(d):
    out=list((d/'proofs').glob('*.lean'))
    if len(out)!=1:raise ValueError(f'Expected one proof in {d}')
    return out[0]
with tempfile.TemporaryDirectory() as temp:
    root=Path(temp)
    plans=[
        (only_source(prev),'Sliced103.lean'),(prev/'slices.json','slices.json'),
        (prev/'replay.py','replay.py'),(prev/'ProperFactors.lean','ProperFactors.lean'),
        (prev/'divisor_slices.py','divisor_slices.py'),
        (positive/'fallback/separate-rows/doubling/PricePilotStructural.lean','RegisteredProjection.lean'),
        (here/'decide_family.py','decide_family.py'),
        (here/'verify_divisor_rows.py','verify_divisor_rows.py')]
    for original,name in plans:shutil.copyfile(original,root/name)
    for script in ['divisor_slices.py','decide_family.py','verify_divisor_rows.py']:
        subprocess.run([sys.executable,str(root/script)],check=True)
    if (root/'Decidable103.lean').read_bytes()!=only_source(here).read_bytes():
        raise ValueError('Reconstructed file differs from the exact registered candidate')
    print('Reproduced the direct 12-state witness and every Mersenne, residue, price and edge decision.')

