"""Verify a marked-matching conic point and produce its normalized binary quartic."""
import argparse
import ast
import json
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument('--gp', required=True)
parser.add_argument('--mask', type=int, default=10649644)
args = parser.parse_args()
here = Path(__file__).resolve().parent
base = here.parent.parent
inputs = [
    base / 'classes.gp', base / 'pair.gp', base / 'shared45.gp',
    base / 'outer_fields.gp', base / 'matching-descent' / 'global.gp',
    here / 'setup.gp', here / f'point{args.mask}.gp', here / 'verify.gp',
]
result = subprocess.run(
    [args.gp, '-q', '-s', '750M', *inputs], capture_output=True, text=True, check=True
)
if result.stderr:
    raise RuntimeError(result.stderr)
line, = [s for s in result.stdout.splitlines() if s.startswith('COVER ')]
mask, degree, coeffs, inv_i, inv_j = ast.literal_eval(line.removeprefix('COVER '))
assert mask == args.mask and degree == 4 and len(coeffs) == 5
print(json.dumps(dict(mask=mask, degree=degree, coefficients=coeffs,
    invariant_I=inv_i, invariant_J=inv_j), indent=2))
