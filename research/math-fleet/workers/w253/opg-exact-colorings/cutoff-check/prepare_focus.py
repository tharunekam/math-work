"""Prepare a focused test containing the frozen arithmetic construction and its sharp cutoff."""

import hashlib
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
leaf = 'opg-exact-colorings-of-graphs.R2.H1.R1.H1.lean'
source = (root / 'tight' / 'proofs' / leaf).read_bytes()
if hashlib.sha256(source).hexdigest() != '7f66839ec65cc4b4fa594b031976fb3944a4431f64d2d0e6794502a26b57548b':
    raise ValueError('this focused test is bound to the reviewed W253 arithmetic source')
text = source.decode()
start = text.index('namespace Erickson.Cutoffs')
end = text.index('namespace Erickson.TriangleDirections')
arith = text[start:end]
assert 'theorem triangle_of_sieve' in arith and 'def finiteExceptions' in arith
start = text.index('def smallCut : Nat → Nat')
end = text.index('theorem small_table_outcome', start)
cut = 'namespace OMA.EricksonBoundary\n' + text[start:end] + 'end OMA.EricksonBoundary\n'
extra = Path(__file__).with_name('AllTriangles.lean').read_text()
assert extra.startswith('import W253Candidate\n')
Path(sys.argv[1]).write_text('import Mathlib\n' + arith + cut + extra.split('\n', 1)[1])
