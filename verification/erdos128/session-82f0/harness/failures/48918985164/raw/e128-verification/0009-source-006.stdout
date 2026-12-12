"""Emit only a literal arithmetic workload from the authenticated oracle.

Session sess-20261211-2255-82f0. The separate literal guard must be prepared
independently. Generated theorem success is not a real-weight conclusion.
"""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
raw = (HERE / 'bareiss-probe-leaf-28.json').read_bytes()
assert hashlib.sha256(raw).hexdigest() == '859fcc4e63fdacc18baf43fe4718ce042868482b1a00feba14ddbfa22a6d39f1'
oracle = json.loads(raw)


def number(n):
    return f'({n})' if n < 0 else str(n)


matrix = '[' + ',\n  '.join('[' + ','.join(map(number, row)) + ']'
                            for row in oracle['matrix']) + ']'
nums = '[' + ','.join(oracle['numerators']) + ']'
source = f'''import E128Session82f0.Compact.ReconstructPackedArithmetic

/- Session sess-20261211-2255-82f0. Distinct arithmetic probe only.
The literal matrix and expected weights equal the authenticated original
leaf28 oracle. This is not a real-weight or full-domain theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace E128Session82f0.Compact.PackedArithmeticProbe

def probeMatrix : List (List ℤ) := {matrix}

def probeDen : ℕ := {oracle['denominator']}

def probeNums : List ℕ := {nums}

theorem original_leaf_28_weights :
    PackedArithmetic.solve 91 probeMatrix = some (probeDen, probeNums) := by
  decide +kernel

end E128Session82f0.Compact.PackedArithmeticProbe
'''
output = ROOT / 'lemmas/E128Session82f0/Compact/ReconstructPackedProbe.lean'
output.write_text(source)
print(json.dumps({'path': str(output), 'bytes': len(output.read_bytes()),
                  'sha256': hashlib.sha256(output.read_bytes()).hexdigest()}))
