"""Construct modular-inverse certificates that both endpoints avoid every small divisor."""
from pathlib import Path
import hashlib
import json
import math
import re
import sys

anchor_path, output = Path(sys.argv[1]), Path(sys.argv[2])
output.mkdir(parents=True, exist_ok=True)
anchor = int(re.search(r"0x([0-9a-f]+)", anchor_path.read_text()).group(1), 16)
cutoff = 105533
width = 760696
factorial = math.factorial(cutoff)
for suffix, shift in [('Left', 0), ('Right', width)]:
    endpoint = anchor + shift
    inverse = pow(factorial, -1, endpoint)
    assert factorial * inverse % endpoint == 1
    actual = 'anchor' if shift == 0 else 'anchor + 760696'
    text = f"""import Bit10070Anchor
import EndpointUnits

namespace W388BitNumerical10070
open W388EndpointUnits

set_option maxRecDepth 500000
set_option maxHeartbeats 20000000

private def inverse{suffix} : Nat := {hex(inverse)}

private theorem checked{suffix} : (box 105533 1 17 * inverse{suffix}) % ({actual}) = 1 := by
  decide +kernel

theorem endpoint{suffix} : ∀ d : Nat, 2 ≤ d → d ≤ 105533 → ¬ d ∣ ({actual}) := by
  intro d lo hi
  exact no_small_divisor checked{suffix} lo hi (by omega) (by omega)

#print axioms endpoint{suffix}

end W388BitNumerical10070
"""
    dest = output / ('Endpoint'+suffix+'.lean')
    dest.write_bytes(text.encode())
    print(json.dumps(dict(module=dest.name, sha256=hashlib.sha256(text.encode()).hexdigest(), bytes=len(text.encode()), factorial_bits=factorial.bit_length(), inverse_bits=inverse.bit_length())))
