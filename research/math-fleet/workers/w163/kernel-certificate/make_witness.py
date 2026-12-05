"""Expand the published JSON orbit signs into the rows defining the Lean template."""
import hashlib
import json
import sys
from itertools import combinations
from pathlib import Path

def render(source):
    raw = source.read_bytes()
    record = json.loads(raw)
    n = record["n"]
    reps = record["one_representative_per_negative_triple_orbit"]
    signed = {tuple(sorted((v + shift) % n for v in triple))
              for triple in reps for shift in range(n)}
    rows = [sum(1 << j for j in range(i + 1, n) if (0, i, j) in signed)
            for i in range(n)]
    for a, b, c in combinations(range(n), 3):
        assert bool(rows[b-a] >> (c-a) & 1) == ((a, b, c) in signed)
    return f"""prelude
import FiniteSix

namespace W163.FiniteSix.N{n}

-- Input {source.name}, SHA-256 {hashlib.sha256(raw).hexdigest()}.
def rows : Array Nat := #[{", ".join(str(x) for x in rows)}]

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem checked : above {n} 0 (checkAt {n} (oddFace rows 0)) = true := by
  decide +kernel

/-- The ten tetrahedra through the smallest vertex of every six-set contain an odd one. -/
theorem six (v a b c d e : Nat) (hva : v < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e) (hen : e < {n}) :
    hit (oddFace rows v) a b c d e = true :=
  ordered_of_anchored {n} rows checked v a b c d e hva hab hbc hcd hde hen

end W163.FiniteSix.N{n}

#print axioms W163.FiniteSix.N{n}.six
"""

if __name__ == "__main__":
    source = Path(sys.argv[1])
    print(render(source), end="")
