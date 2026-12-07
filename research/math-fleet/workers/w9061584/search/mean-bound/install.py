#!/usr/bin/env python3
"""Enable the independently verified AM–GM rejection after cheap ordered-tail bounds."""
from pathlib import Path
import sys

root = Path(sys.argv[1])
proof = Path(__file__).with_name("MeanBound.lean")
dst = root/"MeanBound.lean"
if dst.exists() and dst.read_bytes() != proof.read_bytes():
    raise SystemExit("MeanBound.lean exists with different content")
dst.write_bytes(proof.read_bytes())

def replace_once(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise ValueError(f"expected one matching edit in {path.name}: {old[:90]}")
    path.write_text(text.replace(old,new,1))

ev = root/"Evaluator.lean"
# m is the predecessor of the number of remaining prime powers in this clause.
replace_once(ev,
    "    else if m=1 && squarefreePairPossible r z lo then false else",
    "    else if (z-r)^(m+1) < (m+1)^(m+1)*r^m then true\n"
    "    else if m=1 && squarefreePairPossible r z lo then false else")
ms = root/"MultiSound.lean"
replace_once(ms, "import W9061584.SmallSound",
    "import W9061584.SmallSound\nimport W9061584.MeanBound")
replace_once(ms,
    "      else if (m+1=1 && squarefreePairPossible r z lo) then false else",
    "      else if (z-r)^(m+2) < (m+2)^(m+2)*r^(m+1) then true\n"
    "      else if (m+1=1 && squarefreePairPossible r z lo) then false else")
replace_once(ms,
    "      rw [multi_formula,if_neg houter]",
    """      have hmean : ¬ (geomSum p e*z-p^e*r)^(m+2) <
          (m+2)^(m+2)*(p^e*r)^(m+1) := by
        have bound := full.mean_bound (by omega)
        simpa only [show m+2-1 = m+1 by omega] using (not_lt_of_ge bound)
      rw [multi_formula,if_neg houter,if_neg hmean]""")
