# Exact projection for the 1,870 square-anchor survivors

All 1,870 curves with a second mark in the `8 ≤ r < s < t ≤ 768`, `x ≤ 32768` census have precisely their original two marks in the larger interval `1 ≤ x ≤ 10^40`. Each curve passed the generalized Pell projection and an exact recheck of its ordinates. The initial work limit of 5,000 streams handled 1,864 curves. Increasing the limit to 1,500,000 completed the remaining six.

The calculation uses W10's `search` in `signature/prerequisites/follow.py` and `records` in the earlier `mixed-pell-quartic/pell_fibers.py`, both retrieved from immutable research commit `3e74c3dc6c37e3f680c6f6a6e55a0a80f7c34128`. The archived copies are `w10_follow.py` and `pell_fibers.py`. `project_anchor.py` calls the solver and independently checks every returned square root and every input in the original census. The complete compressed JSONL ledger contains the chosen projection, number of norm records, bound, inputs and exact ordinates for every curve.

For reproduction, install SymPy and place `../square-anchor/anchor-768.txt` next to the three Python files here. Run `python project_anchor.py anchor-768.txt projection.jsonl 40 1500000 1870`.
