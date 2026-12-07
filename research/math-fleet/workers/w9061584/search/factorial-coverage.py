#!/usr/bin/env python3
"""Apply the factorial-coverage backend to a fresh copy prepared with quick-table.py."""
from pathlib import Path
import sys

module_dir = Path(sys.argv[1])
def replace_between(name, begin, end, replacement):
    path = module_dir / (name + ".lean")
    data = path.read_text()
    i, j = data.index(begin), data.index(end)
    assert i < j
    path.write_text(data[:i] + replacement + data[j:])

replace_between("PrimeTableData", "/-- Each 11-bit certificate", "def smallPrimorial", "/-- Recover a table index from the existence proved by the factorial certificate. -/\ndef seek (q : ℕ) : ℕ → ℕ → ℕ\n  | 0, i => i\n  | f+1, i => if primeAt i = q then i else seek q f (i+1)\n\ndef locate (q : ℕ) : ℕ := seek q 901 0\n\ntheorem seek_hit {q j : ℕ} (h : primeAt j = q) (fuel i : ℕ) (hl : i ≤ j)\n    (hu : j < i + fuel) : seek q fuel i < i+fuel ∧ primeAt (seek q fuel i) = q := by\n  induction fuel generalizing i with\n  | zero => omega\n  | succ f ih =>\n    by_cases he : primeAt i = q\n    · rw [seek, if_pos he]\n      exact ⟨by omega,he⟩\n    · have ne : i ≠ j := by\n        intro hij\n        subst i\n        exact he h\n      have ht := ih (i+1) (by omega) (by omega)\n      rw [seek, if_neg he]\n      exact ⟨by omega,ht.2⟩\n\n")
replace_between("PrimeTableBlocks", "private theorem cover0 :", "end W9061584.Search", "")
replace_between("PrimeTable", "  have h := cover_valid hcap", "/-- If p has not previously", "  obtain ⟨j,hj,he⟩ := factorial_contains hq hcap\n    (fun k hk => primeAt_prime (i := k) (by rw [table_size]; exact hk))\n  have hit := seek_hit he 901 0 (Nat.zero_le _) (by simpa using hj)\n  simpa only [locate,table_size,Nat.zero_add] using hit\n\n")
path = module_dir / "PrimeTable.lean"
path.write_text(path.read_text().replace("import W9061584.PrimeTableBlocks\n", "import W9061584.PrimeTableBlocks\nimport W9061584.FactorialTable\n", 1))
