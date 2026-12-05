# Bounded resolution on the W140 fixed-sign case

This proof uses the same 5,438 authenticated input clauses and 8,339 learned clauses as the credited exact-parent certificate. Seventeen independently checked groups hold at most 512 consecutive learned rows. The groups share 2,227 explicit clauses. The previous group that derives an exported clause proves its validity. Each later group reads this certified value when a parent lies outside its local rows.

The two-level Huffman decoder selects the first eight bits and consults a second table for longer symbols. On the 131,357 encoded memberships the arithmetic requires 145,012 table reads per certificate group pass. The original binary tree used 766,533 node reads for the same symbols. The portable audit checks all 32,768 possible 15-bit prefixes, including the residual unconsumed bits, and recovers the identical actual LRAT.

Use Python 3 from this directory. First reproduce the credited exact-parent file following `../../pure-resolution/reproduce/README.md`. Set `PURE` to that generated file, `CERT` to the worker's `certificate` directory, `CNF` to the output of `python "$CERT/geometric_cnf.py"`, and `LRAT_CHECK` to the C verification binary. Set `POOL` to the absolute path of `../../rule-pool-8/reproduce` and `EXACT` to the absolute path of `../../pure-resolution/reproduce`.

```bash
export PYTHONPATH="$POOL:$EXACT"
export W140_REFERENCE_VALIDATOR="$EXACT/validate.py"
trace="$CERT/probing/seed18.lrat.gz"
python make_pure_blocks.py "$PURE" "$CNF" "$trace" Blocks.lean.in bounded.lean --group 512
python fast_prefix.py bounded.lean solution.lean
python -c 'from pathlib import Path; from validate import exhaustive; print(exhaustive(Path("solution.lean"),Path("bounded.lean")))'
python verify_pure_blocks.py solution.lean "$CNF" "$trace" "$LRAT_CHECK" validate.py
```

The final 520,102-byte source has SHA-256 `81660e666c42022745b3eb4104b012597a71c8ab1828657cfd101b5a4d765aef`. Local source replay validates 58,991 uses of exported parents and the C checker validates the reconstructed LRAT. The canonical proof checker verifies the exact Lean declaration separately.
