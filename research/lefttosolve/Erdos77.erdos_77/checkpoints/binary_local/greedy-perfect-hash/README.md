# A four-list code on the Paley-square rows

For every length (s), `Erdos77PaleyMaskPhysical.actual_all_lengths_greedy` constructs an injective code on the twelve outsider symbols. For every product of the ten actual row neighborhoods, at most four codewords can belong to that product. Its size (M) satisfies `4241^s ≤ 5*M*1000^s`. Every ordinary code of size (n) on those same rows satisfies `n*4241000^s ≤ 5*M*4236068^s`. At every length from 1384 onward the constructed code is strictly larger.

The construction chooses a five-symbol hash column by conditional expectation. On any family of five-tuples with distinct entries, the uncovered count after one column is at most 601/625 of its original size. Iteration gives a separating family when `m^5 * 601^n < 625^n`. The physical packing then combines the independently checked row enumeration, message injectivity, four-list bound and ordinary-code bound.

The packet contains original stock Lean 4.33.1 logs for all 26 modules and 66 named axiom audits. Ten dependencies already present on main are referenced by path and digest. Run `python verify.py` from this directory with the signed release on PATH. Its source manifest records the exact module order. The registered Erdős 77 limit and its value remain open.
