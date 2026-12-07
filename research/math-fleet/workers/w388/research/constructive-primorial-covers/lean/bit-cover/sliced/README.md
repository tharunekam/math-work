# A checked interval of 760,695 integers

Lean 4.33.1 verified that every integer `anchor + n`, for (1 ≤ n ≤ 760695), has a divisor (d) with (2 ≤ d ≤ 105533). The 151,774-bit explicit anchor uses the residue assignment for the first 10,070 primes. The assignment is preserved at `../../../protected-menu/gap-760696.json`.

The `Rows.covers` theorem proves the meaning of a bounded bitmap. The generator constructs an exact bitmap for each of 186 contiguous windows, using rows whose residues were checked against the same anchor. Fixed closed arithmetic in each window reduces in Lean's kernel. The 62 slice modules each combine three windows. `BitNumerical10070.small_divisors` joins the slice endpoints and proves the statement for the entire interval.

## Verification

The complete native record includes 66 compiler calls, the two soundness modules, all 64 generated modules, 69 axiom audits, the exact commands, full stdout, exit codes, and source and output digests. Every call exited zero with warnings treated as errors. Every printed declaration uses a subset of `propext`, `Classical.choice`, and `Quot.sound`. The complete record has SHA-256 `49e5893441c53fbd11bf132804f319d06a0884291a057b7625712b88c9cb8980`. The final source has SHA-256 `16e51c4facd8622403283c29d00ebf25c8532d53642a3629f8dab3046f4c2be9`.

Run the following command in this directory with Node, Python 3 and the stock Lean 4.33.1 executable. It reconstructs the anchor and all source files from the residue assignment, compares the source digests and freshly compiles the entire dependency chain. The temporary output directory is printed at startup.

```sh
python3 replay-source.py /path/to/lean-4.33.1-linux/bin/lean
```

The independent residue check also established that both endpoints remain uncovered by the selected residues. That computational check is archived separately from the formal small-divisor statement. The companion fourteen-distance certificate in `../../../protected-menu/all-even/` completes finite witnesses for all 380,348 positive even distances through 760,696 at the same cutoff.

The corresponding canonical lower bound uses `W388CoverCertificate.canonical_of_small_divisors` against the pinned FormalConjectures definition of `Erdos687.Y`. Its independent full-import gate was pending when the numerical kernel receipt was saved. The exact asymptotic order requested by Erdős 687(i) remains open.
