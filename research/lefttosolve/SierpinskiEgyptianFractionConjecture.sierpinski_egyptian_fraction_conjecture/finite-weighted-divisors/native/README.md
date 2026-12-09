# Native finite-window and width results

These modules develop the Type I divisor method used for the registered Sierpiński finite problem. The upstream problem, original accepted proof, independent numeric replay, and sharp-width certificate are linked from the neighboring research directories.

The width of a triple `(a,d,f)` is `5ad`. A valid triple satisfies `f | 5a²d+1` and fits `p` when `5ad | p+f`.

| Module group | Declarations under verification | Native run |
| --- | --- | --- |
| Family obstruction and complementary remainders | Unit obstruction, arbitrarily large escaping primes, exhaustive two-residue test, sharp two-family extension | [48220732174](https://github.com/tharunekam/math-work/actions/runs/48220732174) |
| Explicit prime | 419-digit Lucas primality, all 859 original bank misses, four excluded tail conditions and ordered Egyptian decomposition | [48220019063](https://github.com/tharunekam/math-work/actions/runs/48220019063) |
| Adjoining window | Exact four and seven misses for the three fixed banks, plus all three extended covers | [48221474738](https://github.com/tharunekam/math-work/actions/runs/48221474738) |
| Individual minima | Exact necessary and sufficient widths 10,005 and 16,855 | [48224643546](https://github.com/tharunekam/math-work/actions/runs/48224643546) |
| Constructed width escape | Cyclotomic prime-size bound, quantitative Chebyshev estimate, Dirichlet primes with actual ordered solutions, and the explicit integer construction | [48222930428](https://github.com/tharunekam/math-work/actions/runs/48222930428) |
| Uniform optimal width | 494-family upper construction, matching prime lower bound and sharp uniform width for any eligible interval containing the extremizer | [48224643555](https://github.com/tharunekam/math-work/actions/runs/48224643555) |

The current generic two-remainder run is [48224643780](https://github.com/tharunekam/math-work/actions/runs/48224643780). It and the individual and uniform optimum reruns use whitespace around comparisons to avoid the Matroid notation token introduced by the pinned Mathlib.

The checker uses the original Lean 4.33.1 release and the canonical pinned Mathlib from formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Each job archives original native stdout, stderr, exit status, source hashes and declaration-level axiom output. The ten source modules share a flat Lean import directory in this review branch.

The explicit integer in the quantitative replay uses M = lcm(1,…,278460). Its 241,866-digit value and three denominators are reconstructed by the included Node program, which checks the exact integer identities and all 55,692 possible widths of the form 5ad below the threshold. It prints the decimal digit counts and SHA-256 hashes held in the receipt.

```sh
node verify-large-solved-example.mjs > large-solved-example.replay.json
cmp large-solved-example.replay.json large-solved-example.json
```
