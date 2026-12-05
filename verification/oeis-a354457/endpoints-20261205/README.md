# OEIS A354457 at zero and one

The registered natural-valued definitions give the following endpoints.

| n | a(n) | b(n) |
| --- | --- | --- |
| 0 | 1 | 1 |
| 1 | 0 | 2 |

At zero the empty products give the only candidate, 1. At one, two disjoint singleton sets cannot have the same product, so the set defining a(1) is empty and its natural infimum is zero. A positive two-element set with product one would have both elements equal to one. The previously checked upper bound gives b(1) ≤ 2, hence b(1) = 2. Together with the accepted result for n ≥ 2 this yields a(n) = b(n) exactly when n ≠ 1.

The original sequence starts at n = 2. The endpoint results describe its registered Lean definitions on their full natural-number domain. The proof imports the attained-minima package previously merged in math-work #267 and the original upstream statement and proof. [OEIS A354457](https://oeis.org/A354457) · [Prior verification](https://github.com/tharunekam/math-work/pull/267)

The original run compiled Endpoints.lean and the independent declaration check on Lean 4.33.1. Both exit codes are zero and both modules compiled with warnings treated as errors. The checker reported only propext, Classical.choice and Quot.sound for all five declarations. The upstream root retained its accepted official verdict.

| Verification input | Immutable identifier |
| --- | --- |
| Upstream main | c1440a4e5b08a375d595e89f5d9a70391b4fb175 |
| Formal Conjectures | 9097e2f90e66d2f6244209cb1c07f7120d17ec53 |
| Mathlib | 0df444a360eaa60ab8c11dca51a86af692955474 |
| Lean commit | 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 |
| Verification commit | 174561dd2e2281deda9e69ea5f480b1e967ab17b |
| Original artifact | 15929970074 |
| ZIP SHA-256 | 4a8f459d20e36536e05d50f95600d9277ceaa3c3200c2ef48c893064dbcf7c22 |
| Validated receipt SHA-256 | 8cd8cc7a37c5b37ef505998b05ad69dc230b12578e1947361bdb474d5535ead2 |

The ZIP preserves all 27 original files. The validated receipt includes the digest and byte count of every member, the full command arguments, working directories, standard streams and numeric exits for the original root check, prior minima, and endpoint declarations. The checker and workflow files reproduce the run. [Original verification job](https://github.com/tharunekam/math-work/actions/runs/47507120541/job/145633843760)
