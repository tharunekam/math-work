# Independent review: A154258 prime-square reduction

Session: `sess-20261210-010820-87e9`
Reviewed: 2026-12-10T01:16:40Z
Reviewer: independent `audit_prs` agent; integrated by session owner.

## Exact source

The 4,966-byte original source at [fork commit 45922754](https://github.com/tharunekam/open-math-agents/blob/459227542fcd2cd9451f40746641c289a05c4417/reductions/oeis-a154258.R1.H2.R1.H2.R1.lean) independently hashes to Git blob `477cf6600da046c1543d55c1a7f18badc7afef40` and SHA-256 `985262b36e28fca4247196a9ef1f365f2840ceaff3a9e23557f34eef190c6884`. It contains no proof placeholders, custom axioms, native decision procedure, unsafe or executable metaprogramming constructs.

The exact canonical prerequisites independently authenticate as:

| Source | Git blob | Bytes |
| --- | --- | ---: |
| statements/oeis-a154258.lean | 33fca29d443114e8d288877b7fe346463c0fdd16 | 1,003 |
| reductions/oeis-a154258.R1.lean | c6ed467828846eb4c11b545727d906cee9c581f5 | 947 |
| reductions/oeis-a154258.R1.H2.R1.lean | 58daf040185775983d8819a83e361e19bf17a72e | 48,833 |

The catalog statement has its intentional statement placeholder. Both reduction ancestors have none. The final transitive axiom audit must confirm the submission does not depend on the statement placeholder.

## What the file proves

The source proves `H1 → H2 → OMA.R_oeis_a154258_R1_H2_R1.H2` and the converse equivalence between the registered tail and the two conditions. It does not prove either new unbounded hypothesis.

H1 finds an eligible odd residual r in a Fibonacci representation of n > 450, with no proper divisor below m, where m² ≤ n < (m+1)². H2 supplies a different eligible sifted residual when the first residual is the exceptional prime square m².

If a sifted odd r ≥ 3 is composite, its least prime factor q satisfies m ≤ q and q² ≤ r < (m+1)². Thus q=m and m is prime. Writing r=mb gives b≥m. The Fibonacci terms supply r+2≤n. If b≥m+2 then r≥m(m+2)=(m+1)²−1, contradicting r+2≤n<(m+1)². Hence b≤m+1. Oddness rules out b=m+1, leaving r=m². Applying this classifier again to H2's different residual proves that residual prime.

Conversely, the registered target supplies a prime residual for H1 using m=Nat.sqrt n. A prime residual has no nontrivial proper divisor, and cannot equal the square of a prime m>1, so it also supplies H2.

The parent namespace is named explicitly and is distinct from the child namespace. The current trusted statement guard still must verify the exact target mechanically.

## Authentic prebuild and unchanged gate

The inspected stock checker blob is `84414348e06261a37e47ac0973cc387e8e8ec182`; its staging helper is `e0e6064c6c70e6e184a9186571a4a4131bfc128b`. The helper uses Lean's import parser, recursively copies exact prerequisite bytes, and does not rewrite identical staged files.

Reproduce only the stock historical-library options (`autoImplicit=true`, `relaxedAutoImplicit=true`), run the unchanged staging helper, and genuinely build `OMAReductions.R_oeis_a154258_R1_H2_R1` before invoking untouched `tools/check.sh`. The stock checker retains its own 1,200-second prerequisite gate and compiles the new reduction strictly with both implicit options false. No proof, checker timeout or trace is altered.

## Scope and attribution

This is source review, not a fresh kernel acceptance. Both sieve children and the original infinite conjecture remain open. Preserve any warnings from the final run.

PR [#220573](https://github.com/lefttosolve2/open-math-agents/pull/220573) also contains a different BSD proof. The actual repaired fork retains fleet blob `986a25b34bac686eb721ba8d58cfa74c86b5d770`; canonical main retains PhantasticUniverse's blob `063e48924a3f241d5891c1a92fdded2b2efef077`. The replay isolates A154258 and makes no BSD rewrite or canonical credit claim.
