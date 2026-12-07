# Erdős 711(i) research checkpoint

The claim is IN_PROGRESS. The target is a uniform n^(1+o(1)) upper bound for all starting positions in the open-interval predicate Erdos711.HasDivisibleDistinctTuple. No root proof or root submission is recorded here.

## Mathematical checkpoints

- The unrestricted finite computations are in ../exact-results.json and ../hall_search.cpp. To reproduce an exact value F(n)=L, check that W=L−1 admits a matching in every translate and W=L−2 has an explicit deficient family. W is the number of integer slots.
- kernel/ and the dated receipts distinguish formal lower certificates from the exhaustive C++ upper results. The base twenty-row construction forces length at least 1489 already at order 398. Dilated398.lean restricts a candidate tuple to multiples of k and scales back to order 398, giving a uniform explicit lower bound at a specified bad translate for all n≥398.
- period-mean.md proves a shift-average estimate and a necessary lower bound on the lcm of every exceptional family. PeriodTail.lean proves the finite double-counting implication used by that argument. The moment-bound encoding and its asymptotic optimization have written proofs.
- separated-rows/ contains a positive uniform matching theorem for an infinite family. Its sharp width is attained in every family member. short-obstructions/ contains the exact extremum for six rows, an independent finite search, and restrictions on the size of an obstruction in consecutive blocks.
- The twenty-row affine lifting is in ../affine-three-level.md. The stronger bound F(n)≥4n−1827 for every positive n is proved in short-obstructions/uniform-four.md using 24 translated families and two independent exhaustive replays of the full residue period. The two explicit seven-row families at orders divisible by three are in seven-consecutive.md.

## Remaining uniform upper-bound question

For each fixed ε>0 and every large n, one must exclude a deficient family D for every residue m modulo lcm(1,…,n), with n·ceil(n^ε) slots (constant slack can be absorbed into ε). The period argument bounds the density of exceptional translates. A single exceptional congruence class still matters for the target. A productive next step is to combine the lower bound on lcm(D) from the moment argument with constraints among row differences or the separated-rows construction. The bound in separated-rows/packed-cycles.md forces linearly many row-disjoint short CRT-compatible relations in a deficient family. Existing upstream reductions also isolate a hard large-prime regime.

The historical W116 Erdős 107 packet was blocked for the earlier exact-parent upstream PR 206831. See ../w116/PR-206831-DISPOSITION.json and central registry commit ecf048554f8e44e1424d43b730910cddf0481578. A completed internal recheck would not displace that priority decision.

## Prime matching and the proposed integer-power reduction

The matching widths for primes and for all divisors satisfy the written transfer inequality in kakeya/PrimeTransfer.md. The conjectural subpower excess over linear growth is equivalent in these two formulations and in the mild growing-length arithmetic Kakeya conjecture. The notes kakeya/ArithmeticKakeya.md and kakeya/GrowingLengthIncidence.md give the finite modular formulation and a proved range of progression lengths. The five finite Lean components and precise dependency order are listed in kakeya/finite-transfer-manifest.json. The local moment identity is kernel-checked; local-moments/local-density.md uses it to bound the exceptional fraction in every sufficiently long slab of starting values.

The proposed reduction for Erdos711.erdos_711.parts.i.R3.H2 and the proof of its finite Hall child are undergoing separate stock checks on the research branch. STATE.json links both runs and pins both source files. Publish the reduction after verifying its accepted stock receipt and current catalog priority. Submit the Hall child after the new parent is canonical and the separate proof receipt is accepted. The modular expansion child for arbitrarily small power budgets is open.

## Structured starts, certificates and later prime cutoffs

Local residues in a fixed finite set S give a near-linear worst width. A singleton has width N+O(1). With any two fixed distinct labels the normalized worst width diverges, including when the labels agree modulo some prime powers. See local-moments/FixedLocalResidues.md for the quantitative all-N bounds, the exact finite embedding of arbitrary row families and the extension to fixed polynomial roots. For the idempotent class, the first table contains 2N−2 at every tested cutoff through 36 and at 42 and 48. An explicit starting class at N=252 needs exactly 525 slots. The 19 deficient rows at 524 and the 252 matching offsets at 525 are archived in local-moments/idempotent-252-replay.json. Separate Lean receipts cover the divisor-of-a-slot lemma and the affine scaling of rows.

For prime rows, the least universal widths at cutoffs 59, 61, 67, 71, 73, 79 are 111, 118, 123, 134, 142, 177 integer slots respectively. Two complete algorithms and direct lower witnesses certify these finite values. See prime-widths/extension/README.md for the equal-gap six-prime obstruction and replay instructions. The direct six-row failure for 110 slots at 59 is separately kernel checked. STATE.json records the status of the universal finite Lean upper proof and the stock catalog workflows.

The repaired parent source and the unchanged H1 source are pinned in STATE.json. The current research verification runs are [canonical reduction](https://github.com/tharunekam/math-work/actions/runs/47730461658), [conditional Hall child](https://github.com/tharunekam/math-work/actions/runs/47730461659), and [finite order 59](https://github.com/tharunekam/math-work/actions/runs/47730535614). The previous parent had three unresolved interval inequalities. The repaired version was queued for both stock checks. The generic Hall-certificate theorem, finite interval semantics, and the width-110 obstruction were separately checked with pinned Lean. The 18 concrete width-111 cases and their combined Lean proof await a positive receipt.

Pinned Lean 4.33.1 accepted the corrected reduction body, the literal H1 proof and four auxiliary declarations in the local projection. Each axiom report contains only propext, Classical.choice and Quot.sound. The source and complete command/output are in kakeya/verified/. The official checker against the canonical import chain remains pending.
