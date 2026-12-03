# Independent review: aligned-window helper

**Pass for mathematics, static Lean source and the corrected named guards. Actual pinned compilation and axiom validation remain pending.**

Reviewed source `AlignedWindowObstruction.lean`, SHA256 `52d9322ad77c05e0b6b43d6ceeea776155b04585a6765d34aa51cf5e149f496e` (5186 bytes), and guard **`AlignedWindowObstruction.guard.v2.lean`**, SHA256 `8b73b58e47bb934b16a13ed0ade40959d7b0b5dbfebad0d4423624f7d9179d1c` (1022 bytes). The original guard is preserved and must not be submitted: it used anonymous examples and forbidden axiom-print commands. The corrected guard has two named declarations with exact full types and explicit `_root_` references.

The source proves two substantive generic consequences of alignment. Given `N+1=c(r_c+1)` and `pc | N+1` for every `1≤c≤L` and prime `p≤L`, with `L≥3`, it establishes roughness of each `r_c`, its residue 2 modulo 3, coprimality with c, nonsquareness of every window term, and pairwise coprimality of the normalized factors. It then excludes every endpoint `N=4x⁴+j` with `j<L` and natural x.

The cancellation uses positivity of c and does not assume that c is a unit modulo p. Square exclusion transfers even prime exponents from the coprime product `c*r_c` to `r_c`, then uses the three possible residues modulo 3. Pairwise coprimality follows because a common prime greater than L would force both c and d to be the same residue of `N+1`. All natural subtraction and boundary-index cases are justified. Only Mathlib is imported; no conjecture theorem, reduction theorem, new axiom, unsafe evaluator or copied proof prefix is used.

The exact deployed adapter at `07f9d72997d451b8e1d0f7c9b3d721968a642eca` accepts the source policy and corrected guard policy in an offline invocation of its pure checking functions. Its assembly selects two source declarations and two guard declarations for actual axiom reporting. This policy check does not establish kernel acceptance, and publication identities remain the parent's separate step.

The ordinary note proves that the deep Mersenne R4 modulus supplies these generic hypotheses. The present Lean source assumes those hypotheses; it does not formalize that bridge or the stronger `2L` distinct-large-prime bound. The latter remains a separately reviewed ordinary theorem. No catalog closure or existence result is claimed here.

No blocking findings remain for the source and **v2** guard bytes.
