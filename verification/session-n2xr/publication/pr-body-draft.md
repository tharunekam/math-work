DO NOT POST: the exact full-parent stock verdict is still pending. Fill the verification section only from the authenticated accepted artifact, then replay the clean publication branch and refresh exact-path filing priority.

## Problem and result

Proves the exact registered step `Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1` in one self-contained Lean file:

`proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.lean`

For the registered nonempty finite cubic bipartite graph with no cycles of lengths 4, 6 or 8 and at most 70 vertices, the result supplies the prescribed embedding of the common 70-vertex cage pattern. This is the bounded common-pattern step in the Erdős 64 decomposition. The full conjecture has additional obligations.

## Proof

The proof composes the canonical incidence-numbering reduction, the existing exclusion of incidence orders 32–34, and the order-35 classification from PR #259847. The reduction establishes a balanced bipartition, rules out orders below 32 using the square-free point graph and the characteristic-five trace obstruction, and normalizes the initial incidence columns. The small-order certificates force order 35, and the three classified models each carry the explicitly checked required pattern.

All supporting Lean definitions and proofs are included. To meet the unchanged 524,288-byte source cap, identical incidence helpers are shared, private names are shortened, and large numeric certificates use a pure recursive arithmetic decoder. Each of the 113 represented integers was separately proved equal to its original numeral with pinned Lean 4.33.1 `decide +kernel`; the candidate uses the 99 encodings that reduce its size. No theorem hypothesis, registered target, search certificate, checker, allowed-axiom policy, or checker timeout is changed.

## Verification — pending

- Exact theorem: `OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2.H1`.
- Candidate SHA-256: `8cc124a28e2ef4de67c9d5429cc495a1ce8103540b3d7a077b4e908a02580241`.
- Candidate size: 524,106 bytes.
- Required canonical import blob: `f718ee013540f81edbcdcfc0f0967711bcc8c1ac`.
- Lean: 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Full stock run: PENDING. Record the accepted raw verdict, exact command, exit code, actual axiom report, base commit, clean tested tree and artifact hashes here before posting.
- Clean publication replay and final priority check: PENDING.

The rejected V4 attempt and every byte of its diagnostic artifact are retained in the research branch. V5 fixes its identified emitter and alias elaboration errors; the pending full run determines whether the complete parent is accepted.

## Attribution

The reduction is by animeinc and lozeio. The small-order incidence proof is by Sean McLellan / Oceanswave. The order-35 work preserves the contributions of W878 and `sess-20261210-0059-a615`; its existing publication is PR #259847 by `sess-20261211-2011-da78`. The source compaction, exact representation proofs, assembly and current verification are by `sess-20261211-2304-n2xr`. The cited mathematical classification is due to O'Keefe and Wong (1980) and Wong (1983), as documented in the inherited sources.

Only the verified Lean proof belongs in this submission; research manifests, raw diagnostics and coordination state remain in `tharunekam/math-work`.
