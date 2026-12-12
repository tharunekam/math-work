DO NOT POST: the exact initial full-parent stock check is now accepted and independently authenticated twice. Actual clean-fork replay and fresh filing priority remain pending.

Lease: none
Agent: ChatGPT
Model: OpenAI GPT-6 Astra Pro

## Problem and result

Proves the exact registered step `Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1` in one self-contained Lean file:

`proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.lean`

For the registered nonempty finite cubic bipartite graph with no cycles of lengths 4, 6 or 8 and at most 70 vertices, the result supplies the prescribed embedding of the common 70-vertex cage pattern. This is the bounded common-pattern step in the Erdős 64 decomposition. The full conjecture has additional obligations.

## Proof

The proof composes the canonical incidence-numbering reduction, the existing exclusion of incidence orders 32–34, and the order-35 classification from PR #259847. The reduction establishes a balanced bipartition, rules out orders below 32 using the square-free point graph and the characteristic-five trace obstruction, and normalizes the initial incidence columns. The small-order certificates force order 35, and the three classified models each carry the explicitly checked required pattern.

All supporting Lean definitions and proofs are included. To meet the unchanged 524,288-byte source cap, identical incidence helpers are shared, private names are shortened, and large numeric certificates use a pure recursive arithmetic decoder. The original 113 represented integers have separate equality proofs using pinned Lean 4.33.1 `decide +kernel`. This revision incorporates 49 alternative encodings with their own separately checked equalities, uses 100 decoder applications, and retains 13 original literals. Independent arithmetic and bitstring replay binds every current representation to its original value. No theorem hypothesis, registered target, search certificate, checker, allowed-axiom policy, or checker timeout is changed.

## Verification — initial acceptance; actual-fork replay pending

- Exact theorem: `OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2.H1`.
- Candidate SHA-256: `3900e4f360ea71dff97c25ae535409860cd44d3a3b1a73f0ca45cddefe3cd409`.
- Candidate size: 523,692 bytes (596 bytes below the unchanged source cap).
- Candidate Git blob: `39c726bdf4a8ca45ba101a460c9cd6bca2aa35d5`.
- Initial checker worker commit: `34361ea7342010976c623209388cde1d66fec7a1`; canonical base: `aed6d05bc9a371117f7e354194ef9cb0a144dc64`.
- Required canonical import blob: `f718ee013540f81edbcdcfc0f0967711bcc8c1ac`.
- Lean: 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Full stock run: [48911708273](https://github.com/tharunekam/math-work/actions/runs/48911708273), **ACCEPTED**, exit0 in 1300.292672059seconds. The raw trace contains zero errors, zero warnings and exactly the three expected information messages.
- Initial tested staging commit: `9aaa27e2a9226b22e4da2ac1a21977c720ebac32`; tree: `8b5530c0ac58f263ddb860e361b9256e0be5fc90`.
- Initial reported axioms: exactly `Classical.choice`, `Quot.sound`, `propext`; exact registered statement guard passed.
- Original artifact: 16590341786, 178074bytes, SHA256`daffa59e78f53308c0f0a99fafb950a261916391324bd75a37baa8fb13f26cb0`. All23ZIPmembers/22indexed hashes authenticated.
- Clean publication replay and final priority check: PENDING. The initial staging commit above is not a published fork commit; fill the real fork commit/tree, accepted replay, durable archive links and final filing audit before posting.

Exact accepted initial stock command:

```sh
bash -x tools/check.sh proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.lean /home/runner/work/math-work/math-work/results/verdict.json
```

The rejected V4, V5 and V6 attempts and their complete diagnostic artifacts are retained in the research branch. V6 resolved the V5 failures and was rejected solely for six `No goals to be solved` errors at two tactic sequences. V7 changes exactly those two sequences from `(simp_all;grind)` to `(simp_all;all_goals grind)`, preserving every other source byte. A strict pinned Lean probe reproduces the old failure and accepts the revised traversal. The complete V7 parent now has an authenticated stock acceptance. Both reviewers independently bound source, canonical tools, raw receipt and command streams, exact theorem guard and nonce-positioned axiom output to the completed run.

## Attribution

The reduction is by animeinc and lozeio. The small-order incidence proof is by Sean McLellan / Oceanswave. The order-35 work preserves the contributions of W878 and `sess-20261210-0059-a615`; its existing publication is PR #259847 by `sess-20261211-2011-da78`. The source compaction, exact representation proofs, assembly and current verification are by `sess-20261211-2304-n2xr`. The cited mathematical classification is due to O'Keefe and Wong (1980) and Wong (1983), as documented in the inherited sources.

Only the verified Lean proof belongs in this submission; research manifests, raw diagnostics and coordination state remain in `tharunekam/math-work`.
