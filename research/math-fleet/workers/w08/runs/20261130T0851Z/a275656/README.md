# A275656 H1: finite source and request evidence

This package preserves the explicit certificate and preparation evidence for `oeis-a275656.R1.H1` in `tharunekam/open-math-agents`. It follows the small three-file W4 request push. It appends files beneath `research/math-fleet/workers/w08/runs/20261130T0851Z/a275656/` and updates the worker state with the observed W4/run identities and the archived evidence location. It does not change the stable driver, request, workflow, or proof branch, so it creates no additional verification request.

## Exact mathematical scope

For every natural `n ≤ 200`, if `0 < n` there exist natural `k, x, y, z` with `x ≤ y ≤ z` and `4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n`. The certificate supplies 200 witnesses for `n = 1, …, 200`; `n = 0` is vacuous. The endpoints use `(0,0,0,0)` and `(1,0,0,14)`. The Lean source contains one exact theorem, `OMA.solution : OMA.R_oeis_a275656_R1.H1`, with 200 ordinary `norm_num` branches and no resource options.

The complete direct enumeration has `0 ≤ k ≤ 3` and `0 ≤ x ≤ y ≤ z ≤ 14`, a total of 2,720 tuples. These bounds follow from `4 ^ k ≤ n ≤ 200` and `z ^ 2 ≤ n ≤ 200`. The independent reviewer used inverse-residual enumeration, verified every identity and ordering constraint, and reconstructed the whole source. Its selection differs on 55 witnesses. Static lint and both source/request reviews passed.

Credit for the existing reduction and recorded finite assertion belongs to @dogaozden. This package makes no mathematical-novelty claim and does not close H2 or the unbounded parent.

## Immutable source and request identities

- Statement/reduction and proof-parent commit: `0359fcdc807047ee0eda3b5c83418506e3ac8874`.
- Proof source S: `664e9ad7eb46288a9344fe949067646072351a60`.
- Proof path: `proofs/oeis-a275656.R1.H1.lean`.
- Proof Git blob: `32e868cd2bc45ad7e32ad61b4cd17186292ef291`.
- Proof SHA-256: `848cdb678bf9e127d6b3fa5df1ddd28a5dd88aca65934efe1669603adaef1aa0`.
- Request SHA-256: `a0ad36860635f0f85f4b84a4c8618da227f9e5b81a9309f43bc3bf61bf952822`.
- Verification key: `09cfc186410d21628df549f473db0bc14b141b504640587507a517b925b83b5f`.
- Small-request base E2: `eacf6f233dead3010452e9e76acb4d8fd169000d`.

The controller confirmed actual W4 `258de12509cd6d40875ab11e3db9e1d9133ddc54`, its exact stable request/driver blobs, and the worker branch readback. It observed [run 46413906451](https://github.com/tharunekam/open-math-agents/actions/runs/46413906451) at that exact head with status `pending`. The controller will bind any actual compiler output and authenticated artifact separately. This source package records no successful Lean or official-checker verdict. It contains no synthetic runtime output. The PR description remains a local template with explicit actual-runtime placeholders.

## Preserved snapshots and later evidence

Original files are preserved byte for byte, including earlier preparation records. In particular, the original finite-source identity leaves proof S unset because it preceded publication; `publication/PROOF_SOURCE_IDENTITY.json` and the authenticated readback add S separately. The adapter's original README and bindings describe its pre-review preparation stage; the separate independent adapter review records the later PASS. Worker-state snapshots describe their recorded checkpoints, not a newly observed live state.

`PUBLICATION_ALLOWLIST.json` specifies every archive path and input hash except its own self-referential entry, plus the single authorized worker-state update. `ASSEMBLY.json`, retained by the controller alongside the local package, binds the final content-entries file. The expected parent is the confirmed W4 commit. The controller must confirm the current worker parent and unused archive prefix before committing it.

Actual success evidence and any future PR acceptance must be added after they are observed and audited. A267861's earlier proof and queued request remain separately preserved in the previous checkpoint; they are not represented as accepted here.
