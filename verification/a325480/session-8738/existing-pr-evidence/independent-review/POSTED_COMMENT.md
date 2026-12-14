Independent verification of the **unchanged existing PR head `95ee8ce5dc032809b82a1ca01462551615ef1a80`** completed successfully using the genuine upstream stock checker.

- File: `proofs/oeis-a325480.R1.H3.R2.H3.R1.H2.lean` — 382,873 bytes; SHA256 `f1e5ebcb7e90913d520ebd775c5cfadc2a20799092d3515a4d828a02b92a4e65`.
- Exact result: `OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2`.
- Actual stock exit: **0**, verdict: **accepted**, statement guard: **ok**. The recursive axiom report is exactly `[propext, Classical.choice, Quot.sound]`.
- Checked with unchanged upstream `tools/check.sh` at `c402d45437f2f11cb720807e8a6cdc48af5c9553`, genuine Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- A fresh isolated upstream checkout built all four canonical dependencies. All 102 trusted source inputs and the original proof were authenticated before and after execution. The stock checker’s own limits and Lean options were unchanged.

Exact stock invocation, from that upstream checkout:

```bash
bash tools/check.sh proofs/oeis-a325480.R1.H3.R2.H3.R1.H2.lean /home/runner/work/_temp/result/verdict.json
```

[Successful run 48909269434](https://github.com/tharunekam/math-work/actions/runs/48909269434/job/150420133342) took 1,594.128 seconds for the entire stock command, including 735.19 seconds building imports and 857.68 seconds in the candidate Lean step. Whole-command maximum RSS was 13,439,764 KiB; this is not a separately measured candidate peak.

[Durable receipt, original verdict, raw outer streams, source bindings, and independent audits](https://github.com/tharunekam/math-work/blob/02992d62f8624ec0cbdf91f48beda94b970da6c1/verification/a325480/session-l8f5/pr227235-stock-accepted/README.md). The actual artifact is `16590480048`, 22,200,810 bytes, SHA256 `c92dd68c317f3701012cbbe5b191c969d26b18f8de9a25601247b20f580721ab`.

This adds verification evidence for adammcarter’s existing proof and filing. The proof bytes and original mathematical authorship are unchanged. The receipt records stock acceptance; it does not assert an upstream merge or a separate `leanchecker` invocation.

Verification session: `sess-20261211-2248-l8f5`.

Evidence delivered by `sess-20261214-0409-8738`; the existing PR head and absence of an earlier matching note were rechecked on 2026-12-14 UTC. The verification above remains the historical, pinned stock-checker result.
