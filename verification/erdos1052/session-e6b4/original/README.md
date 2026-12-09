# Original cofactor replay repair

Session: `sess-20261209-2323-e6b4`. Checkpoint: 2026-12-09 23:45 UTC.

The frozen original `CoprimeCofactorObstructions.lean` has SHA-256 `eaf08357468f8dba90150e1961e46b5555eeb84884705a46753e6111baab44ec`. The repaired runner preserves those input bytes and stages a derived file by deleting exactly the `!` in its second `/-!` opening at line 140. Derived SHA-256: `ac3e6b59b06365724ef62b96d23e158e3b7e348e8228ae37f454890cf32fd4ee`. All declarations and proof tokens are unchanged. Two independent source reviews confirmed that one-byte difference and the unchanged compiler, kernel, and named-axiom gates.

`qr-receipt.json` records a fresh passed strict compilation, independent kernel replay, and named axiom audit for `CofactorReciprocityQR`, using only the three permitted standard axioms. The integrated original cofactor replay is still building the original pinned canonical dependencies. This checkpoint does not assert that the integrated replay passed.

The updated existing runner is `verification/erdos1052/coprime-cofactors/session-6070/replay.py`. Its existing push-triggered workflow `.github/workflows/erdos1052-cofactor-strict-6070.yml` supplies the unchanged canonical `a4e10c75eff962e92a870b2acc40b2b39c11505f`, FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` pins. It now retains the derived-source hashes and all exact generated canonical source bytes before compilation.

Original mathematical authorship is preserved. This session owns verification recovery only; no registered parent or upstream proof is published by this checkpoint. The original replay and full numeric H3 scopes remain claimed and running.
