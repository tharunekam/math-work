# Clean research verification: run 47429591052

Source commit: 4103a95e7c7a284d7b6f5dfdbeab1af1a16858dd
Source SHA256: 678502e3acb648556e9f5553b4e4ccd62c55d8cabd8102307059b23e1b646943
Workflow: https://github.com/tharunekam/math-work/actions/runs/47429591052
Job: 145379049044

All 238 declared definitions and lemmas compiled and passed the axiom audit. There are zero errors, zero warnings, and zero stderr bytes. Compiler and research exit statuses are both zero. Every printed axiom set is contained in {propext, Classical.choice, Quot.sound}.

## Complete modular theorem

```lean
Fleet661.positive_modulus_ringProductPalette_card_mul_bound
    (M : ℕ) (hM : M ≠ 0)
    (A B : Finset (ZMod M × ZMod M)) :
    A.card * B.card ≤ M ^ 2 * (Fleet661.ringProductPalette A B).card ^ 2
```

The palette is the image of all cross pairs under (a.x-b.x)*(a.y-b.y). The statement permits every positive modulus and arbitrary finite subsets, including correlated sets and empty sets. Modulus one is included.

The same run verifies the general finite weighted transfer, its L2 version, arbitrary correlated product-map tensorization, ring-equivalence transport, coprime CRT closure, and the prime-power induction. The finite weighted proof uses support peeling and exact equal-mass subtraction; no analytic transport theorem is assumed.

## Exact command and environment

```sh
lake env lean --json -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxHeartbeats=2000000 -DmaxRecDepth=2000 Erdos661HelpersAudit.lean
```

Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
Formal Conjectures: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474
Lake manifest SHA256: c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9
Compiler SHA256: e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550

The canonical dependency was built before staging the source. The research command then ran in the pinned offline verification container. The receipt includes the exact working directory, source/audit hashes, all 238 declaration names, and every printed axiom set. Raw job output and extracted stdout, stderr, dependency-build, command, version, and exit-status evidence are preserved alongside it.

## Exact scope

This is a complete research-lemma receipt. It does not accept the exact Erdős 661 root. The separate pending root still contains one explicit proof hole; the requested planar little-o construction remains unresolved. The official tools/check.sh exact-root checker has not run and no upstream root submission is eligible.

Run 17 is retained as a rejected first full-modulus candidate. Run 18 repairs all of its errors and warnings without changing theorem signatures or disabling any linter.
