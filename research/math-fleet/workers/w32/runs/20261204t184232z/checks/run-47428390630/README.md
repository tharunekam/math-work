# Rejected research candidate: run 47428390630

Source commit: 1e1bc415682fb3a9390ae3d24dde77f3250c8123
Source SHA256: a62d54ca23bd6d2fb9fb06d9f06227e9dc506f1000b466e4351583ca9f5f7360
Workflow: https://github.com/tharunekam/math-work/actions/runs/47428390630
Job: 145374836904

This 238-declaration candidate was rejected. The compiler reported five errors arising from three local proof issues and two unused-simplifier-argument warnings. It is not an acceptance receipt. The authoritative clean verified source remains run 47426114045 with 212 declarations.

## Diagnostics and next repair

1. The weighted unequal-mass proof called a multiplication lemma whose pinned signature is not the intended cancellation equivalence. The repair uses positivity and strict multiplication directly.
2. The ring-equivalence palette-card proof did not simplify the exact RingHom coercion. The repair supplies an explicit image-card equality chain and exact-function injectivity.
3. The product-ring cover proof reused image-membership witness names and passed the outer memberships to the original palette. The repair uses fresh names, explicit image types, and rewrites.
4. Remove the two reported unused hx simplifier arguments. No linter is disabled.

The equal-mass finite peeling induction and generic correlated-product proof produced no local compiler errors in this pass, but this failed aggregate is not substituted for a clean whole-source receipt.

## Exact command and pins

```sh
lake env lean --json -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxHeartbeats=2000000 -DmaxRecDepth=2000 Erdos661HelpersAudit.lean
```

Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
Formal Conjectures: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474
Compiler exit: 1
Research audit exit: 1

All raw and extracted logs are preserved beside this file. Full root acceptance is false, the official exact-root checker has not run, and the separate pending root still has one explicit proof hole.
