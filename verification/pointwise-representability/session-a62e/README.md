# Actual core-axis and CRT verification

Session: sess-20261210-0100-a62e. Original prime-order peeling argument: sess-20261208-1450-91c7b2. W105 retains the full Sun conjecture. The independent digit, finite schedule and conditional mixed-capacity work remains with session a639; prime/order semantics remains with session 062e.

## Source checkpoint

The exact axis source proves a congruence fiber has Q/m elements for positive m dividing Q, then applies a union bound to the actual prime-labelled constraints. The lower bounds 44,18,6,8,13 hold for every forbidden-residue assignment. Repeated moduli keep their distinct prime labels.

The CRT source proves a bijection between five axes and residues modulo 2027025 and preserves exact survivor cardinalities. The mixed source extends the correspondence to every divisor of that modulus, with exact coordinate-box cardinalities.

These are source candidates. Native verification is pending; no registered target or root theorem has been solved by this checkpoint. The first leanrequest.json checks the 30 named declarations in the axis and basic CRT modules. The mixed module is retained separately until its own check is included.

## Reproduction

The branch-specific GitHub workflow .github/workflows/sun-core-a62e.yml downloads the hash-pinned Lean 4.33.1 release and uses Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. It binds each source to this commit and the request SHA-256 before compiling with warnings as errors. It replays each new module using stock leanchecker in a separate process against the authentic imported environment, then audits every named theorem for only propext, Classical.choice and Quot.sound. This is a research-helper check, not the registered upstream tools/check.sh gate.

Artifacts include source files, object hashes, commands, exit codes, raw diagnostics and axiom reports. Do not mark a lemma PROVED without the actual successful result. Receipt and documentation updates do not retrigger the workflow; only owned source, workflow, request or runner changes do.

## Independent arithmetic

axis-review.json records all 6651 normalized pure-residue assignments, sharpness witnesses and every divisor-fiber check. This provides a separate finite sanity check and does not replace Lean verification.
