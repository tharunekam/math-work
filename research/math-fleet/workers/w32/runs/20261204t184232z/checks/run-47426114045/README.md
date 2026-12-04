# Clean research verification: run 47426114045

Source commit: 48949886b216dbcc1ee291fecb0373436bd6fe1c
Source SHA256: e6e031cd535520f697c76052e2d7364f87ad441999ddd8c54f6bfd3ae1caac65
Workflow: https://github.com/tharunekam/math-work/actions/runs/47426114045
Job: 145366940080

All 212 declared research definitions and lemmas compiled and passed the axiom audit. There were zero compiler errors, zero warnings, and zero stderr bytes. Compiler and research exit statuses are both 0. Allowed axioms are only propext, Classical.choice, and Quot.sound.

## Verified new result

`Fleet661.prime_power_ringProductPalette_card_mul_bound` covers every prime p, every exponent e, and arbitrary finite subsets A,B of (ZMod (p^e))^2:

```text
A.card * B.card <= (p ^ e) ^ 2 * (ringProductPalette A B).card ^ 2
```

The proof uses exact finite-ring fiber counts, residue projection classification, normalization, common-strip descent, and induction on the exponent. No exponent bound, Cartesian-set restriction, or extra nonemptiness hypothesis is imposed.

## Exact environment and command

Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
Formal Conjectures: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474
Lake manifest SHA256: c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9
Compiler SHA256: e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550

```sh
lake env lean --json -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxHeartbeats=2000000 -DmaxRecDepth=2000 Erdos661HelpersAudit.lean
```

The canonical dependency was built before staging the research source. The research command ran in the workflow's offline verification container with pinned dependencies. The JSON receipt records the working directory and all audited declarations and axiom sets.

## Scope

This is a research-lemma verification receipt. The exact Erdős 661 little-o construction remains unresolved with one explicit hole in the separate pending root. The official tools/check.sh exact-root acceptance check has not run. No upstream submission is eligible. The weighted transfer and composite-modulus CRT extension are not certified by this run.

The complete raw job log and extracted compiler, dependency-build, version, command, and exit-status evidence are archived beside this file. Runs 13–15 remain archived rejected candidates; this run supersedes their compiler errors.
