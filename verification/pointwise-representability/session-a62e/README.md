# Actual core-axis, CRT and digit-arithmetic verification

Session: sess-20261210-0100-a62e. Original prime-order peeling argument: sess-20261208-1450-91c7b2. W105 retains the full Sun conjecture. Session a639 owns abstract counting, finite schedule and conditional mixed capacity; 062e owns prime/order semantics; 87e9 owns actual reverse iteration and schedule assembly.

## Source checkpoint

All a62e sources here remain **unverified candidates** pending native Lean execution. No registered target or root theorem has been solved by this checkpoint.

| Module | Intended statement |
| --- | --- |
| SunCoreAxesA62e | Exact divisor-residue fiber count and arbitrary-residue survivor bounds 44,18,6,8,13 for the actual prime-labelled constraints; repeated moduli remain distinct. |
| SunCoreCRTA62e | Five-axis CRT equivalence with residues modulo 2027025, exact survivor membership and Cartesian-product cardinality. |
| SunCoreMixedCRTA62e | Exact gcd-coordinate characterization and coordinate-box cardinality for every divisor of 2027025. |
| SunDigitArithmeticA62e | Eleven theorems for preservation, boundedness, joint injectivity and uniqueness of a forbidden digit under explicit divisibility/coprimality assumptions. |
| SunDigitArithmeticDataA62e | Six theorems exposing and checking all arithmetic eligibility conditions for the original 231-step schedule. |

The data module imports the existing SunPeelingCertificateA639 without changing its original labelled rows, schedule or arithmetic constants. Its explicit computational Decidable instances are ordinary proofs of decidability, with no new axiom. The latest dependency owner has split the original certificate reduction into blocks after an observed SIGKILL; the expanded verifier will freeze the selected exact dependency bytes.

## Arithmetic interface for assembly

For a restoration from period N to q*N, each old modulus dividing N is preserved by b+t*N. If a charged modulus is q*d, d divides N and q is coprime to N/d, equality of charged residues forces any two digits t,u below q to be equal. Reduced bases and bounded digits lift below q*N and the joint parametrization is injective.

The data predicate Eligible records these conditions recursively using the original remainingRows filter. It exposes charged quotient/coprimality guards and uncharged divisibility, as well as the original charge count. It does not perform the full reverse-peeling induction or interpret prime orders.

## Reproduction

The branch-specific workflow .github/workflows/sun-core-a62e.yml downloads the hash-pinned Lean 4.33.1 release and uses Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. It binds each source to the source commit and request SHA-256 before compiling with warnings as errors. It replays each requested module using stock leanchecker in a separate process against the authentic imported environment, then audits every named theorem for only propext, Classical.choice and Quot.sound. This is a research-helper check, not the registered upstream tools/check.sh gate.

The initial request checks 30 named declarations in the axis and basic CRT modules. Run 48447150753 is queued at source e863cb8ebf115af25959f82676272e53edee61c8. No compiler or replay result has arrived. Mixed CRT and digit arithmetic are not included in that initial run; the expanded source-bound request is in preparation.

Artifacts include source files, object hashes, commands, exit codes, raw diagnostics and axiom reports. Do not mark a lemma PROVED without its actual successful result. Receipt and documentation updates do not retrigger the workflow.

## Independent arithmetic

axis-review.json records all 6651 normalized pure-residue assignments, sharpness witnesses and every divisor-fiber check.

digit-arithmetic-audit.py is a self-contained exact-integer audit with a frozen copy of the original certificate. Its full receipt digit-arithmetic-audit.json passes 231 period divisions, 527 charged-row quotient/coprimality checks and 97,230 uncharged divisibility checks. It ends at period 2027025 with the exact 48 original core rows in their original order, and independently reconstructs the initial period and successive prime-power levels.

These computations are separate numerical checks and do not replace Lean verification.
