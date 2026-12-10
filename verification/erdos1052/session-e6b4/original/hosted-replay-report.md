# Original cofactor replay: passed

The original CoprimeCofactorObstructions and BinaryCofactorObstructions sources passed the complete hosted replay in run **48433508194**, job **148766085766**, at evidence commit **865ad249fae086a0d0aaf3eb2f2c7602d837f80f**. The standalone CofactorReciprocityQR source also passed. The artifact was finalized on December 9, 2026, at 6:52 p.m. CST (December 10 at 00:52 UTC).

This closes the original cofactor replay scope. It does not close RowsClosed, the full H3 theorem, or a uniform classification of all exponent values. The nine original statements retain their original hypotheses and conclusions.

## Exact source repair

The compiler rejected the historical run **48266073497** because CoprimeCofactorObstructions contained a second module docstring. The repaired active runner checks the immutable input hash, deletes exactly one ASCII `!` from the second `/-!` opener at line 140, checks the exact derived hash, and retains the original source in the receipt.

- Immutable source: 11,839 bytes; SHA256 `eaf08357468f8dba90150e1961e46b5555eeb84884705a46753e6111baab44ec`.
- Derived compiler input: 11,838 bytes; SHA256 `ac3e6b59b06365724ef62b96d23e158e3b7e348e8228ae37f454890cf32fd4ee`.
- Deleted byte: zero-based offset 5956.
- Every theorem statement and proof token is unchanged. All other five checked source files are byte-identical to the immutable historical inputs.

The existing workflow now uses the repaired script at `verification/erdos1052/coprime-cofactors/session-6070/replay.py`. Its SHA256 is `a10df245c689b23f13320e22265da6ef7064d8295680e75e061b4279374b5c25`. The historical runner is retained separately. Strict compiler flags, the independent kernel checker, and the complete named-axiom parser are unchanged.

## Successful gates

All 26 commands in the two raw receipts exited zero. The canonical ancestor build completed successfully with 8,996 jobs in 920.750 seconds. All nine generated canonical source files are included and hash-identical to the locally frozen original-pin sources.

| Audited module | Strict compile | Independent kernel replay | Named axiom audit | Targets |
| --- | ---: | ---: | ---: | ---: |
| CoprimeCofactorObstructions | 14.203 s | 20.375 s | 11.453 s | 5 |
| BinaryCofactorObstructions | 20.110 s | 26.844 s | 11.500 s | 4 |
| CofactorReciprocityQR | 4.843 s | 9.891 s | 5.125 s | 1 |

Each audited module was compiled with `lean -j1 -DwarningAsError=true`, replayed with `leanchecker --verbose`, and audited by a separate strict Lean invocation containing the exact `#print axioms` requests. Each named output contains exactly `propext`, `Classical.choice`, and `Quot.sound`. The three source prerequisites also compiled successfully, without diagnostics, under the original runner's existing prerequisite flags.

## Nine original public statements preserved

The full exact signatures and their hashes are retained in `hosted-success-audit.json`.

| Declaration | Preserved content |
| --- | --- |
| `Uniform53.exists_seed_progression` | For every dyadic level and positive modulus, arbitrarily large odd coprime cofactors occur with a prime `q = 2^(k+1)*d+1`, `q % 53 = 2`, and `9 ∣ q+1`. |
| `Level18Uniform.reciprocity_seed` | A prime of that shape and residue divides `53^(2^k*d)+1`. |
| `Uniform53.excludes_class` | Under unitary perfection and the unique repeated odd prime 53 hypothesis, the corresponding factorization residue class is excluded. |
| `Uniform53.exists_coprime_obstruction` | At each dyadic level, arbitrarily large odd divisors coprime to a prescribed positive integer exclude all their odd multiples as possible cofactors of the 53 exponent. |
| `Uniform53.arbitrary_progression_gaps` | Each progression with positive even step and odd initial term has arbitrarily distant blocks of any specified length excluded from the odd part of the 53 exponent at the chosen dyadic level. |
| `BinaryCofactor53.forbidden_binary_divisor` | When the binary valuation is twice an odd number, a prime `4*d+1` satisfying the original assumptions forces `d` not to divide that odd half. |
| `BinaryCofactor53.fresh_binary_divisor` | Arbitrarily large odd forbidden divisors can be chosen coprime to any prescribed positive integer. |
| `BinaryCofactor53.explicit_binary_divisors` | The odd half of the binary exponent avoids the six divisors 67, 139, 193, 373, 409, and 499 under the original hypotheses. |
| `BinaryCofactor53.arbitrary_binary_gaps` | The corresponding odd progressions contain arbitrarily distant blocks excluded from the odd half of the binary exponent. |

The standalone QR file separately checks the same `Level18Uniform.reciprocity_seed` type. The original and standalone versions live in separate stages; they are not jointly imported.

## Immutable pins and artifact

| Component | Commit |
| --- | --- |
| Evidence | `865ad249fae086a0d0aaf3eb2f2c7602d837f80f` |
| Canonical catalogue | `a4e10c75eff962e92a870b2acc40b2b39c11505f` |
| FormalConjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Lean 4.33.1 | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |

Artifact **16352602762**, `erdos1052-cofactor-strict-48433508194-1`, is **300,062 bytes**, with SHA256 **`732cd7985b81ad0dffbf4450502f588681a480255539b170e7653b74d0ee2469`**. Its digest was independently recomputed and matched both the GitHub API metadata and the upload log. All 77 ZIP members were checked against the extracted bytes. The job log, raw stdout/stderr, complete receipts, source inputs, original unmodified Coprime source, and generated canonical sources are retained.

The hosted packet records six `.olean` hashes. It does **not** contain those native object payloads or per-facet presence data; this audit does not claim to recompute those six object hashes. It validates the complete source-bound hosted compiler, kernel, and axiom receipts. A separate local native archive contains only the outputs that actually completed locally.

## Local outcome retained separately

Local attempt 2 ended on its own at **2026-12-10 00:51:21 UTC**. Its monitor and Lake wrapper exited 1 after the canonical build ran for 3,339.986 seconds; the raw log reports that Lean compiling the fourth ancestor exited **137**. It did not reach the original cofactor targets. Exit 137 is consistent with process termination by SIGKILL; the exact cause is not established by these records.

`failed-attempt-2/termination.json` retains that distinction, alongside the untouched receipt and full captured streams. `local-attempt2-partial-native.tar.gz` preserves the actual emitted outputs of the first three canonical modules and the separately passed local QR module. Its manifest records main/private/server/IR facet presence individually. Legacy canonical modules emitted a main `.olean` and `.ilean`; the QR module emitted its main, private, server, and IR facets. This archive is a partial native snapshot with pinned external dependencies, not a complete original import closure.

The coherent historical four-module cache passed two isolated `lake --no-build --no-cache` freshness checks, including the exact live configuration. No historical packet was activated in the live original cache, and no new local original replay was started after the hosted success.

## Reproduction and evidence boundaries

`audit_hosted_success.py` independently checks archive integrity, exact source preservation, full named output coverage, unchanged source signatures, pins, command flags and exits, canonical source equality, and the original versus repaired verifier functions. It produces `hosted-success-audit.json` and does not execute Lean.

The hosted workflow and runner snapshots in `hosted-success-provenance/` give the exact Lean replay procedure. The evidence package retains the historical failure artifact and all inputs needed to assess the one-byte repair. Mathematical success here is limited to the original nine cofactor theorems and the separately checked reciprocity lemma; broader H3 work remains a distinct gate.

Sources: [successful run](https://github.com/tharunekam/math-work/actions/runs/48433508194), [successful artifact](https://github.com/tharunekam/math-work/actions/runs/48433508194/artifacts/16352602762), [exact active runner](https://github.com/tharunekam/math-work/blob/865ad249fae086a0d0aaf3eb2f2c7602d837f80f/verification/erdos1052/coprime-cofactors/session-6070/replay.py), and the raw files packaged here.
