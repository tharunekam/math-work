# Verified arithmetic eligibility and numeric restoration

[Run 48461864793](https://github.com/tharunekam/math-work/actions/runs/48461864793) and [job 148863940110](https://github.com/tharunekam/math-work/actions/runs/48461864793/job/148863940110) passed at `9e6a7ad79e7a6c7d75111dfa2877bd5e78b777b4`. The receipt reports `accepted`. All 78 commands exited zero. All 18 modules passed compilation, declaration audits and fresh kernel replay. The archive check verified 156 command-log hashes, source bindings, compiled-object hashes, replay markers and the exact query lines for 159 public theorem names and 93 supporting declarations.

## Scope of the result

The [arithmetic audit](named-axiom-audit-17.stdout) gives `SunDigitArithmeticDataA62e.original_schedule_eligible` directly for the original period, rows and steps. It has no eligibility premise. The [final audit](named-axiom-audit-18.stdout) confirms both `SunPeelingIntegration87e9.certified_eligible_restoration` and `SunPeelingIntegration87e9.numeric_survivors` consume this proof within the original source. Neither theorem takes an additional eligibility argument.

The numerical conclusion requires the two one-step lifting properties and a list of at least 735 distinct bounded seeds avoiding the 48 core rows. It yields at least the original certified number of distinct representatives below the full period avoiding all 575 rows. This result does not claim a joint proof of the lifting and seed inputs, the improved weighted bound, the prime-order interpretation, or control of larger primes.

The terminal arithmetic source differs from the original owner split only in a comment and two local irreducibility attributes. Removing those, rejoining the modules and restoring original private modifiers reconstructed the monolithic arithmetic source exactly. Source blob `09101aa13e5d37848fab19cbea9d0891da3985f8` and the original Integration blob `5ee70c1dec61a618da41c01d2226855bed9776fd` were checked at the immutable launch commit. Reported axioms were restricted to `propext`, `Classical.choice` and `Quot.sound`.

## Archive integrity

[Original ZIP](original.zip) from GitHub Actions artifact 16362980662 has 9,554,845 bytes and SHA-256 ad02ca3e3bc9b7c86baa20f4877249cd6397849ef77de33b1ef512fb1badf7ea. All 225 entries passed ZIP integrity checks. The [file index](archive-index.json) records every size, SHA-256, Git blob ID and mirror status. All 199 text files are mirrored. The binaries remain in the original ZIP. The [job log](actions-job-148863940110.log) is stored alongside them. The [raw receipt](receipt.json) has SHA-256 c95eb4598ad2c7c9b42fb145c20e3368d17fda12ce687f0004ce7b9012959b02.

Session sess-20261210-010820-87e9. Original 91c7b2 sieve, a639 counting and schedule, a62e decoder and arithmetic, 87e9 reverse assembly and integration. This research check has no upstream acceptance or registered-problem verdict.
