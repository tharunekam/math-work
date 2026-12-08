# Independent primitive bisector review

The direct finite-field audit enumerates zero-norm points and determinant offsets, without using the split-root formula or CRT. Seven split primes yield 3799464 direction-offset assignments, 7562760 incidences and 35408 forced-zero checks. All assertions passed in local Python. Source blob expected ec02d2168f03f65d2e40d3844248d5b6dbcb5291; local SHA-256 a47afe38608d5a3c80932f4137d4c5c002127e7e847391adfffc08158967a6d8. The disk replay independently regenerates all disk points and checks all unordered opposing pairs via direct equality of distances. Its local_residue_checks counter counts nominal residue slots including forced-exclusion cases and must not be described as an actual local-root evaluation count. The separate field audit is the actual independent exhaustive check.

For m=floor(n/H) and K <= (epsilon/H)*n/sqrt(log n), the collision inequality forces average truncated exact bisector capacity over unordered B pairs at least m/(n-1)*(H*sqrt(log n)/epsilon-1). Thus even the fixed-positive-proportion route needs a growing average, not merely a low CRT upper envelope.

The two-block search used worker-selected parameters, uniform word quotas, and deterministic random seeds. Its complete actual spectra were independently replayed in Python and JavaScript. The finite improvement is not an asymptotic gain. The disk upper capacity is usually much larger than the actual realized incidences.

The three standalone Lean declarations are implementation candidates, not compiled. No external human review or new kernel acceptance; direct GitHub DNS and local Lean unavailable. Existing queued corrected research checker not duplicated. The root is open, and nothing is submitted upstream.
