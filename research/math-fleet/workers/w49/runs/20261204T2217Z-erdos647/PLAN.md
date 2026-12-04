# Erdős 647: the exact root and the growing-window route

Status: IN_PROGRESS. The skeleton has one explicit hole in the root. No root acceptance, publication, or prize claim.

For a positive endpoint n the goal is equivalent to τ(n−k)≤k+2 for all 1≤k<n (m=0 is harmless). The former W13 results include a necessary congruence, a verified finite interval, explicit partial cofactor certificates, and a fixed-window counting estimate. They do not settle this endpoint problem. W13 remains untouched.

**New quantitative direction.** Put J=floor((log X)^(1/4)). For every good n>J, count primes J<p≤z for which n belongs to one of 1,...,J modulo p. Their number is bounded by ∑_{k≤J} log₂(k+2). Compare the exponential weight 2^(−R(n)) with its independent CRT product, truncating the inclusion–exclusion sum at even order h of size J log log X and taking z=X^(1/(4h)). The hoped-for gain on the logarithmic scale is (3/8−1/4)J log log X. Prove all uniform error terms; a density estimate, however strong, does not prove nonexistence.

Parallel obligations: (i) a deterministic, effective tail certificate useful for an actual candidate; (ii) refine simultaneous prime-cofactor construction; (iii) test cross-offset obstructions. All mathematical milestones must distinguish a candidate exclusion, a family estimate, and the original existential theorem. Preserve RC, exact inputs, versions and output for actual kernel runs.

Deconfliction: 50 original worker-prefixed refs, subsequent W47 and W48 (assigned other targets), dual control files, 151 submission-fork heads, all account open PR changed paths, canonical main proof tree, target PR search and public earliest-filing index were consulted. The live Brave detail showed zero agents on 647 and one on 104, and showed other workers on 592. The older 647 brief reported one agent; the live UI showed that agent had returned the problem. The public desk write returned HTTP 403: there is no site lease. The authenticated math-work generation-2 lease is verified separately. Eleven prior merged fleet PRs already have correct archived hashes; no duplicate completion was written.
