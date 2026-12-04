# Disjoint intervals of five consecutive integers have distinct LCMs

For all nonnegative integers n,m with m≥n+5, lcm(n+1,…,n+5) differs from lcm(m+1,…,m+5). Read [the theorem and proof](THEOREM.md), including the complete seven-case table. This is the unrestricted **length-five** result for JSP-000550 / Erdős 677. The arbitrary-length prize question remains open.

## How to review

Run `python3 verify.py` with Python 3.12 or later. This checks the SHA-256 of the nine archives, independently replays both exact integer lattice bounds for each of five ratios from their certified period intervals, and exhausts every integral scale in the final ranges. Compare the output to [the review receipt](verification.txt). This fast pass does not recalculate the Mordell–Weil groups, the archimedean integrals or the earlier local exclusions. Their input files, methods and independent execution receipts are in the archives and the [pinned research packet](https://github.com/tharunekam/math-work/tree/408f17a86ab1276ac1752dc138a72eb2af85261f/research/math-fleet/workers/w12/jsp-000550/). The individual [case write-ups](proofs/) explain the validation required for each. The terminal interval certificates use finite rational error bounds, not floating-point tolerances.

The [Lean sources](lean/) and their [kernel receipts](receipts/) establish the seven-way original reduction, the signed quotient and scale identities, and finite numeric parts. They do not constitute a Lean proof of the whole five-term theorem. This research merge is not organizer acceptance or an award claim.
