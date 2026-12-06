# Ten primorial lower witnesses

Alben Weeks gives seven starting integers in Table 6 and three unit endpoints in Section 8.1 of *Computing Jacobsthal’s Function on Primorials: Exact Values and Constructive Bounds*, Hexagon 2610.00660v1. Table 6 prints the first covered site, one larger than the left unit. Section 8.1 prints the left unit. The gap distance exceeds the covered length by one. [Paper and original source](https://hexagonmath.org/2610.00660v1)

The ten source files prove coverage of each integer strictly between the two units by its least prime divisor. For each such position the certificate checks primality, the cutoff, the covering residue, divisibility of the covered integer and divisibility of the primorial. The last two facts imply that the prime divides the gcd. Only the endpoints need direct gcd computations in Lean. The monotonicity lemma gives each lower bound for every prime cutoff at least the displayed cutoff.

Run `python3 -I finite-weeks/replay.py OUTPUT --tex ORIGINAL_MAIN_TEX` from the worker directory. The replay uses the pinned arithmetic verifier and canonical lower-bound lemma in `finite-published`. It recomputes all 19,296 least prime divisors, both endpoint gcds per row and the primorial. Its generated Lean files must match the ten committed sources byte for byte. The native checker separately records every command, source and object digest, raw exit and axiom report.

The independent integer check passed. The two original Lean shard verdicts are pending. The near-linear registered Erdős 687 assertion remains open.
