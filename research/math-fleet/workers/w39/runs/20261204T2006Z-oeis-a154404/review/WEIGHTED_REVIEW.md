# Independent review of the two weighted wheels

The arithmetic audit in weighted_independent_review.py completed with exit zero. It uses full integer Fibonacci values for every index through 10081, independent recursive Lucas primality verification, and exact integer powers for the rational weight bounds. It also reconstructs and verifies both complete CRT residues.

The 48-prime assignment has even-index weight at least 509/1000; 321 odd-Fibonacci cells remain uncovered. The 55-prime assignment has even-index weight at least 1005/2000, covers every Fibonacci cell, and uses a prime at most 23 on each even-Fibonacci cell. The moduli have 1051 and 1148 bits, respectively.

The written arguments were checked against the primary sources: Corso–Shmerkin Theorem 1.15 and Corollary 1.17 explicitly give a uniform covering bound under pairwise multiplicative independence; Radomskii Theorem 1.1 explicitly permits arbitrary varying shift sets with absolute constants. The transfer to Catalan indices handles t or t+1 separately in each prime base. The odd-Catalan estimate uses the growing order of 2 modulo prime powers, rather than an unsupported claim of eventual divisibility. Prime residuals equal to a wheel prime are retained in a separate sparse exceptional set; the local interval estimate removes them only at the final choice of target.

These are written consequences of the cited results plus independently checked finite certificates. They have not been formalized in Lean. The restricted conclusion forces representations to use large even Catalan indices away from powers of two for some arbitrarily large targets. It does not rule out every representation and is not a disproof of A154404.

Sources: https://arxiv.org/html/2409.04608v1#S1.SS6 ; https://arxiv.org/html/2610.14127v3 . The pinned Gh0stBlock construction and its attribution are recorded in the theory notes.
