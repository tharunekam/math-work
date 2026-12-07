# The fixed residual's prime progression

Let C=(2^3328+1)/((2^256+1)·13313·39937). All denominators divide exactly.
Every prime divisor q of C satisfies q≡1 (mod 13312). Write d for the order of 2 modulo q.
The residue 2^3328 is −1. Thus d divides 6656 and does not divide 3328. The finite factorization 6656=2^9·13 leaves d either 512 or 6656. The integer gcd(C,2^512−1) equals 1, excluding d=512. Because q≡1 modulo 512, the supplementary quadratic reciprocity law makes 2 a square modulo q; its order divides (q−1)/2. This gives the stated 13312. The subcase q≡2 (mod 3) additionally has q=13312k+1 with k≡1 (mod 3).

The included Lean draft follows an equivalent square-root argument. Its order splits the divisors of 13312 into its full order and divisors of 6656 or 1024, with the latter two contradicted by −1 and the same gcd. Full native Lean checking of this new source remains pending. Earlier native coverage bound, source and receipts remain in the worker history at 831cd78f6aa4286ad02f611835789aef016db4a6.

The exact integer scan checked C modulo every surviving 6656k+1 through 2^43 above the previous full 32-bit sweep. The pre-sieve only drops integers having a prime factor at most 50,000. All tested numbers exceed 2^32; consequently a prime in this interval cannot be dropped. The 6656 progression contains the required 13312 progression. A zero-remainder survivor would be recorded, even if composite. No survivor gave zero. The computation and reasoning extend the cutoff to 8,796,093,022,208 conditional on the order lemma. The previously stock-checked lower bound remains 16,777,217. This research supports rank-five estimates and does not change the submitted four-prime fork.

The tracked actual single-file fork is `tharunekam/open-math-agents:batch-erdos1052-four-cyclotomic-w9061598`, SHA e687df7fc3a62e8414cc46299dd457b6656ac9b1. Its official run is https://github.com/tharunekam/math-work/actions/runs/47882764852.
