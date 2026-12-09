# Local-window transfer of rough-signature matching

Written proof; not Lean/stock acceptance. This strengthens the typical-shift result to uniformly short windows of offsets, including smooth-step arithmetic progressions. It does not improve the unrestricted worst-case exponent.

## 1. A finite discrepancy bound

Let P be any finite set of primes at most n, let k>=1, and let q=b+c t with b an integer and c a positive integer. For a finite interval I of T consecutive integer parameters t, let F_I be the fraction for which every q+i (1<=i<=k) has a prime divisor in P. Let F_* be the fraction for the same event when t is uniform modulo the product of the primes in P not dividing c. Put W=k sum_{p in P} 1/p. For every positive even integer h with h>=2eW,

    |F_I-F_*| <= 2^k [2^(-h)+(h+1)(nk)^h/T].                   (1)

This estimate is uniform in the magnitude and sign of b, the interval start, and c. Empty products equal one.

Proof: for a subset J of the k indices consider the joint event that every q+i, i in J, avoids all primes in P. For primes dividing c, either the event is impossible (some b+i is divisible by such a prime), or those primes impose no restriction on t. For each remaining prime p the forbidden residues of t are exactly {-c^(-1)(b+i) mod p : i in J}; let nu_p be their number. CRT gives the joint density for any collection U of these forbidden-prime events as prod_{p in U} nu_p/p. On I the same intersection is a union of prod nu_p residue classes modulo prod p, so its probability differs from the CRT density by at most prod nu_p/T, with no dependence on b or c.

Write E_j for the jth elementary symmetric sum of the numbers nu_p/p and L_j for the sum of the corresponding local intersection probabilities. Thus E_0=L_0=1. Bonferroni bounds the joint survival density in the uniform model between the alternating sums through h-1 and h, and gives the same bracket using L_j for the local model. Their uniform-model gap is E_h <= W^h/h! <= (eW/h)^h <= 2^(-h), including when h exceeds the number of primes. For either truncated sum, its discrepancy is at most

    T^(-1) sum_{j=1}^h sum_{|U|=j} prod_{p in U} nu_p
       <= (h+1)(nk)^h/T,

since sum nu_p<=nk. Cross-comparing the two brackets gives the stated bound for each joint survival event. Finally the all-eliminated indicator is the product over i of (1 - indicator of survival of i). Expand this finite product and sum the absolute joint-survival discrepancies over at most 2^k subsets, proving (1). The empty subset and impossible events contribute zero. No independence of survival at distinct indices is assumed.

For n>=2, choose even h>=max(2eW, k+(A+4)log_2 n+4). Taking

    T0 = ceil(2^(k+2) n^(A+3) (h+1)(nk)^h)

makes the right side of (1) <= n^(-A-2), for T>=T0. The standard reciprocal-prime bound sum_{p<=n}1/p=O(log log(3n)) allows h=O(k log log(3n)+(A+1)log n), so for k=(log n)^(2+epsilon) one has log T0=O_{epsilon,A}((log n)^(3+epsilon) log log(3n)).

## 2. Local typical shifts, including arithmetic progressions of offsets

Fix epsilon,A>0, set k=ceil((log n)^(2+epsilon)), and choose alpha strictly between 1/(2+epsilon) and 1/2, with y=floor(k^alpha). Let a=a0+B t for an arbitrary integer a0 and positive integer B having all prime factors <=y (B=1 permitted). Choose t uniformly in ANY interval of H consecutive integers, with

    H >= n(T0+2),

where T0 is as above for P={p:p<=n}, with the error parameter A increased by two if needed. For all sufficiently large n, with probability at least 1-n^(-A), the interval (a,a+nk] admits distinct multiples of all d<=n with exact gcd signatures gcd(x_d,lcm(1,...,n))=d.

For the proof fix d and let g=gcd(B,d), D=d/g. Split t into its residue classes r modulo D. On a nonempty class t=r+D u, the integer u ranges over a consecutive interval of at least floor(H/D)>=T0 parameters, and

    floor((a0+B t)/d)= floor((a0+B r)/d)+(B/g)u.

Thus the candidate multipliers are precisely a length-k block q+1,...,q+k with q=b+c u, c=B/g. Every prime dividing c is <=y. In the uniform CRT model for the free primes, condition also on all free primes <=y. The remaining primes are independent uniform; all fixed small-prime residues can be arbitrary. The bound (4) of TypicalShiftRoughSignatures.md therefore holds uniformly, as does its inverse-polynomial consequence for any fixed exponent. Apply (1) on the u interval and average over the classes r with their actual weights. Each d has probability <= n^(-A-1) of lacking a multiplier coprime to the product of primes <=n, taking sufficiently large n and the stated slack in the discrepancy and full-CRT bounds. A union bound over d proves the claim. If such a multiplier exists, x_d=d(q+i) is in the window, and gcd(x_d,lcm(1,...,n))=d. Distinct d give distinct sites, also for signed offsets.

In particular, the ordinary integer offsets in EVERY interval of length

    exp(O_{epsilon,A}((log n)^(3+epsilon) log log(3n)))

have failure fraction at most n^(-A) at the near-linear width n ceil((log n)^(2+epsilon)). This length is exp(o(n)), far shorter than the full lcm period. The statement is about a fraction of offsets, not a guarantee at every offset. The smooth-step extension bounds exceptional offsets even along arbitrarily large strides with small prime support.

The same proof applies to independently placed true-multiple blocks when each marginal starting multiplier is uniform on a consecutive segment of a y-smooth-step arithmetic progression of at least T0 terms; there is no condition on dependence across rows.

## 3. Scope

The argument uses only finite CRT/Bonferroni discrepancy and the previously written uniform full-period rough-signature estimate. Its local discrepancy is independent of that analytic estimate. A companion exact arithmetic checker tests signed starts, smooth and nonsmooth strides (the finite lemma works for any stride), all joint-survival subsets, CRT class counts, finite interval discrepancy, and quotient progression splitting. The asymptotic lower sieve and concentration inputs remain written, not kernel checked. No claim of a smaller unrestricted polynomial exponent, global arbitrary-phase matching, or prize solution is made.
