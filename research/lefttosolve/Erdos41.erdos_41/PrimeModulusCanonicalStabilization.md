# Prime moduli, rooted cubic prices, and stabilization of the canonical sequence

Let A=(a₁,a₂,…) be an increasing B₃ sequence with aᵢ≤D i³. All triple sums allow repeats and ignore the order of their terms. Let P be a normalized m-site B₃ prefix, m≥2, with maximum M and price c_P=max pᵢ/i³. There is an absolute constant C and an infinite B₃ extension of P whose cubic price is at most

    3c_P + C(D+1)m³ log(2M+2).

Only m deletions from A are needed before taking a single positive affine image of the surviving source. The multiplier is O(m³ log(2M+2)). The error from a bounded number of deletions is absorbed by the m old ranks, so the estimate holds from the first rank onwards. The explicit modulus selection below works for every finite P without a distribution hypothesis.

## Selecting a prime

Let S be the unordered pair-sum set of P, repetitions allowed. B₃ implies B₂ by padding with zero, hence H=|S|=m(m+1)/2. For each prime p define C_p as the number of unordered pairs of distinct elements of S with equal residues modulo p. Let L=H(m+1)+2, and write θ(N)=Σ_{p≤N}log p. Every even integer N satisfying

    θ(N)>L log L+C(m,2)log(2M+2)+C(H,2)log(2M+2)/(m+1)

contains a prime p≤N with all three properties

- p>L,
- the old sites have distinct residues modulo p,
- C_p≤m.

Indeed primes below or equal to L contribute at most L log L. Summing log p over primes dividing each nonzero old site difference costs at most log(2M+2) per difference. Finally Σ_p C_p log p≤C(H,2)log(2M+2) by factoring the nonzero pair-sum differences. Primes with C_p≥m+1 consume at most the final displayed budget.

The right side is O(m³ log(2M+2)), since M≥m−1. An elementary estimate θ(N)≥N log 2−log(N+1)−√N log N suffices for even N. To prove it note that C(N,N/2)≥2^N/(N+1). The exponent of a prime in that binomial coefficient is a sum of terms 0 or 1 over its powers ≤N by the factorial valuation formula. Consequently log C(N,N/2)≤Σ_{p^j≤N}log p. Powers with j≥2 contribute at most √N log N, since for each prime ≤√N all its powers combined contribute at most log N. Thus an absolute constant times the displayed budget plus an absolute constant is large enough. This supplies the asserted modulus estimate with an elementary proof.

## Removing the precise collision targets

Choose a residue s modulo p avoiding the two sets S−P and (1/2)S. At most Hm+H residues are excluded, p is odd, and p>L. The first set contains all old residues. Choose r in (3M,3M+p] congruent to s modulo p.

For each distinct positive number (v−w)/p with v,w∈S and p dividing v−w, delete one endpoint if that number is a difference of two terms of A. There are at most C_p≤m such numbers. A prescribed positive difference occurs at most once in A by B₂. Let T be the remaining source. The graft

    P ∪ {r+p t : t∈T}

is B₃. Zero tail entries on one side force zero tail entries on the other because r>3M. For two nonzero tail counts modulo p, counts 1 and 2 would give s∈S−P; counts 1 and 3 would give 2s∈S; counts 2 and 3 would give s∈P. Thus the tail counts agree. Three tail entries on both sides reduce to B₃ in T. Two on each side force equality of the old residues and hence of the old sites, then equality of the two tail entries as a multiset by B₂. One on each side forces equality of both tail entries, since unequal tail entries would realize one of the deleted differences. The old pairs then agree by B₂.

Write tᵢ for the ith surviving term. At most m preceding deletions give tᵢ≤a_(i+m)≤D(i+m)³. At its new rank m+i the graft therefore has price at most pD+(3M+p)/(m+1)³≤p(D+1)+3c_P, as claimed. All estimates apply directly to finite sources when the required indices exist.

## Dependence of the canonical cubic path on the cap

Write g₁=0,g₂,… for the ordinary greedy B₃ sequence, inserting each time the least fresh admissible nonnegative site. This gives the lexicographically least unconstrained increasing B₃ enumeration. Indeed at every step earlier skipped sites are still excluded, and the greedy choice is the smallest remaining valid next coordinate.

Assume any D-cubic infinite B₃ source exists. At an upper coefficient E let a^(E) be the lexicographically least eligible infinite E-cubic row. For every positive m the prime construction extends P=(g₁,…,g_m) to an infinite row of price at most

    E_m=3c_P+C(D+1)m³ log(2g_m+2).

Every E≥E_m thus has a^(E)_i=g_i for 1≤i≤m. One induction proves equality: the graft supplies an admissible infinite continuation through the greedy choice, while no smaller next site is admissible even without a deadline. The fixed D is an existence hypothesis; there is no assertion here that such a source exists.

The [sharp nonnegative saturation polynomial](SharpNormalizedSaturationPolynomial.md) gives g_i=O(i⁵), hence c_P=O(m²) and log(2g_m+2)=O(log(2m)). Therefore for all sufficiently large E, the canonical E-cubic path agrees exactly with ordinary greedy for at least c_D(E/log E)^(1/3) ranks, with c_D>0 depending only on D. If greedy itself has unbounded cubic price, the least cap for extending its first m sites increases without bound, while remaining O_D(m³ log(2m)). If those prefix thresholds are bounded instead, greedy itself is a cubic counterexample, since every initial price is then bounded by the same coefficient.

For comparison, the already established direct radix graft with r=3g_m+1 and multiplier 9g_m+4 gives an elementary sufficient cap E=r+(9g_m+4)D, of order O_D(m⁵). The sharper prime estimate above is a separate argument involving deletion targets. This extends finite-horizon stabilization at a fixed deadline to variation in the global cap.
