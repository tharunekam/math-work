# A lower bound for growing progression lengths

Let K_k(n) be the least size of a finite set of integers containing a k-term progression of every difference from 1 to n. Put P=π(n)−π(n/2). For each fixed C>0, throughout 4≤k≤n^C,

    K_k(n) ≫_C min{P^(1/2) k^(3/2), P^(2/3) k}.

The implied constant is uniform in n and k within that range. The proof uses the incidence inequalities in Chen and Korsky, Lemma 2.1, before their specialization to a union of size at most the number of common differences.

Let A be a finite progression set and M=kn. Take the representatives of A modulo M in [0,M), and let B be their union with their translate by M. Then |B|≤2|A|. Any progression a+jd in A with d≤n lifts to a progression (a mod M)+jd in B: its diameter is (k−1)d<M.

For each prime p between n/2 and n retain a progression of even length L=2 floor(k/2). Let U be their union and put u=|U|. All points lie in [0,2M). Each positive difference less than 2M is divisible by at most κ≤log(2M)/log(n/2) of these primes, so κ is bounded in terms of C for large n.

Following Chen and Korsky, split each progression by the parity of its index and form the incidence graph from the 2P half-progressions to U. The count T of oriented paths from a half-progression through a point and another half-progression to a different point obeys

    T ≥ (L/2−1)((PL)^2/u−PL).

Their midpoint encoding and the residue class second moment give

    T ≤ √2 κ [P u + κu(u−1)].

Indeed the path encoding has multiplicity bounded by κ, and Cauchy-Schwarz bounds its image by √2 times the sum, over all chosen primes, of the squared residue class counts of U. The diagonal pairs contribute exactly Pu, and each off-diagonal pair contributes for at most κ primes. Both statements precede the simplification u≤P in their proof.

If u≥PL/2, the stated result follows immediately. Otherwise the two estimates yield

    P²L³ ≪ κP u² + κ² u³.

Consequently u is bounded below by a constant multiple of the smaller of (P L³/κ)^(1/2) and (P² L³/κ²)^(1/3). Since u≤2|A|, L is comparable to k and κ is bounded in terms of C, the claim follows. The finitely many remaining small n are covered by adjusting the constant.

For k=ceil(n^η) with any fixed η>0 this gives the lower exponent min(1/2+3η/2,2/3+η) up to logarithmic factors. It gives K_k(n)≫n/log n when k≥C₀(n/log n)^(1/3) for sufficiently large absolute C₀. The growing-length conjecture requires an exponent 1−o(1) for arbitrarily small fixed η.

Source: Kaizhe Chen and Samuel Korsky, *Improved Bounds for Distinct Multiples in Intervals*, Section 2, especially formulas (2), (5), (6) and the first, unsimplified expression in (7). https://arxiv.org/html/2607.26450v2
