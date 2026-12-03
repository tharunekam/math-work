# Prime divisors of pair sums on a multiplicative box

**Theorem.** Fix an integer d≥2. There is a constant c_d>0 such that, for every set of d multiplicatively independent positive rationals q_1,…,q_d and every integer m≥2, the union of prime factors of the reduced numerators of

    1 + q_1^{v_1} ··· q_d^{v_d},  v in {0,…,m−1}^d,  v≠0,

contains at least c_d m^d primes. Consequently, for any common rational scaling that converts the corresponding m^d box into positive integers, the union of prime factors of distinct-pair sums has size at least c_d times the number of elements. The constant is uniform even when the rational generators and the scaling vary with m. The conclusion uses only sums involving the corner with exponent zero.

**Notation.** Write Q(v)=∏ q_i^{v_i} and h(x)=log max(a,b) for a positive rational x=a/b in lowest terms. The height satisfies h(xy)≤h(x)+h(y), h(1/x)=h(x), and h(x^j)=|j|h(x). Let L=∑h(q_i), which is positive. Write N_+(v)=a+b and N_−(v)=|a−b| for Q(v)=a/b in lowest terms. In particular, N_+(v) is already coprime to b. For nonzero v, multiplicative independence gives N_−(v)>0, and

    log N_−(v) ≤ h(Q(v)) ≤ ||v||_∞ L.

**Logarithmic mass.** Let B={0,…,m−1}^d and choose i with h(q_i)≥L/d. Put t=floor(m/2). For each fixed choice of the other coordinates, pair the i-th coordinate j with j+t, for 0≤j<t. These pairs are disjoint. For each such pair v,w, the height inequality gives

    h(Q(v))+h(Q(w)) ≥ h(Q(w)/Q(v)) = t h(q_i).

Summing over all such pairs and using h(Q(0))=0 shows

    ∑_{v∈B, v≠0} log N_+(v) ≥ m^{d−1} t² h(q_i) ≥ (1/(9d)) m^{d+1} L.

**Local spacing.** For a prime power p^a define the subgroup of integer vectors

    K(p^a) = {w in ℤ^d: Q(w) is a p-adic unit congruent to 1 mod p^a}.

This is meaningful even for primes dividing a numerator or denominator of a generator. If K(p^a) contains a nonzero vector, set λ(p^a) to its smallest positive ℓ∞ length; otherwise set λ=∞. If p^a divides N_+(v), then Q(v) is a p-adic unit congruent to −1. All such v form a subset of a single K(p^a)-coset. A nonzero contributing v provides 2v∈K(p^a), and thus λ≤2m. Two distinct contributing exponent vectors are separated in ℓ∞ distance by at least λ. Partition each coordinate range of B into blocks of λ consecutive integers. Each product block contains at most one contributing exponent, giving at most

    ceil(m/λ)^d ≤ (3m/λ)^d

such exponents when λ≤2m.

**A bound for the weighted number of short relations.** Let S be the union of the primes under study and k=|S|≥1. For T≥1 set

    W(T)=∑_{p∈S, a≥1: λ(p^a)≤T} log p.

The condition λ≤T is nested as a decreases for each fixed p, and whenever it holds some nonzero w with ||w||∞≤T satisfies p^a|N_−(w). Consequently if A_p is the maximal such a (zero when none exist), then A_p log p≤TL. Summing over S gives W(T)≤kTL. Also, the product of p^{A_p} for p∈S divides ∏_{0<||w||∞≤T}N_−(w). There are at most (3T)^d factors and each has logarithm at most TL. Hence

    W(T) ≤ 3^d L min(T^{d+1}, kT).

By dyadically grouping λ in [2^j,2^{j+1}) the sum of log(p)/λ(p^a)^d over all qualifying (p,a) is thus at most

    C_d L ∑_{j≥0} min(2^j, k 2^{−(d−1)j}) ≤ C'_d L k^{1/d}.

The final bound follows by splitting at 2^j≈k^{1/d}; the upper tail is geometric since d≥2.

**Conclusion.** Factor each N_+(v) into prime powers, and count its contribution to the logarithmic mass using the local spacing estimate. The total mass is at most

    3^d m^d ∑_{p∈S, a≥1, λ finite} log(p)/λ(p^a)^d ≤ C''_d m^d L k^{1/d}.

Comparing with the mass lower bound gives k≥c_d m^d. If the integer box is scaled by C>0, then the corner is the integer C and the vertex with Q(v)=a/b is the integer Ca/b, which requires b|C. Their sum is (C/b)(a+b) and retains every prime dividing N_+(v).

For instance, the sets {2^i 3^j:0≤i,j<m} have m² distinct elements and primitive pair heights exponential in m. The theorem excludes this superpolynomial-height construction and every full box of any other fixed rank. It establishes no comparable bound for an arbitrary set of integers or for unbounded d.
