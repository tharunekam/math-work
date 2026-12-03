# A height-uniform bound for bounded multiplicative doubling

**Theorem.** For each fixed K, every sufficiently large set A of n positive integers satisfying |A·A|≤Kn has at least c_K n distinct primes dividing its distinct-pair sums. The constant c_K>0 is independent of the heights of the integers and of their prime supports. The argument is adapted from the elementary multiplicative-box calculation. A set of little-o witnesses for Erdős 126 must therefore have |A·A|/|A| tending to infinity.

## A dense multiplicative rectangle

For d≥1, positive rationals q_1,…,q_d, and integer lengths m_i≥2, put B=∏{0,…,m_i−1}, M=∏m_i, Q(v)=∏q_i^{v_i}. Suppose Q(w)≠1 for every nonzero w with |w_i|≤4m_i. Suppose E⊂B has |E|≥δM and that all C Q(e), e∈E, are positive integers for some fixed positive rational C. We prove that the prime support of the pair sums is at least c_{δ,d}|E| for sufficiently large |E|. Only a single retained anchor is needed after the slicing below.

Freeze all axes with m_i<2/δ by taking a densest slice. Taking a densest slice successively preserves density at least δ and retains at least (δ/2)^d |E| points. Absorb the frozen coefficients into C. If all axes are frozen then the original size was bounded in terms of δ,d. Relabel the remaining dimensions. Thus every m_i≥2/δ. Let h(x)=log max(a,b) for x=a/b>0 reduced, and write L=∑m_i h(q_i). Define N_±(v) as a+b or |a−b| respectively when Q(v)=a/b reduced.

Fix e_0∈E. Choose i maximizing m_i h(q_i). For any fiber of B in the i-th direction let r be its number of E-points. Pair the smallest selected coordinate with the largest, the next smallest with the next largest, and so on. The sum of the coordinate separations is at least floor(r²/4). The elementary height inequalities h(x/y)≤h(x)+h(y) and h(x^j)=|j|h(x) show that

    ∑_{e in the fiber} h(Q(e−e_0)) ≥ floor(r²/4) h(q_i).

There are M/m_i fibers. By Cauchy–Schwarz, ∑r²≥δ² M m_i, and ∑floor(r²/4)≥(δ² M m_i−M/m_i)/4≥(3/16)δ² M m_i. Since the anchor contributes height zero,

    ∑_{e∈E, e≠e_0} log N_+(e−e_0) ≥ (3δ²/(16d)) M L.

All primes dividing these primitive numerators support genuine pair sums. If C Q(e)/[C Q(e_0)]=a/b reduced and both points are integers, then b divides C Q(e_0), and their integer sum is a multiple of a+b.

## Congruence counting at each scale

Let S be the set of primes appearing in this last product, k=|S|≥1, and define ||v||=max_i |v_i|/m_i and V(t)=∏(1+t m_i). For each p^a, let λ be the minimum positive length of a nonzero w with Q(w) a p-adic unit congruent to 1 mod p^a. Set λ=∞ if that set is empty. A contributing nonzero v=e−e_0 satisfies Q(v)≡−1 mod p^a and hence 2v is a nonzero relation, so λ≤2. The congruence −1 here and below is a congruence of p-adic units, including when some generators themselves have nonzero p-adic valuation. All contributing v at a fixed p^a lie in a single coset of the relation subgroup.

For 0<t≤4 let W(t)=∑_{p∈S,a≥1: λ≤t} log p. The hypothesis on Q excludes genuine rational identities at these scales. Each counted power divides one of the nonzero integers N_−(w) for 0<||w||≤t. Their logarithms are at most tL. For each prime use its largest qualifying power, since the qualifying exponents form an initial segment. There are O_d(V(t)) possible w. Summing first over primes or alternatively bounding the product of maximal prime powers by the product of all these N_− proves

    W(t) ≪_d L t min(k,V(t)).

For t<λ≤2t with t≤2, partition each coordinate interval of the translated B into blocks of length max(1,floor(t m_i)). Two exponents in the same product block have distance strictly less than or equal to t, so at most one belongs to the contributing coset. The number of blocks is O_d(M/V(t)): coordinatewise, the ceiling of m_i/max(1,floor(t m_i)) is O(m_i/(1+t m_i)), also for 1≤t≤2. Thus the contribution to the logarithmic mass from this dyadic band is at most

    O_d(M/V(t)) W(2t) ≪_d ML t min(1,k/V(t)),

using V(2t)≤2^d V(t). Sum over t=1,1/2,1/4,…, which cover all finite contributing λ≤2. Since V(t)≥Mt^d, put x=k/M. If x≤1, the resulting multiplier on ML is at most

    C_d ∑_{t=1,1/2,…} t min(1, x t^{−d}).

For d≥2 this is O_d(x^{1/d}); for d=1 it is O(x(1+log(1/x))). In either case it tends to zero as x tends to zero. Comparing with the positive lower bound (3δ²/(16d))ML forces x≥c_{δ,d}. The case x>1 is immediate. This proves the dense-rectangle assertion.

## Freiman's theorem and short relations

The multiplicative group of positive rationals is torsion-free abelian. Freiman's theorem for such groups gives a proper multiplicative generalized arithmetic progression of dimension at most d(K), volume at most F(K)n, containing A whenever |A·A|≤Kn. For the arbitrary-abelian-group form see Ben Green and Imre Z. Ruzsa, “Freiman's theorem in an arbitrary abelian group,” J. Lond. Math. Soc. 75 (2007), 163–175, https://doi.org/10.1112/JLMS/JDL021. The finite subgroup in a coset progression is trivial in this group.

Translate the parametrization to a box with coordinates [0,N_i−1]. Properness says Q(w)≠1 for all nonzero differences with |w_i|≤N_i−1. Split axes with N_i≥16 into eight consecutive intervals of nearly equal lengths. The longest such interval has length m_i≤ceil(N_i/8), so 4m_i≤N_i−1. Freeze shorter axes by splitting into singletons. This partitions the progression into at most 16^{d(K)} boxes. One piece contains at least n/16^{d(K)} of the points; its density is at least 1/(16^{d(K)}F(K)), since its volume is at most F(K)n. Its unfrozen axes meet the short-relation hypothesis. Apply the dense-rectangle conclusion, and use that every support prime for those points occurs in A. This proves the theorem.

The theorem does not settle the variant in which the multiplicative doubling is unrestricted.
