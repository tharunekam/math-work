# A height-uniform obstruction for bounded additive doubling

**Theorem.** For every fixed K there are c_K>0 and n_K such that an n-element set A of positive integers satisfying |A+A|≤Kn, n≥n_K, has at least c_K n/log n distinct primes dividing its distinct-pair sums. A sequence attaining the little-o bound in Erdős problem 126 therefore requires |A+A|/|A|→∞. The theorem uses the polynomial-height bound in the construction investigation to handle one case.

## Reduction to an integer affine form

Apply the torsion-free form of Green and Ruzsa's Freiman theorem to obtain a proper integer generalized arithmetic progression, of dimension at most d(K) and volume at most F(K)n, containing A. See “Freiman's theorem in an arbitrary abelian group,” J. Lond. Math. Soc. 75 (2007), 163–175, https://doi.org/10.1112/JLMS/JDL021. A proper box with coefficients u_i and sides N_i has no nonzero integer relation ∑u_i w_i=0 with |w_i|≤N_i−1.

Subdivide each axis with N_i≥16 into eight nearly equal intervals, and split the shorter axes into singletons. Some piece contains at least 16^{-d(K)}n points and has density at least δ=1/(16^{d(K)}F(K)); every remaining side m_i satisfies 4m_i≤N_i−1. Freeze all axes shorter than a sufficiently large constant B_0 depending only on δ and d(K) by taking a densest slice. This preserves density at least δ and loses at most B_0^{d(K)} in cardinality. Absorb fixed coordinates into the origin of the affine progression. Denote the remaining box by B=∏[0,m_i−1]∩ℤ^d, M=∏m_i, with m_min≥B_0. Denote the index set retained from A by E, |E|≥δM. The implicit constants below depend only on the dimension unless otherwise indicated. For large n there is at least one remaining axis and M is comparable to n up to constants depending only on K.

Write the integer at index e as A_e=C+∑u_i e_i. Choose an arbitrary anchor e_0∈E. Divide the star-sum form A_e+A_{e_0} by the positive common divisor g=gcd(C+A_{e_0},u_1,…,u_d). Write the resulting affine form as F(e)=b+∑v_i e_i, where b and the v_i have gcd 1. The linear part has no nonzero relation in the box |w_i|≤4m_i. Put Z=max_{e∈B}|F(e)|, H=log(2+Z). The actual values at E are positive.

If H≤C_{δ,d} log M for a fixed sufficiently large constant to be chosen below, every retained integer 2A_e/g is a positive integer: g divides the value at the anchor 2A_{e_0} and divides all star sums. Moreover 2A_e/g≤2Z, so the maximal primitive pair sum of the retained points is at most 4Z. The polynomial-height theorem from ../construction/NONLINEAR.md gives ≫_{δ,d} M/log M supporting primes. Their primitive sums divide the original pair sums, so the same bound holds for A.

Suppose now that H≥C_{δ,d} log M. We show that the primes dividing F(e), e∈E excluding the anchor, already number ≫_{δ,d}M.

## Size of the product

Let Δ=∑(m_i−1)|v_i| be the full range of F on the box. If Δ≤Z/2, then every |F(e)|≥Z/2. Otherwise one axis has (m_j−1)|v_j|≥Z/(2d). Along such a coordinate line the number of points with |F|≤η Z is at most 1+2η Z/|v_j|≤1+4dη m_j. Thus for η=δ/(32d), B_0≥8/δ, there are at most δM/4 points of the whole box in this small range. In either case, for large M and H, at least δM/2 of the retained points outside the anchor give a positive log F(e)≥H/2. Consequently

    ∑_{e∈E, e≠e_0} log F(e) ≥ δ M H/4.

Every |v_i|m_i≤4Z, by comparing endpoints along an i-fiber. Thus for all nonzero w with |w_i|≤4 m_i, the nonzero integer ∑v_i w_i has log absolute value ≤H+O_d(1).

## Prime-power counting

Let S be the union of prime divisors of these retained positive values and k=|S|. Each contributing power p^a has a log p≤H. For p∈S some coefficient v_i is a p-adic unit: if all v_i were divisible by p, primitive normalization would give p∤b and p could not divide F.

We use the elementary estimate

    ∑_{p^a≤Y} (log p)/p^a ≪ log(2Y).

For example, for p^a≤Y one has floor(Y/p^a)≥Y/(2p^a); summing log p times floor(Y/p^a) gives log(floor(Y)!)≤Y log Y, using an integer Y or rounding upward.

Choose coordinate 1 of longest side. First consider all contributing levels p^a|v_1. Their total weight ∑log p is at most log |v_1|≤H+O(1). Counting along a coordinate j with p∤v_j gives at most M/p^a+M/m_j solutions. The M/p^a terms with p^a≤M cost O(M log M) in total; those with p^a>M cost O(H+1). The rounding terms cost at most M(H+O(1))/m_min. Hence these levels contribute at most

    O(M log M + H) + M(H+O(1))/m_min.

For each remaining contributing level define ||w||=max |w_i|/m_i and let λ be the minimum positive length of a nonzero vector in the kernel of ∑v_i w_i modulo p^a. Vectors in B with F(e)≡0 mod p^a belong to one kernel coset. If λ>1 there is at most one such point. All such levels together contribute at most kH to the logarithmic mass.

For 0<T≤2 let W(T) be the sum of log p over powers with λ≤T and p∈S, counting all depths even if they do not contribute to F. These depths are nested for each p. Whenever included, p^a divides the nonzero integer ∑v_i w_i at some 0<||w||≤T. Thus the maximum exponent for each p contributes at most H+O_d(1) to a log p. The product of maximal powers divides the product of all O_d(V(T)) such nonzero linear forms, where V(T)=∏(1+T m_i). Hence

    W(T) ≪_d H min(k,V(T)).

## Full-rank and lower-rank fibers

For λ≤1 take the dyadic band t<λ≤2t with t=1/2,1/4,…. Let I={i:2t m_i≥1}; it contains the longest axis since λ≥1/m_1. Freeze the coordinates outside I temporarily, without removing any points. Put r=|I|, M_I=∏_{i∈I}m_i, h=min_{i∈I}v_p(v_i). Because powers dividing v_1 were already accounted for, a>h. In a fixed fiber, provided solutions exist, they form points in a translated integer lattice of index q=p^{a−h} in ℤ^I. This follows by division by p^h from the congruence, since one remaining coefficient is then a unit mod p.

Suppose the differences of the solution points in this fiber span ℝ^I. Choose r independent differences from the box and let L' be their lattice, of determinant D. Then q divides D, and D≤r! M_I by the determinant expansion. For each of the D/q cosets of L' in the solution lattice, translate a fundamental parallelepiped of L' to each point of that coset inside B_I. The interiors are disjoint, each parallelepiped has volume D, and all fit in an axis-aligned box of volume O_r(M_I), because the chosen difference vectors have i-th coordinates of magnitude <m_i. Thus a full-rank fiber has at most O_r(M_I/q) solutions. Across all short-coordinate choices it contributes at most O_d(M/q) for this depth, and only if q≤r! M_I. For each possible I the shift h of the exponent depends only on p. There are at most d possible I as t varies. Thus all full-rank contributions together are bounded by

    O_d(M) ∑_{I} ∑_{p^j≤d! M, j≥1} (log p)/p^j ≪_d M log(2M).

Now suppose the differences in the fixed fiber have deficient rank. If the fiber is nonempty its solutions lie in an affine hyperplane with a real nonzero normal z in ℝ^I. Choose j maximizing |z_j|m_j. For two points, the scaled difference in coordinate j is bounded by the sum of the other scaled coordinate differences, by the hyperplane equation. Hence projection away from j makes distinct solutions remain separated in the scaled sup norm by at least t/r when r≥2. Partitioning each remaining axis into blocks of max(1,floor(t m_i/r)) consecutive integers gives at most

    O_d( ∏_{i∈I, i≠j} m_i/(1+t m_i) )
    = O_d( M_I (t+1/m_j) / ∏_{i∈I}(1+t m_i) )
    = O_d( t M_I / ∏_{i∈I}(1+t m_i) )

solutions. The last step uses 1/m_j≤2t. For r=1 a deficient fiber has at most one point and the same estimate follows from t m_j≥1/2. Multiplying by the number of fibers and using 1+t m_i<3/2 off I bounds the aggregate from deficient fibers by O_d(Mt/V(t)) at this depth. This is uniform in direction and in the choice of fiber.

Multiply by the prime weights using W(2t). Since V(2t)≤2^d V(t) and V(t)≥M t^d, all deficient fibers together over all depths contribute at most

    C_d M H ∑_{t=1/2,1/4,…} t min(1, k/(M t^d)).

Write x=k/M. For x≤1 the series is O_d(x^{1/d}) in dimensions ≥2 and O(x(1+log(1/x))) in dimension 1. In particular it tends to zero uniformly as x→0 for fixed d.

Combining the depth estimates, divide the mass bound by M H. With Φ_d(x) denoting the last series bound, this yields

    δ/4 ≤ O_d(log(2M)/H + 1/M) + (1+O(1/H))/m_min + x + O_d(Φ_d(x)).

Take the slicing threshold B_0 and the constant C_{δ,d} in the high-height case sufficiently large, and then M sufficiently large, to absorb the first two terms into δ/8. It follows that x≥c_{δ,d}>0, proving the high-height case and the theorem.

The conclusion concerns bounded additive doubling. It does not settle the original unrestricted problem.
