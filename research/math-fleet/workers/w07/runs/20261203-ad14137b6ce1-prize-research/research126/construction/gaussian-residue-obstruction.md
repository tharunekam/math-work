# The unused-coordinate obstruction for the Gaussian Boolean cube

Let γ₁,…,γ_d be Gaussian primes above distinct split rational primes, choosing one conjugate in each case. For each Boolean sign word take Z to be the product of the chosen γ_j or conjugates and use the natural vertices |Re Z|, with repetitions removed. Write M=∏ N(γ_j). For nonempty disjoint signed subproducts U,W collectively using all coordinates, the pair from changing precisely the W signs has sum

    |Re(UW)| + |Re(U conjugate(W))|
      = 2 max(|Re U Re W|,|Im U Im W|).

Neither Re nor Im of a nonempty subproduct vanishes: being purely real or imaginary would force equality of its Gaussian prime valuations with its conjugate, inconsistent with one chosen prime in each active direction. For U,W both nonempty, the absolute full real parts are distinct because equality of |a−b| and |a+b| forces ab=0 for a=Re U Re W and b=Im U Im W.

Let p be an odd prime not dividing M. The reductions of r_j=γ_j/conjugate(γ_j) belong to the norm-one group of Z[i]/(p), of order h=p−(−1/p). This follows from the split product F_p×F_p or from the field F_{p²}. If 2^d>h, two distinct subset products of the r_j coincide. Dividing them produces a nonempty signed subword W with W/conjugate(W)≡1, hence p divides the nonzero Im W. Thus the *formal* union of imaginary-factor supports contains every such prime p<2^d−1, on the order of 2^d/d after excluding the d generator primes. This does not establish that these primes occur in the actual natural vertex sums.

More explicitly, for a prime absent from the actual pair-sum support, every such W with nonempty complement obeys

    |Im U Im W| < |Re U Re W|

for every full signed complementary product U: equality also selects a multiple of p. Equivalently, |tan(arg W)| is smaller than every complementary |cot(arg U)|. If, instead, p divides Re W, the reversed comparison holds for every complementary U. In another formulation, whenever full signed products satisfy Z≡Z' modulo p with nonzero real residue, and represent distinct absolute real parts, their archimedean real signs must agree if p is missing. Opposite real residues force the opposite signs. These are necessary conditions only.

When h≤2^d/4 a residue class of full subset products contains at least four distinct Boolean words. Four binary words have a pair at Hamming distance at most 2d/3, since the sum of the six pair distances is at most 4d (each coordinate separates at most four pairs). The resulting W omits at least d/3 coordinates.

## A deterministic angular mesh for balanced small generators

Suppose N(γ_j)≤Y and m distinct complementary coordinates are available. Reduced modulo Gaussian units and conjugation, the angles of their directions may be chosen in [0,π/4]. The angles are distinct and pairwise separated by at least 1/Y: the sine of a positive difference of two angles equals the nonzero absolute integer determinant of the two Gaussian vectors divided by their lengths, whose product is at most Y. Conjugation simply relabels signs. An original unit rotation contributes a fixed rotation modulo π independent of the chosen sign, since its conjugate differs by a sign at most.

When Y/m² is sufficiently small, all possible signed products on these m coordinates have an O(Y/m²) mesh in angle modulo π. One elementary construction is as follows. Order the m angles, choose b=ceil(32πY/m), and divide into consecutive full blocks of size 2b. We may assume 2b≤m/4. In each block pair its jth angle with its (j+b)th, for 1≤j≤b. There are at least 3m/8 pairs. Their differences are ≥b/Y. Their aggregate is ≤bπ/4, since each consecutive angle gap is counted at most b times. At most m/8 of the differences exceed 2π b/m. The remaining at least m/4 pairs therefore give gaps bounded above by 2πb/m and with total at least m b/(4Y)≥8π. Take opposite Gaussian signs in each pair: either signed angle contribution ±gap is available. By successively flipping the retained pairs, one obtains a monotonically increasing list of real angle representatives, covering length greater than π with successive jumps at most 4πb/m. Its image is the claimed mesh modulo π. Coordinates not used for these pairs can be assigned arbitrarily. Here b/m=O(Y/m²) since the existence of m distinct separated angles already gives Y≳m.

In particular if Y=O(d log d) and m≥δd, the missed-prime condition above forces every p|Im W on the other coordinates to have arg(W) within O_δ(log d/d) of a multiple of π, and forces every p|Re W to have angle that close to π/2 modulo π. Just choose a complementary U within the mesh bound of π/2 or 0, respectively. This condition is nonvacuous for p of order a sufficiently small fixed fraction of 2^d, by the four-word collision just proved. A nonzero coordinate divisible by p can still meet this angular restriction. There is no proved lower bound here for the actual size of the prime support of the balanced cube.
