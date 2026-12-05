# A half-word determines the modulus and improves almost-all exact geometry to 6.8165 log n

Outside O(N^0.9999) levels in each interval [N,2N], the principal projective and signed marked systoles and the distances to the two antipodal signed translations all exceed **6.8165 log n**. The entire signed and projective integral balls and spheres are exact through radius ⌊3.40825 log n⌋. Moreover every integral matrix of subpolynomial norm is simultaneously protected against every competing word of length at most 6.8165 log n that is different as an integral endpoint. This includes all translation exponents and all words with sublinear rotation count in that cost range. The pure central delay stays two through the protected exponents, allowing one extra step as in density-one-exact-geometry.md.

At nearly every level the bound also protects a polynomial population of explicitly separated compact rational targets. For d=⌊c log n⌋ these yield the following **individual original signed sphere bounds** (and the same cumulative tail lower bounds), with constants independent of the dyadic interval:

| c | Signed sphere population | Number of exceptional n∈[N,2N] |
|---:|---:|---:|
| 6.75 | ≫ n^0.045/log n | O(N^0.990) |
| 6.78 | ≫ n^0.024/log n | O(N^0.992) |
| 6.80 | ≫ n^0.009/log n | O(N^0.990) |

The power savings also give relative density one among primes. At all levels, including the exceptional ones, the exact extremal spectrum and the uniform tail estimates in the preceding work continue to apply. The advance here comes from recovering the modulus from a single geodesic half and a small integer matrix, then certifying the required full integer matrix moment by a 22-dimensional positive polynomial operator.

## Recovering n from a half-word

First suppose an integral word W=P Q reduces to I mod n. Split a shortest marked spelling into two halves of lengths differing by at most one. Change a central sign on a matrix representative when necessary; projective lengths and norms do not change. Define

    B=(Q−P⁻¹)/n,       W=I+n P B.

The determinant-one relation gives tr(PB)=−n det B. For a nonidentity short kernel element at large n, det B≠0: the unipotent alternative has marked length at least n, and the elliptic case cannot occur. Thus **the data (P,B) determine n uniquely**. If ‖Q‖>‖P‖ apply the same construction to the cyclic product QP, also in the principal kernel. We may always enumerate the half with larger norm.

The same identity handles compact rational and small integral targets without an enumeration over all their numerators. Let W M⁻¹=I+(n/q)X with X integral, M=A/q rational unimodular, and H≥1 an upper bound for both q and q‖M‖₂. For a rational congruence W≡A/q with q prime to n this condition is automatic. If P is the larger half set B=(Q adj A−qP⁻¹)/n=P⁻¹X; then

    W M⁻¹=I+(n/q)P B,              n det B=−q tr(PB).

If Q is larger use B=(adj A P−qQ⁻¹)/n, since Q M⁻¹ P=P⁻¹(W M⁻¹)P has the same identity and integral divisibility. The two products have the same trace. In both cases use the larger half V and obtain

    ‖B‖₂ ≤ 2H ‖V‖₂ / n.

For the usual unit-denominator congruence, q(tr(W M⁻¹)−2) is a nonzero multiple of n² in the nonparabolic case, by the determinant identity in rational-targets-and-outer-spheres.md. Thus ‖W‖₂≫n²/H and ‖V‖₂≫n/√H. For the antipodal translation use instead the established q=2 representation at each parity; its norm lower bound is ≫n² with an absolute constant even when 2 divides n. For integral targets w of norm at most H=o(n), a distinct lift cannot give a parabolic relative kernel element: w has marked length O(H), as follows from the positive shear normal form, in which each shear increases the integer sum of matrix entries by at least one. The relative word then has length o(n). For compact nonintegral rational targets with q≤N^θ, θ<1, the earlier fixed-vector displacement bound costs at least n/q−O(1) in the parabolic case, again excluding it. Both signs of projective comparisons are allowed, costing only a constant.

For fixed q,V,B with det B≠0, the modulus is the unique rational number −q tr(VB)/det B, if it is a positive integer in range. No information about the numerator A is needed. For a given V and q there are at most O((H‖V‖/N)⁴) integral matrices B in the allowed norm range: the argument is bounded below by a positive absolute constant using the preceding necessary lower norm. For any t≥4, this is at most

    O_t(N^(−t) H^(2+t/2) ‖V‖^t).

This absorption of the fourth-dimensional count into the same moment matters; using the maximal half norm for every V would weaken the range. The number of possible q is O(H) if unprescribed, or O(1) for bounded denominators. Every short lift of cost ≤c log(2N)+O(1) supplies such a V of cost ≤(c/2)log(2N)+O(1). Precision about the underlying equality is important: if W and a small integral target already agree integrally, they are not a bad pair and the argument does not count them.

## An exact moment for every integral projective word

Let t=21 and b=31789/50=635.78. The checker proves, for every R,

    Σ_(V integral projective, |V|≤R) ‖V‖₂^21 ≪ b^R,    log b<6.45486.

To see this, on polynomials of degree ≤t use the positive operator

    (Tg)(x)=Σ_(k≥1) b^(−k−1) (k+x)^t g(1/(k+x)).

For g(x)=Σ v_i x^i, the coefficient of x^j is Σ_(i≤t−j) v_i binom(t−i,j) S_(t−i−j), with S_d=Σ k^d b^(−k−1). These moments are **exact rational numbers**, including the infinite digit tail. If b=p/q, multiply all S_d by the common denominator p(p−q)^(t+1). The scaled numerator for d=0 is q²(p−q)^t. For d≥1 it is

    p(p−q)^(t−d) Σ_(i=0,…,d−1) E(d,i) q^(i+2) p^(d−1−i),

where E(d,i) are Eulerian numbers. This follows from the ordinary generating function for k^d, or by differentiating the geometric series. The script supplies 22 positive integer coefficients v_i and checks each coefficient of Tg is at most (1−0.000047277)v_j. Thus the sum of T^m g(0) over m≥0 is finite. For a digit word and x=0 the product of multipliers k+x is the top-left continuant, within a factor two of the matrix operator norm. End factors in the projective normal form change the cost by O(1), with bounded multiplicity. Summing over all digit strings therefore gives the asserted ball moment. A positive Taylor lower sum for exp(6.45486) certifies the logarithm comparison without floating point.

## Exceptional exponents and exact spheres

For bounded target height H=N^o(1), the index argument and moment give at most

    O(N^((6.45486/2)c−21+o(1)))

bad moduli. At c=6.8165 this exponent is less than 0.9999 with room for the subpolynomial loss. This also applies simultaneously to any prescribed integral height cutoff H(N)=N^o(1), and to the single rational antipodal target at each parity. If a pair in the radius-⌊3.40825 log n⌋ ball had equal reduction but distinct integral outputs, their difference would have length ≤6.8165 log n. This proves full projective injectivity; distinct integral central signs cannot agree signed modulo n>2. For an integral pure T^k with k≤⌊6.8165 log n⌋−1, projective protection excludes an accidental competitor of length ≤k+1; the signed central statement then follows from integral parity and the two-rotation upper bound.

For H=N^θ and unrestricted compact target denominators up to H the bound becomes O(N^((6.45486/2)c−21+13.5θ)); for integral targets the last coefficient is 12.5θ. The three rows in the table use θ=0.015,0.008,0.003 respectively. **Every** candidate in the rational construction is protected from a short representative on each nonexceptional level, including all nonintegral matrices before the separation filter. The filter in rational-targets-and-outer-spheres.md then gives ≫H³/log H distinct signed points. The exterior-of-balls comparison with the uniform signed vertex expansion transfers the cumulative bound to the individual sphere, since the lower-radius ball already has much larger polynomial size.
