# Every positive solution of the five-term product ratio 3/2 has x below 10¹¹

Let F(X)=X(X²−1)(X²−4). Every integer solution 2F(y)=3F(x) with y>x≥3 satisfies x<10¹¹. This statement includes overlapping blocks and requires no LCM hypothesis. Finite enumeration within this bound is a separate calculation. The all-length LCM conjecture remains open.

## Signed point, integral basis and two periods

For x≥100, set t=y/x, α=(3/2)^(1/5), and z=5(2t³−3)−8(2t−3)/x². The signed candidate P=(t,z) and the pole Pα=(α,5(2α³−3)) lie on the negative sheet of

    C: z²=36t⁶+96t⁵−300t³+96t+81=:D(t).

Let J=Jac(C), D_P=[P−O+] and Dα=[Pα−O+], where O+ has z/t³→6. In the tangent coordinates dual to dt/z,t dt/z, the short real Abel integral v from Pα to P has 0<|v₁|<2/x² and |v₂|<3/x². The complete integral basis G₁,…,G₅ consists of the divisor classes of (−1,15),(1,3),(−2,39),(2,57),O− minus O+. Write D_P=Σn_i G_i. The arithmetic certificate gives the 2Θ bounds

    hhat(D_P)≤3 log x+log 1200+9,  λmin(Gram)>1/50,
    hhat(2G_i)<15,  hhat(2Dα)<26.

The six fixed doubled Abel logarithms u_i represent 2G₁,…,2G₅,2Dα. Let P_mat contain the two primitive real periods as columns. The vectors have the relation

    2v=Σ n_i u_i−u₆+P_mat m,   m∈Z².

For all eight vectors, the maximum coordinate magnitude is <9/10 and the squared polarized norm is <18. The 2Θ tangent metric satisfies M<18I, and ||P_mat⁻¹||∞<2. Put X=log x and let β=(n₁,…,n₅,−1,m₁,m₂). The Gram bound gives ||n||₂²≤50(3X+log1200+9)<900(1+X). Applying the inverse period matrix to the displayed identity and bounding Σ|n_i| by (9/4)||n||₂ yields ||β||∞<128 sqrt(1+X). The full basis, signed trace and height comparisons are in ../../general/ratio32-arch/ARITHMETIC_INPUTS.md. The primitive periods, sheet signs and directed enclosures are in ../../c/ratio32-real-periods/REAL_PERIODS.md.

## Effective initial height

A Cauchy bound gives |t_j|≤1+300/36<10 for all six branch values. The scaled r_j=36t_j are algebraic integers because 36⁵ D(T/36) is monic and integral. Every difference has absolute value <720 at every complex embedding. The projective coordinates given by the eighth powers of the nonzero even theta constants, up to a common multiple and roots of unity, are products of twelve differences for partitions into two triples by the classical Thomae formula. The level-two Euclidean theta height thus satisfies 0≤hΘ≤(12/8)log720+log4<12. Finite places make no positive contribution to these chosen integral coordinates. Pazuki Corollary 1.3(1) now gives |hΘ−h_F/2|≤96 log16 log(max(hΘ,1)+2), whence |h_F|<2000. The Faltings height here uses the same differential metric as in Gaudron. The polarized height in his notation adds one half log h⁰(J,2Θ)=log2.

Apply Gaudron (2006), Theorem 3.1 and equation (14), to J⁸ over Q(α), D=5, g=16, quotient codimension t=2, and all g_i=2. The endpoint tuple is (2G₁,…,2G₅,2Dα,0,0). The coefficient homomorphism φ from the row β is split by its sixth coefficient −1. Set W₀=Lie(ker φ), let λ be the map to the tangent quotient and W its graph in the product with the two-dimensional vector group. The image of the fixed algebraic endpoint under φ is 2(D_P−Dα), which is nontorsion. Indeed Tr(Dα)=−G₁−G₂−G₃+G₄+3G₅ is not in 5J(Q), and rational torsion is zero. For any connected algebraic subgroup of the vector group times J⁸, write it as V×B. This follows from the absence of nonzero homomorphisms between vector groups and abelian varieties, also after quotienting by their intersections with the subgroup. By geometric simplicity of J the image φ(B) is either J or zero. When V+λ(Lie B) is proper, necessarily φ(B)=0, so no nonzero multiple of the fixed endpoint is in the subgroup. This proves hypothesis (1), with y=1, without a density assumption on the eight endpoint components.

After semistable extension, the split integral homomorphism identifies the quotient tangent lattice with Lie J. At infinite places its metric is the metric of J divided by ||β||₂. Therefore Gaudron's quotient height is h_check(W₀)=−h_F(J)+log(π/2)+2 log||β||₂. The distance from the chosen logarithm to the graph is ||2v||_M/(sqrt(2)||β||₂)<32/x². Use H=0, e=exp(1), and all log a_i=40. This dominates the fixed canonical heights and e²||u_i||²/D. His integer a in (9) is <11000, and (8) permits log b=5(2020+log(1+X)) since ||β||₂²<8·128²(1+X) and the additive point is zero. Formula (14) has c₈=180²¹⁰⁶ and gives

    2X ≤ log32 + K(22000+5 log(1+X)),
    K = 180^2106·105·(1+5·11000·40)^8 < 10^4803.

The concave tangent bound log(1+X)≤log B+(1+X)/B−1 with B=5·10^4803 yields X<10^4808. Thus all eight coefficients have magnitude <10^2407. The arithmetic inequalities in these estimates, including the theta and logarithm comparisons, are checked using rationals in cutoff.py.

[Gaudron, §§3.1–3.3, (8), (9), (14) and §4.3 (23)](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf). [Pazuki, Corollary 1.3 and §§2.2–2.3](https://pazuki.perso.math.cnrs.fr/index_fichiers/Theta%20Height%20and%20Faltings%20Height%20BSMF2012.pdf). [Kopeliovich and Zemel, classical hyperelliptic Thomae formula](https://www.ams.org/tran/2019-372-10/S0002-9947-2019-07764-4/S0002-9947-2019-07764-4.pdf).

## Two eight-dimensional lattice certificates

For a chosen Q=2^q, let C have eight rows consisting of an identity block followed by the two rounded coordinates of Q times the corresponding real logarithms or periods, in the precise order above. Checking both endpoints in each of the sixteen real intervals bounds each rounding error by one. Given ||β||∞≤B, if x²≥6Q/B then the two final coordinates in βC have magnitude at most 8B+6Q/x²≤9B. Its total squared length is at most 170B²<(14B)². Its identity coordinates include −1. A lower bound on the nonzero length exceeding 14B therefore forces x²<6Q/B.

The verifier checks the determinant of each saved integral change of basis is ±1, then forms the Gram matrix of the transformed basis and computes all leading determinants Δ_j. The square of the shortest nonzero length is at least the minimum of the eight rational ratios Δ_j/Δ_(j−1): project off the vectors before the final nonzero integer coefficient. The proof uses the exact integer active basis and does not require the basis to satisfy any floating-point reduction condition.

For the 18,000-decimal intervals use Q=2^48000, B=10^2500. The verified lower bound is 2^12000 and gives x<10^5976. Enlarge temporarily to x<10^5980. The previous height bound now gives ||n||₂<1500 and the period matrix inequality gives ||m||∞<10000. For the independently computed 512-decimal intervals use Q=2^80 and B=10^4. The verified lower bound is 2^19. Consequently x<10¹¹. Values x<100 already satisfy the final bound, including the known overlap.

Run python3 replay.py in this directory and compare with replay.json. It checks all sixteen interval inclusions, both basis transformations and every exact Gram bound, the Gaudron constants and the coefficient bounds between stages. The replay needs only Python's standard library. PARI/GP 2.17.2 qflll was used to discover the two saved basis changes. The associated inputs are frozen in ../../general/ratio32-arch and ../../c/ratio32-real-periods.
