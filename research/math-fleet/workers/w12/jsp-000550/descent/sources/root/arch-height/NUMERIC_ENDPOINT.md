# A numerical unconditional height bound for the coefficient-two equation

Write F(x)=x(x²−1)(x²−4). Every integer solution of F(y)=2F(x) with y>x≥100 satisfies **log x < 10^3725**. The seven coefficients in the Abel logarithm relation have absolute value <10^1866. This is a height bound; further computation is required to reduce it to the previously exhausted range. The result concerns coefficient two of the five-term reduction of Erdős 677, not arbitrary interval lengths.

## Heights of the curve and point

Use the smooth curve C: z²=D(t)=9t⁶+32t⁵−100t³+32t+36, its Jacobian J, and the line bundle L=2Θ giving the Kummer map. The full integral basis G1,...,G4, zero rational torsion, and the signed degree-five pole D_a are as in the checkpoint 22 transcript and the exact arithmetic packet. All hatted heights below are for 2Θ. The upper discrepancy between canonical and Kummer height is <7 everywhere, including over number fields, by the four exactly interpolated and rank-certified Kummer duplication quartics. The finite calculations give a least rational bound 1/20 on the smallest eigenvalue of the canonical height matrix (strictly above 1/20), hhat(2G_i)<14, and hhat(2D_a)<24.

We give an explicit absolute stable Faltings height bound compatible with Gaudron. Let t_i be the six branch values; r_i=9t_i are algebraic integers, roots of the monic polynomial 9⁵D(T/9). The Cauchy root bound gives |t_i|≤1+100/9<13 at every embedding. Thus |r_i−r_j|<234 at every infinite place. The branch differences are integral at every finite place. The classical hyperelliptic Thomae formula gives, in projective coordinates, the eighth powers of the ten nonzero even theta constants as the products of twelve differences (six squared differences) arising from partitions into two triples. Permutations or unit complex phases that occur under a change of theta marking can be taken to be roots of unity and do not affect this bound. Replacing every t_i by 9t_i introduces the same scalar in every coordinate. The six odd theta constants vanish. The projective height with sup norms of the eighth powers is therefore ≤12 log 234; there is no division by a possibly small discriminant. By homogeneity of sup height and by comparison of sup and Euclidean norms in 16 coordinates, the Euclidean theta height at level r=2 satisfies

    0 ≤ h_Θ(J) ≤ (12/8) log 234 + log 4 < 10.

For the identification of the coordinates see Pazuki, sections 2.3.4–2.3.5 (the level-2 characteristics); the norm at infinity is Euclidean. The choice of symmetric representative can be made after algebraic extension: this height and the stable Faltings height depend on the geometrically polarized variety. Pazuki, Corollary 1.3(1), bounds |h_Θ(J)−h_F(J)/2| by 96 log(16)·log(max(h_Θ(J),1)+2)<720. Thus |h_F(J)|<1500. The two papers use the same metric on top differentials: compare Pazuki §2.2 with Gaudron §4.3.3, both squared norms i^(g²)/(2π)^g times the integral of s wedge its conjugate. The height in Gaudron §3.1 is the maximum of h_F(J)+(1/2)log h⁰(J,L) over the seven factors; h⁰(J,L)=4.

Primary references:

- [F. Pazuki, Theta height and Faltings height, Corollary 1.3 and §2](https://pazuki.perso.math.cnrs.fr/index_fichiers/Theta%20Height%20and%20Faltings%20Height%20BSMF2012.pdf).
- [Y. Kopeliovich and S. Zemel, Thomae formula for Abelian covers, classical formula in the introduction](https://www.ams.org/tran/2019-372-10/S0002-9947-2019-07764-4/S0002-9947-2019-07764-4.pdf).
- [É. Gaudron, Formes linéaires de logarithmes effectives sur les variétés abéliennes, §§3–4, formulas (8), (9), (14), (23)](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf).

## Bounding the varying coefficient row

Write X=log x. Take the rational point P=(y/x,z) specified by the signed map to C, D_P=[P−O+], and let v be the small real Abel integral from P_a to P in the coordinates dt/z,t dt/z. For x≥100 we have |v₁|<7/x², |v₂|<14/x² and v₁≠0. The determinant −1 full-basis result gives D_P=Σ n_i G_i exactly. The Kummer height bound, upper discrepancy, and Gram bound give

    ||n||₂² ≤ 20(3X + log 600 + 7) < 289(1+X).

With the two primitive periods as columns of P_mat, absolute values of all entries of the five doubled point logs and both period columns are <7/5, and ||P_mat⁻¹||∞<1. The squared polarized norms of all seven periods/logs are <16; in the two tangent coordinates the Hermitian matrix of L lies strictly between 3I and 7I. These are directed analytic enclosures with an independent rational check in c/ratio2-real-periods, not estimates from printed decimals. In the identity

    2v = Σ n_i u_i − u_a + P_mat m

we therefore have ||m||∞ ≤ ||P_mat⁻¹||∞ (28/x²+(7/5)(1+2||n||₂)) <64 sqrt(1+X). Here Σ|n_i|≤2||n||₂. If β=(n₁,...,n₄,−1,m₁,m₂), then ||β||₂²<7·64²(1+X). Since ||β||≥1, the distance to the graph in Gaudron's product metric is ≤||2v||_L <400/x².

## Bound from the explicit theorem

See search2/ratio2-explicit-gaudron/ARITHMETIC_INPUTS.md for the full subgroup check. To recall the point on which the argument depends: the coefficient map φ:J⁷→J has fifth coefficient −1 and sends the fixed algebraic exponential to 2(D_P−D_a), which is not torsion. A torsion difference would give Tr(D_a)=5D_P, contrary to the integral coordinates 3G4−G3 and rational torsion-freeness. Geometric simplicity of J then gives Gaudron's hypothesis (1) for every positive multiple, including for the two factors whose exponentials are zero. We use codimension two and y=1, not the stronger density assumption. Take epsilon=e, D=5, H=0, t=2, g=14, n=7, each g_i=2. Choose all seven log a_i=42 (16 e²/5<42 using e<3). The integer a in (9) is <10000. The Arakelov quotient height is −h_F(J)+log(π/2)+2 log||β||₂; the additive point is zero. In (8) it suffices to take

    log b=5 (1512+log(1+X)).

Equations (8), (9) and (14) now imply, with K=160^1664·100·(1+5·10000·42)^7 <10^3720,

    2X ≤ log 400 + K(18000+5 log(1+X)).

For B=5·10^3720, tangency of log at B gives log(1+X) ≤ log B +(1+X)/B−1. Thus X < 7+18000·10^3720+B log B+1 <10^3725; the row bound above then gives max_i |β_i|<10^1866. The script cutoff.py verifies the elementary inequalities by exact integers and rational Taylor lower bounds, with output cutoff.json. We do not infer that an astronomical range was enumerated. The subsequent lattice reduction and smaller rational-direction exhaustions are separate obligations.
