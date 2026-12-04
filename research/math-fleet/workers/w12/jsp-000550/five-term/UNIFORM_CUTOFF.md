# Uniform Gaudron parameters for the remaining integer ratios

For R∈{4,6,12} put F(X)=X(X²−1)(X²−4). We work with **all** positive integer solutions F(y)=R F(x), y>x≥3. Write r=5 for the Mordell–Weil rank in case 4 and r=6 in cases 6,12. This note gives a single implication from explicitly stated arithmetic and real-period inputs. The attached case receipts determine when its hypotheses have been verified. The final LCM condition and disjointness do not enter the bound.

## Short logarithm and pole

Set t=y/x, α=R^(1/5)>0 and z=5(t³−R)−8(t−R)/x². The signed point P=(t,z) and pole Pα=(α,5(α³−R)) lie on C with

    D(t)=9t⁶+16Rt⁵−50Rt³+16Rt+9R²
        =25(t³−R)²−16(t⁵−R)(t−R),   z²=D(t).

Since F(x)/x⁵=(1−1/x²)(1−4/x²) strictly increases for x≥3, we have 1<t<α<2. The divided product equation gives |t⁵−R|≤60/x²+48/x⁴, hence |t−α|<14/x² by the mean-value theorem. Also α³/R=α⁻²<3/5, so zα<−8 and D(α)>64. Throughout [1,2], |D′|<25000. For x≥100 this gives D>1 between t and α. In the signed expression for z, its difference from zα has magnitude at most (5·12·14+8·12)/x²<1. On this negative sheet, integrating (dt/z,t dt/z) from Pα to P gives an Abel logarithm v with 0<|v₁|<14/x² and |v₂|<28/x². These inequalities use only the center equation. The small centers already satisfy the final x bound.

With D_P=[P−O+] and O+ fixed by z/t³→3, the fourth Kummer coordinate from the pair P,O− is 16Rt²+18t³+6z, while the first three coordinates are 0,1,t. The polar expression follows by taking one point to O− in the usual Kummer chart. Multiplying by x³ and substituting the signed center relation gives the integer fourth coordinate 16Rxy²+48y³−30Rx³−48y+48Rx. With x≥3 and y<2x, all coordinates have magnitude at most 5000x³. Thus hκ(D_P)≤3log x+log5000.

## Hypotheses on the specified Jacobian and real logarithms

* G₁,…,G_r form the displayed integral, torsion-free basis of J(Q). The least eigenvalue of their 2Θ-height Gram matrix exceeds 10⁻⁶. Uniformly hhat−hκ<100; also hhat(2G_i),hhat(2Dα)<1000 where Dα=[Pα−O+].
* The class Dα differs from no rational class by a torsion point. For all three curves, [Q(α):Q]=5: for 6 and 12 use Eisenstein at three. For 4, α=2^(2/5) generates the Eisenstein field Q(2^(1/5)), since 2^(1/5)=α³/2. The curve's absolute simplicity follows from its S₆ sextic and the previously checked endomorphism certificate.
* In order take the real logarithms of 2G₁,…,2G_r,2Dα and the two columns of a primitive real-period matrix P_mat. Their entries have magnitude <64, ||P_mat⁻¹||∞<64, the 2Θ metric matrix M has spectral norm <2¹⁶, and each chosen vector has squared polarized norm <2²⁰. The case-specific topology and sign choices belong to the two-real-branch-point period certificates. The accompanying analytic_bounds.py verifies all four numerical bounds from the actual scaled integer intervals.

Write X=log x and D_P=Σn_iG_i. Then ||n||₂²≤10⁶(3X+log5000+100)<11000²(1+X). Let s=r+3 and β=(n₁,…,n_r,−1,m₁,m₂) where the integer period coefficients give the doubled identity 2v=Σn_i u_i−u_(r+1)+P_mat m. Thus ||m||∞≤64(56/x²+64(1+3||n||₂)); in particular ||β||∞<2·10⁸ sqrt(1+X).

## Uniform initial bounds

The six complex branch values have magnitude ≤145 by the Cauchy root estimate. Their 9-fold multiples are algebraic integers by the monic polynomial 9⁵D(T/9), so every scaled difference has magnitude ≤2610 at all infinite embeddings. Thomae's formula for projective eighth powers of the nonzero even theta constants gives products of twelve differences for partitions into two triples. The level-two Euclidean theta height therefore satisfies 0≤hΘ≤(12/8)log2610+log4<14. The stable Faltings height then obeys |h_F|<2000 by Pazuki's |hΘ−h_F/2|≤96log16 log(max(hΘ,1)+2). Use the top-form metric normalization shared with Gaudron.

On Jˢ over Q(α) apply Gaudron Theorem 3.1 with t=2, g=2s, each g_i=2, degree D=5 and H=0. The homomorphism φ from the integral row β splits via its coefficient −1. The endpoint tuple maps to 2(D_P−Dα), which is nontorsion. For a connected algebraic subgroup V×B of the vector group times Jˢ, the geometric simplicity of J forces φ(B)=J or 0. If V+dφ(Lie B) is proper then φ(B)=0, so the subgroup contains no positive multiple of the endpoint tuple. This is hypothesis (1) with y=1. The quotient tangent lattice is Lie J since φ is split over the integers after semistable extension. Its metric is divided by ||β||₂, giving h_check(W₀)=−h_F+log(π/2)+2log||β||₂, W₀=Lie ker φ. The distance from the vector to the graph in the theorem is ||2v||_M/(sqrt(2)||β||₂)<21000/x².

Choose e=exp(1), all log a_i=2²² and log b=5(2050+log(1+X)). These satisfy (8) and the height and norm hypotheses since the additive point is zero, and log||β||₂²≤log(9·(2·10⁸)²)+log(1+X). The integer a defined by (9) is below 11000. Equation (14) gives

    2X ≤ log 21000 + K(22000+5 log(1+X)),
    K=[10(g+2)]^[13(g+2)²/2]·105·(1+5·11000·2²²)^s.

The exact integer K has j=4843 digits for R=4 and j=6087 digits for R=6,12. In the tangent bound log(1+X)≤log B+(1+X)/B−1, take B=5·10ʲ. Then X<10^(j+6). Consequently every |β_i| is below 10^2600 in case 4 and below 10^3200 in cases 6 and 12. All numerical inequalities are reproduced by calculus.py with exact rational arithmetic.

## Finite reduction certificates

Use Q=2^48000 for ratio 4 and Q=2^60000 for ratios 6,12, together with the respective coefficient upper bounds above. Construct s rows consisting of the identity block followed by the two coordinates of the chosen vectors multiplied by Q and rounded with error at most one. All interval endpoints are checked directly. Given any bound ||β||∞≤B and x²≥56Q/B, the two extra lattice coordinates have absolute values at most (s+1)B. The resulting nonzero vector therefore has squared norm at most (s+2(s+1)²)B². The saved integral change of basis has determinant ±1, and the leading Gram determinant ratios give an exact lower bound for all nonzero lattice vectors. Whenever that lower bound excludes the displayed vector, x<sqrt(56Q/B).

At the first specified scales this yields x<10^7500; hence ||n||₂<240000 and every |β_i|<10^10 by the earlier inequalities. At the second scale use B=10^10 and Q=2^208. All three actual 512-decimal lattices pass, with nonzero length at least 2^51, 2^46 and 2^45 for ratios 4,6,12 in order. This establishes x<10^28 once the first stage and analytic/arithmetic hypotheses have also been verified. The measured per-case large-stage result is separate from the unconditional calculation of the rational parameters in calculus.py.

[Gaudron (2006), §§3.1–3.3 (8), (9), (14) and §4.3 (23)](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf). [Pazuki, Corollary 1.3 and §§2.2–2.3](https://pazuki.perso.math.cnrs.fr/index_fichiers/Theta%20Height%20and%20Faltings%20Height%20BSMF2012.pdf). [Kopeliovich and Zemel, hyperelliptic Thomae formula](https://www.ams.org/tran/2019-372-10/S0002-9947-2019-07764-4/S0002-9947-2019-07764-4.pdf).
