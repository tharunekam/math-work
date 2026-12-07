# Fully covered arrays with carriers on an irreducible real cubic

Use the three carrier classes and s rows of [RESIDUAL-CURVES.md](RESIDUAL-CURVES.md), and let m≥2 be the size of each class. Suppose the 3m dual carrier points lie on one geometrically irreducible real plane cubic. Two restrictions on the number of rows follow:

1. The explicit finite inequality 6s≤5m+6 holds by a univariate interpolation argument.
2. The correspondence bounds in [CUBIC-CORRESPONDENCES.md](deletion/CUBIC-CORRESPONDENCES.md) give s=O(√m) with an absolute implicit constant when the full arrangement has multiplicity at most four.

These concern fully covered arrays. The common-neighbor extraction does not imply that all secondary lines form two complete carrier classes or that the carrier points lie on a cubic.

## Interpolation on one row

Dualize a row to a point T. This point is off the cubic: otherwise a marked line through it would have four distinct cubic points, forcing a line component. Choose real homogeneous coordinates making T the vertical point at infinity and choose the line at infinity outside the finitely many marked fibers. The marked lines have distinct affine coordinates t. The equation of the cubic is

    F(t,y)=a y³ + b(t)y² + c(t)y + e(t),

where a is a nonzero constant, and b,c,e have degrees at most 1,2,3. This cubic is irreducible over ℝ(t) by Gauss's lemma. At every mark its three y roots are distinct and real.

Define H=b²−3ac, let Δ be the usual cubic discriminant, and define J(k)=(k²−k+1)³/[k²(1−k)²]. The unordered invariant of any three distinct affine roots and the point at infinity is H³/(a²Δ). This follows by translating and scaling two roots to 0 and 1; J is unchanged by permuting the three roots. The numerator and denominator each have degree at most six in t.

In the primal pencil the four line coordinates are infinity, 0, U(P), V(P), by the residual identities. The projective identification with the dual marked line preserves their unordered invariant. Restrict U,V to the selected row, using t as the affine parameter. Both restrictions have degree at most d=m−s. Each of U,V,U−V is nonzero at every mark. Put N=U²−UV+V² and W=UV(U−V). The polynomial

    E(t)=H³W²−a²Δ N³

vanishes at all m marked values and has degree at most 6d+6.

It cannot vanish identically. To see this directly, work over the real rational function field, set k=U/V, and write

    A₀=k²−k+1,    u=(2k−1)(k−2),    B₀=(k+1)u,
    Q=2b³−9abc+27a²e.

The identities 4H³−Q²=27a²Δ and 4A₀³−B₀²=27k²(k−1)² turn E=0 into Q²A₀³=H³B₀². Both H and A₀ are nonzero; they are positive at a marked fiber, with H equal to a positive multiple of the sum of squared differences between the three roots. If u=0, then Q=0 and z=0 solves the depressed cubic z³−3Hz+Q=0. Otherwise set z=Q A₀/(H u). The identity gives z³=Q(k+1)²/u. Hence z³−3Hz+Q=0 because (k+1)²−3A₀+u=0. In either case y=(z−b)/(3a) would be a root of F over ℝ(t), contradicting irreducibility. Therefore m≤6d+6.

A harmonic mark has ratio k in {−1,1/2,2}. At such a mark Q and the homogeneous form (U+V)(2U−V)(U−2V) both vanish. The same two discriminant identities show E has a double zero there. Thus the refined inequality is m+h≤6d+6, where h counts harmonic marks on the chosen row. In particular h≤3 because a nonzero Q has degree at most three and Q identically zero would give a rational root. The constant-ratio cubic case is also treated in [Korchmáros, Nagy and Pace, Theorem 5.2](https://arxiv.org/pdf/1601.08009#page=13).

## The square-root estimate

Write X and Y for two of the carrier colors in the dual, of size m each. Every row center matches each point of X to a unique point of Y. Distinct row centers use distinct X,Y pairs, so s≤m. Every carrier point on a marked line is smooth on the cubic by Bézout. Discard the bounded exceptional set of row centers in the correspondence argument; the number is uniformly bounded because at most four centers lie on any line. If s is bounded the conclusion follows immediately.

Each ordered pair of remaining centers and each chosen intermediate point of Y determine a two-step chain starting and finishing in X. In total there are m(s−O(1))² chains. Only O(s) center pairs are exceptional, costing O(sm) chains. Good pairs give plane curves of degree at most D=108, with bounded multiplicity of the same curve and bounded multiplicity of intermediate points per endpoint incidence. A generic real projection preserves the finite endpoint set and separates the complex curve images. Curves with only isolated real points contribute O(s²). These are the geometric inputs established in [the construction](deletion/CUBIC-CORRESPONDENCES.md), [its review](deletion/CUBIC-REVIEW.md), and [the degree bound](deletion/CUBIC-EXPONENT.md).

Put τ=D²+1. Distinct irreducible projected curves share fewer than τ points. The point–curve incidence theorem therefore gives

    ms² ≪ sm+s²+(m²)^[τ/(2τ−1)] (s²)^[(2τ−2)/(2τ−1)]+m².

Put x=s²/m and divide by m². Since s≤m, this reduces to x≪1+x^[1−1/(2τ−1)]. The last exponent is strictly below one and all constants are absolute, proving s=O(√m). The incidence theorem is used with m² possible endpoint points and s² possible curves. See [Fox, Pach, Sheffer, Suk and Zahl, Theorem 6.1](https://arxiv.org/pdf/1407.5705#page=17).

## Exterior centers with many secants, without a rectangle

Let A,B be sets of at most m points each on a single geometrically irreducible real cubic. They may overlap. For 0<δ≤1 let V be s exterior centers, with at most a fixed L of them on any line. Suppose each center is on lines joining at least δm distinct ordered pairs (a,b) from A×B with a≠b. Then

    s = O_L(δ^(−6) √m).

Every pair determines a single line containing at most L centers. Hence s≤Lm/δ. Removing singular endpoints costs O(1) pairs per center: a center and the singular point determine a line that can meet the cubic in at most three distinct points. If δm is bounded, the elementary pair bound already gives O_L(δ^(−3/2)√m). Otherwise every center outside the bounded exceptional set still supplies at least a constant multiple of δm pairs. When s is bounded the conclusion also follows directly.

Cauchy–Schwarz over the middle points gives at least a constant multiple of δ²ms² two-step chains after these removals. The exceptional center pairs and the possible isolated real points of curves are handled as in the preceding section. Thus

    δ²ms² ≪ ms + s² + I(m²,s²).

Use the full degree-108 coefficient family from [CUBIC-EXPONENT.md](deletion/CUBIC-EXPONENT.md), of dimension K=binom(110,2)−1. With ε=1/[2(5K−4)], the Sharir–Zahl leading incidence term is m^[4K/(5K−4)] s^[2−3/(5K−4)]. Its other terms are m^(4/3)s^(4/3), m² and s². If the leading term dominates, put a=(K−4)/(5K−4) and b=3/(5K−4). Then m^a s^b≪δ^(−2). Writing X=s/√m, the elementary pair bound gives √m≥δX/L. Consequently X≪_L δ^[−(1+a+b/2)/(a+b)]. The exponent magnitude is 6−1/[2(K−1)]<6. If the m^(4/3)s^(4/3) term dominates, s≪δ^(−3)√m. The additive terms give at most O_L(δ^(−2)√m), using the elementary pair bound when s² dominates. This argument needs neither complete transversal classes nor disjoint row marks. The correspondence estimates and the curve-family incidence theorem supply the geometric inputs. See [Sharir and Zahl, Theorem 1.3](https://arxiv.org/pdf/1604.07877).

The degree-four parameter count in [CUBIC-PARAMETERS.md](deletion/CUBIC-PARAMETERS.md) gives the further bound O_{L,η}(δ^(−9/2−η) √m) for any fixed η>0. Its leading incidence term is m s^(7/4+2ε). In that case s≪_ε δ^[−2/(1/4−2ε)]. Taking the geometric mean with Lm/δ gives the stated exponent by choosing a sufficiently small fixed ε.

The field-algebra part of the elementary interpolation argument is formalized in [CubicEliminant.lean](deletion/CubicEliminant.lean). All four declarations passed on the comparison release using only the standard axioms recorded in [the receipt](CUBIC-ELIMINANT-CHECK.json).
