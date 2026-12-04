# Large smooth-cubic grids: a fixed-metric nonzero window via divisor parity

**Ordinary mathematics, not a Lean proof of the root.** Extend the large-projective-grid result to genuinely nonprojective group-law grids on a smooth real plane cubic E in the *dual* projective plane. Let E be given its elliptic group law with a real flex as origin. Write the dual coordinates of a support line as [N_x:N_y:h] (equation N dot c = h). In the complexification let S be the odd-multiplicity support of the intersection divisors with the two isotropic lines N_x+iN_y=0 and N_x-iN_y=0, added modulo 2. Suppose S is nonempty. In particular this holds whenever E avoids the common point [0:0:1]; no transversal-intersection hypothesis is needed.

Take the full m-by-m group-law grid
`A_i=A+iR, B_j=B+jR, E_k=-A-B-kR`, for 0<=i,j<m and 0<=k<=2m-2. Assume all 4m-1 support labels have pairwise nonparallel nonzero real normals; every cell is a finite intersection of its three incident supports, and all m² cell centers are distinct. Choose arbitrary signs for the unit normals as the limiting primal points. For m>=65,372,165, some translated 19-cell core has nonzero metric stress simultaneously for **every** orientation assignment. Consequently there is a neighborhood of this full oriented unit-normal tuple in which unit-radius realizations of all prescribed triples use one common circle. The threshold is deliberately very conservative. This is fixed-metric local rigidity, not a global extraction or density theorem.

The proof uses the arbitrary-realization core theorem in nonprojective-grid-metric-rigidity.md, not the rational projective-grid formula. In particular the rank-18 concurrency Jacobian, exact eighteen-to-nineteen closure, homothety propagation and nonzero A4 coefficient are available at every nondegenerate core. The new argument forces an actual nonzero-stress window on a large smooth cubic grid with the stated divisor condition.

## 1. Independent square classes by translation of an odd divisor

Work over C, even though the eventual evaluations are real. Choose a real homogeneous linear form H that does not vanish at any of the finitely many actual support labels. In the coordinate chart H=1, put

    q(P) = (N_x(P)/H(P))² + (N_y(P)/H(P))²,

where on the right N_x,N_y,H are homogeneous linear forms on E. The parity of div(q) is precisely S: the H denominator is squared. Each isotropic line has intersection degree 3, so |S|<=6; if their common point is not on E, their supports are disjoint and each odd-degree divisor has nonempty odd support.

We use the following elementary translation lemma. If a nonempty finite F2-valued point divisor S on an abelian group has support size s, and an element R has infinite order or order T>4s, the five translates S,S+R,...,S+4R are linearly independent as F2-valued divisors. To prove it, restrict a proposed dependence to a single R-orbit meeting S. In an infinite orbit the finite-support sequence is a nonzero Laurent polynomial over F2, and translation multiplies by t. A nonzero polynomial of degree at most 4 cannot annihilate it in the Laurent polynomial domain. In a finite orbit of size T>4s, there must be four consecutive empty positions: otherwise the gap of empty positions between consecutive occupied positions is at most three and T<=4s. Rotate the indexing so that these four empty positions are last. The nonzero polynomial for S has degree <=T-5. Multiplication by a nonzero polynomial of degree <=4 then has degree <=T-1, is nonzero, and does not wrap around modulo t^T-1. This contradicts the proposed dependence. The proof does not require disjoint translates. The same applies to any consecutive five shifts, and to -R.

Now use variables a,b in E x E and the fifteen labels in one translated core,

    A_i(a,b)=a+iR, B_j(a,b)=b+jR, D_k(a,b)=-a-b-kR
    (0<=i,j<=4, 2<=k<=6).

Their q values are rational functions Q_l on E x E. Divisor parity in the A family consists of vertical fibers, in the B family horizontal fibers, and in the D family fibers of the sum map. Each is an irreducible reduced prime divisor: group translations and the product automorphism (a,b)->(a,a+b) identify these maps with projections. The three types of fibers are distinct prime divisors. Within each family, parity is independent by the translation lemma, since distinct actual diagonal labels force order(R)>=2m-1 if finite, hence order(R)>24. Therefore any nonempty product of the fifteen Q_l has an odd valuation at some prime divisor of E x E. Their square classes are independent in K=C(E x E)^*/K^{*2}.

As in large-projective-grid-rigidity.md, adjoining their square roots gives degree 2^15, with independent sign automorphisms and the square-root monomials as a K-basis. For clarity, the inductive step follows because any square root of a K-element in the earlier multiquadratic field must be a common eigenvector for all earlier sign automorphisms, hence a K-multiple of a single monomial; this contradicts the new square-class independence. In particular the fifteen individual radicals are linearly independent over K.

## 2. Polynomial stress coefficients of bounded degree for arbitrary cores

Normalize each support coordinate by H, so the raw line coefficients (N_x,N_y,h) are rational functions. All degrees in this section are *total polynomial degrees in these 45 formal raw coordinates*, before substitution of the rational group-law maps. For each of the nineteen cells e, take the homogeneous intersection of its A and B supports, with coordinates (X_e,Y_e,D_e); these are degree-two polynomials, and c_e=(X_e,Y_e)/D_e. Use the sign convention consistent with N dot c=h. Let alpha_(e,l) be the signed two-by-two normal cofactors for the three supports of e, so sum alpha N=0 and each alpha has degree two. Put T_l=J N_l.

The reduced concurrency derivative row from nonprojective-grid-metric-rigidity.md is

    sum_(l in e) alpha_(e,l) (delta h_l - theta_l T_l dot c_e).

Scale this row by D_e. Its offset and angle entries are D_e alpha_(e,l) and -alpha_(e,l) T_l dot (X_e,Y_e); their degrees are <=4 and <=5 respectively. The resulting 19-by-30 polynomial matrix M has rank 18 at every actual core and on the generic nondegenerate open set. Indeed the exact projective closure and transverse construction imply rank exactly eighteen, and the open set is nonempty by any actual core. All twenty-row minors are irrelevant; all 19-by-19 minors vanish after substitution of the group-law maps, by the generic rank.

Choose a fixed set of 18 columns whose restriction has rank 18 at one actual core. Let lambda_e be the signed 18-by-18 row-deletion minors of this 19-by-18 restriction. They have degree <=90 and give a left-kernel vector of M on the rank-18 locus (also as rational identities). At the chosen core this vector is nonzero. Its omitted-cell entry (4,2) is nonzero because deleting that row leaves rank 18. Define the unscaled row weights omega_(e,l)=lambda_e D_e alpha_(e,l). Kernel cancellation gives zero zeroth and first tangent moments on every support l.

In the actual metric, after multiplying the oriented unit-normal equations by s_l |N_l| and eliminating the center corrections, the scalar second-order forcing is a nonzero constant multiple of

    F_s = sum_l s_l sqrt(Q_l) R_l,
    R_l = sum_(e incident to l) lambda_e alpha_(e,l) (X_e²+Y_e²)/D_e.

This is the same stress as the previous general-core theorem: it is sum_l s_l |N_l| sum_e omega_(e,l)|c_e|². No change of metric is made here. On A4 at the chosen core there are exactly three distinct cell points, the (4,2) weight is nonzero, and the first two moments vanish. Thus the squared-distance moment cannot vanish: with tangent parameters x,y,z and weights a,b,c, one has the identity
    a x² + b y² + c z² = c(z-x)(z-y)
when a+b+c=a x+b y+c z=0. For A4 take c to be the omitted-cell weight and z its tangent coordinate; the nonzero proportionality between squared distance and the squared tangent parameter on that line preserves the conclusion. Consequently R_A4 is not the zero rational function. This argument allows arbitrary row and normal scales.

Clear the denominators by P=product_e D_e. Each coefficient A_l=P R_l has degree at most 90+2+4+18*2=132: the other eighteen denominator factors remain in each summand. At the chosen core P is nonzero, so A_A4 is not identically zero. All stress expressions S_s=sum_l s_l A_l sqrt(Q_l) are therefore nonzero elements of the multiquadratic field by Section 1.

Form the product over the 2^14 sign vectors with s_A4=+1. This product is even in every square-root variable: flipping any other radical permutes the factors, and flipping the A4 radical negates and permutes them, with an even number of factors. Substitute z_l²=Q_l=N_x²+N_y². The result is a polynomial B in the raw coordinates of degree at most

    d0=(132+1)*2^14 = 2,179,072.

After substitution of the group-law maps, B is a nonzero rational function on E x E, because it is a product of nonzero field elements. At any actual window where the stress vanishes for some sign choice, B evaluates to zero. If the chosen columns lose rank there then all lambda vanish and B also evaluates to zero, so no additional exceptional minor locus needs to be removed. In particular B nonzero at a window implies the chosen stress is nonzero for every sign and the local theorem applies.

## 3. A uniform bound on zero fibers and grid evaluations

Let r=m-4, and sample a=A+jR, b=B+kR for 0<=j,k<r. Each sample set consists of distinct points. All sampled label H denominators are nonzero by choice of H, and all actual cell D denominators are nonzero by hypothesis.

On a fixed sampled b fiber, the five B labels are constants with finite raw coordinates; the five A labels and five D labels are translates of a or -a. Each nonconstant label map E->E is an automorphism, so the H-zero divisor pulled back from E has degree 3. The sum of these ten effective pole-bound divisors has degree 30. Each of the raw coordinates has its poles bounded by this common divisor; each polynomial of total degree <=d0 has poles bounded by d0 times it. Thus whenever B restricted to a sampled b fiber is not identically zero, it has at most

    d = 30 d0 = 65,372,160

distinct zeros, since on a smooth projective curve the zero and pole divisors of a nonzero rational function have equal degree. This applies over C, hence to the real sampled points. The same reasoning works for a fixed a with all its A labels finite.

There are at most d sampled b fibers on which B is identically zero. To see this, choose an auxiliary complex a0 where the restriction B(a0,b) is a nonzero rational function, all five A labels have H nonzero, and the D labels have H nonzero for every sampled b. Such a0 exists: choose a generic b0 where B(a,b0) is not the zero rational function, then avoid its finite set of poles/zeros and the finitely many forbidden H values of a. At every sampled b the value B(a0,b) is defined (the B labels are finite and the D chart was arranged to be finite there). If its b fiber was identically zero, the value is zero. Applying the same degree-30 pole bound along this a0 fiber proves the count.

In particular at most 2 d r of the r² windows vanish, uniformly in all sign assignments; and if r>d there is a nonzero window, since at most d rows are identically zero and each remaining row has at most d zeros. The claimed threshold m>=d+5 follows. The proof counts algebraic zeros on the cubic itself; it does not assume equally spaced affine coordinates, generic R, or unbounded-order R beyond the finite-order lower bound forced by distinct labels.

## 4. Whole-grid local coincidence

For a sequence of hypothetical distinct-center realizations approaching the full unit-normal tuple, translate a reference center to zero, normalize by the largest center split rho and pass to a subsequential limit of normalized centers W_e. By the same exact normalized incidence equations as in the prior local theorem, W_e form a parallel redrawing of the original whole-grid support arrangement. On every translated core, Section 1 of nonprojective-grid-metric-rigidity.md forces W_e=U_window+sigma_window c_e, including scale zero. Neighboring windows in either grid direction overlap in at least two distinct core cells; equality of the redrawings at two distinct c_e forces equality of both their scales and translations. Connectivity therefore gives common U and sigma for all windows. Every A and B support appears in some core; its alternative height is N_l dot U+sigma h_l. Every cell, including the six extreme corner cells not in any core, is the intersection of independent A and B supports and consequently has W_e=U+sigma c_e. Since the normalized limits include zero and a vector of norm one, sigma is nonzero.

The fixed-metric nonzero window from Section 3 satisfies the actual local-rigidity theorem in nonprojective-grid-metric-rigidity.md for the given signs. For all sufficiently late configurations its nineteen named circles have one common center. Their normalized limits coincide, contradicting sigma!=0 and the distinct original cells. This proves the claimed local theorem without assuming differentiability of the actual sequence.

## 5. The remaining isotropic-divisor exception

For a smooth real cubic E, if S is empty, the common real point O=[0:0:1] lies on E. The tangent line at this smooth real point is real, so neither of the two nonreal isotropic lines is tangent there. Each has intersection multiplicity one at O. Since the two lines meet only at O, parity cancellation away from O is impossible unless each remaining degree-two intersection consists of one double point. Thus the exceptional case is exactly that the two conjugate isotropic lines are each tangent at a non-O point T_+,T_-. Their divisors are O+2T_+ and O+2T_-. The two T's are distinct; 2(T_- - T_+) is principal (the ratio of the two line equations), while T_- - T_+ is not principal on a genus-one curve. The half divisor of q represents this nontrivial 2-torsion class in Pic^0(E), so q is nonsquare but unramified over C. Its translated square classes coincide, since translations act trivially on Pic^0 and every nonzero complex constant is a square. The independent-square-class proof therefore cannot cover this genuine exceptional configuration. This is a precise remaining algebraic case, not a proof that its stress vanishes.

Next: handle the exceptional isotropic tangent case by grouping radicals with their common unramified square classes and controlling the resulting rational coefficient sums, or use other local circuit stresses; seek genuinely unrestricted geometric extraction and scale control. The smooth-cubic theorem above still assumes a group-law grid as limiting directions. It neither forces such a grid from positive density of rich unit circles nor supplies a uniform geometric neighborhood. Erdős 104 remains open here.
