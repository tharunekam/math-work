# A half-circle bound for possible counterexamples, without restrictions on the angles

Let A be an n-point planar configuration for which only one positive distance has at most n realizations. For every circle, let h be the number of sites on its circumference and w=n−h. There is an absolute constant C, independent of n, A and the angles, such that h≤n/2+C. For a circle whose h sites have pairwise root-of-unity angle ratios, C=24 suffices. Independently, at any order and at arbitrary angles,

    2h−n ≤ 5 + (44 n(n+1))^(1/3).

The absolute constant for arbitrary angles obtained below from the quantitative unit-equation theorem is very large. These are ordinary partial results for Erdős 132. They leave the unrestricted problem open.

## Chord accounting

Normalize the circle to the unit circle in the complex plane and rotate a chosen site to 1. Let S be all h points of A on the circumference. Write R=S/S and q_C for the number of its nonzero chord lengths. Each chord label |1−y|, y∈R, identifies just y and its inverse. Hence |R|≤2q_C+1 and q_C≥floor(h/2), the latter also following directly from the h−1 pins at a single circle vertex.

Each fixed chord class on S has multiplicity at most h by the degree-two bound. Discard its possible globally rare class and its possible radius class. The center affects only the latter. Every remaining class must acquire at least n+1−h=w+1 edges outside S. If every off-circle noncentral p has at most B old pins into S, it follows that

    (q_C−2)(w+1) ≤ B w + w(w−1)/2.                         (1)

If the left coefficient is negative the inequality still holds. Rearranging with 2q_C≥h−1 gives

    (h−w−5)(w+1) ≤ (2B−2)w.                                (2)

For an integer B≥2, the right side divided by w+1 is strictly below 2B−2. Since h−w is integral, h−w≤2B+2. The universal pair budget gives q(A)≤floor(n/2) under the one-rare assumption: every nonrare class uses at least n+1 pairs, and the diameter contributes at least one. Thus |R|≤n+1.

## Off-circle torsion pins

For p≠0, |p|≠1, and |z|=|y|=1 the equality |p−z|=|1−y| is exactly

    F(z,y)=y+y^(-1)−conjugate(p) z−p z^(-1)+|p|²−1=0.       (3)

Its Laurent support has Newton polygon the area-two diamond. By Beukers and Smyth, §4.1, F has at most 44 solutions with both coordinates roots of unity, unless it has a torsion-coset binomial factor. Such a factor would give an identically vanishing substitution z=a t^b, y=c t^d with nonzero constants a,c and integers b,d not both zero. If b or d vanishes, the extreme powers from the other variable cannot cancel. If |b|≠|d|, the largest power cannot cancel. For |b|=|d|≠0 no nonconstant monomial contributes to the coefficient of t^0; it is |p|²−1≠0. This rules out the exceptional alternative, including for complex nonalgebraic p. Substituting fixed unit multiples of z and y preserves this argument and area.

If S consists of torsion angles, z and every possible y are torsion. Every pinned chord gives two inverse y values, except y=−1 for the length-two chord. This exceptional length has at most two pins since the off-center distance circle and the unit circle are distinct. The distance zero cannot be a pin from an exterior point. Consequently 2H−2≤44 for the actual number H of old pins: B=23. Formula (2) then gives h−w≤48, so h≤n/2+24. If S is a subset of a torsion coset on the circle with other angular classes also present, take the maximal collection in that coset instead: a same-circle point outside the coset has zero pins of these chord lengths. Thus the torsion-coset bound still applies.

## An explicit finite-order estimate for all angles

Let H be the stabilizer of R in the circle group, M=|H|, r=|R|/M, and c the number of cosets of H meeting S. The group H is finite cyclic since R is finite and nonempty. Kneser's addition theorem gives |R|≥(2c−1)M≥2h−M, so M≥2h−n−1 and c≤(r+1)/2. Each z from S and each y from R belongs to one of at most cr products of cosets. After rescaling the two coordinates by their coset representatives, all points in the product are torsion solutions of a fixed translate of (3). There are at most 44 in each product by the preceding proof. Counting inverse y gives B≤22cr+1.

Set Δ=2h−n=h−w. Formula (2) gives (Δ−5)(w+1)≤(2B−2)w. In particular Δ≤5+44cr≤5+22r(r+1). If Δ>5, then r≤(n+1)/(Δ−1), whence

    (Δ−5)(Δ−1)² ≤ 22(n+1)(n+Δ) ≤ 44 n(n+1).

It follows that (Δ−5)³≤44n(n+1). For Δ≤5 the advertised upper bound follows directly.

## The angular rank forced by small doubling

Let B be the image of S in the torsion-free group S¹/μ∞, with m_b the size of the fiber at b, and B_t={b:m_b≥t}. All finite quotient calculations can be made in a finitely generated torsion-free subgroup, hence in an ordered abelian group. Each difference class in B_t−B has at least t lifts in R, by fixing a site in its second fiber. Layer counting gives

    |R| ≥ Σ_(t≥1) |B_t−B|.

For any nonempty proper B_t, the ordered-group sumset bound gives |B_t−B|≥|B_t|+|B|−1≥2|B_t|. For B_t=B, if B has affine rank at least two, |B−B|≥2|B|. Here is an elementary equality check. Embed the finitely generated torsion-free group additively in R using rationally independent basis images. If |B−B|=2|B|−1, after translating the minimum to zero, its |B|−1 positive differences are exactly the positive elements of B. Subtracting the least positive element d from any b>d therefore stays in B. Iteration forces every b to be a multiple of d, and from the maximum gives the entire progression. This has rank one. The elementary inequality |X−Y|≥|X|+|Y|−1 follows by traversing increasing chains in X and −Y. Consequently affine rank at least two forces |R|≥Σ 2|B_t|=2h. Whenever Δ>1, we have |R|≤n+1<2h; all angles therefore belong, after rotation, to a multiplicative subgroup G of rank at most one. No assumption of algebraic angles has been used.

## Applying the unit-equation theorem

Assume Δ>1 and use this G. Both z∈S and y∈R belong to G. After moving the nonzero constant in (3) to the other side and scaling, the four Laurent terms give a linear equation equal to 1. The tuple (y,y^(-1),z,z^(-1)) belongs to a subgroup of (C*)⁴ of rank at most two (an injective image of G×G). The quantitative theorem of Evertse, Schlickewei and Schmidt, Theorem 1.1, bounds its nondegenerate solutions by A(4,2)=exp(3·24^12). This is uniform over the four complex coefficients, which may depend on the arbitrary exterior point p.

For degenerate solutions, no one nonzero term can vanish, and the sum of all four is nonzero. If two terms from different variables cancel, equality of their absolute values forces |p|=1. The two terms in y cancel only for y²=−1, at most two values, each leaving a quadratic for z with at most two solutions. The z-pair cancellation similarly gives at most four. A vanishing three-term subsum makes the remaining term the fixed nonzero right-hand side; four choices for that term and at most two complementary quadratic roots give at most eight pairs. The combined additive allowance is sixteen. Hence one may take B=ceil(exp(3·24^12))+16. Substitution in (2) yields h≤n/2+B+1. For Δ≤1 the same estimate holds. In fact dividing by the two y orientations usually halves the large constant; no improvement of that constant is needed for the all-angle asymptotic conclusion.

Sources: F. Beukers and C. J. Smyth, [Cyclotomic points on curves, §4.1](https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf); M. DeVos, [A short proof of Kneser's addition theorem](https://arxiv.org/abs/1303.3539); J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, [Linear equations in variables which lie in a multiplicative group, Theorem 1.1](https://arxiv.org/abs/math/0409604). The geometry, rank compression and application to rare distances above are ordinary deductions; the external number-theoretic theorems have not been ported to the Lean project.

## Relation to earlier W50 results

The prior [bounded-rank circle argument](../../BOUNDED-RANK-CIRCLE.md) already proves an absolute additive error and a stronger asymptotic count of rare distances. The [arbitrary circular core result](../../notes/arbitrary-cocircular-core-rare-distances.md) proves the general rank bound |S/S|≥(1+rank/2)|S|, which already implies rank at most one at doubling below two. The elementary proof here gives that specialization without Ruzsa's asymmetric dimension theorem. Earlier [torsion spectrum work](../../notes/regular-core-torsion.md) established the 44 ordered-pair bound, and [CircleFamilies.lean](../CircleFamilies.lean) records the 23-spoke arithmetic consequence. The independently derived finite inequality (Δ−5)(Δ−1)²≤22(n+1)(n+Δ) combines those estimates with the stabilizer size. The [positive-density circle theorem](../../positive-circle-sharp.md) is asymptotically stronger when a fixed fraction of sites lies on the circle. These earlier W50 results should be retained when evaluating priority and the scope of this note.
