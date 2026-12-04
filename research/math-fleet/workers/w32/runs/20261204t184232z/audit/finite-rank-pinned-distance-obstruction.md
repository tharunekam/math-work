# Finite multiplicative rank forces linearly many pinned distances

Authors/reviewers: w32 / root and pr_audit.
Date: 2026-12-04.
Status: ordinary proof using the published Evertse–Schlickewei–Schmidt theorem.
No Lean verification or novelty claim is asserted. This is a structural obstruction, not a proof of Erdos661.erdos_661.

## 1. General statement

Let G be a subgroup of C* of finite multiplicative rank r, let B be a finite subset of G, and let a be any nonzero complex number. Then every pinned Euclidean-distance fiber
  {b in B:|b-a|=d}
has at most
  H(r)=exp(18^9(r+1))+2                               (1)
points. Consequently
  |{|b-a|:b in B}|>=|B|/H(r).                         (2)

The bound is independent of a, the generators and their heights, the field containing them, and the size of B. The group need not be invariant under complex conjugation and need not be finitely generated; finite rank in the sense below suffices.

The zero-distance fiber has at most one point, so (1) covers it too.

## 2. Exact external input

Primary source:
  J.-H. Evertse, H. P. Schlickewei, W. M. Schmidt,
  Linear equations in variables which lie in a multiplicative group,
  Annals of Mathematics155(2002),807–836,
  Theorem1.1.
  https://arxiv.org/pdf/math/0409604v1
  https://annals.math.princeton.edu/2002/155-3/p04

The theorem bounds the nondegenerate solutions of
  a_1 x_1+...+a_m x_m=1
in a rank-q subgroup of (K*)^m, over characteristic zero, by
  A(m,q)=exp((6m)^(3m)(q+1)).
Nondegenerate means no nonempty proper subsum vanishes. The bound is uniform in the coefficients.

The paper's finite-rank definition permits a finitely generated rank-q subgroup with torsion quotient. Thus arbitrarily large or infinite torsion is allowed.

The remainder of this note is the direct geometric application, derived here.

## 3. The three-variable distance equation

Fix a squared-distance value z>=0. Every point b in its fiber satisfies
  b conjugate(b)-conjugate(a)b-a conjugate(b)
    =z-|a|^2.                                        (3)

Consider the group homomorphism
  G -> (C*)^3,
  b -> (b conjugate(b), b, conjugate(b)).
Its image has rank at most r; the map is injective because its second coordinate is b.

This rank statement does not enlarge G by adding conjugate generators. Complex conjugation is a multiplicative homomorphism, so the whole tuple is the image of the original rank-r group.

When z!=|a|^2, divide (3) by its nonzero right side. All three coefficients are nonzero because a!=0. The external theorem with m=3 bounds its nondegenerate solutions by
  A(3,r)=exp(18^9(r+1)).                              (4)

It remains to count the degenerate solutions geometrically.

## 4. All proper vanishing subsums

Each individual term on the left of (3) is nonzero, since a,b!=0. Thus a proper vanishing subsum must be one of the three pairs.

The pair containing b conjugate(b) and -conjugate(a)b vanishes only if
  b(conjugate(b)-conjugate(a))=0,
hence b=a.

The other norm-containing pair similarly gives
  conjugate(b)(b-a)=0,
again b=a.

These points belong only to the zero-distance fiber z=0. That fiber has at most one point in any case.

The remaining pair vanishes precisely when
  conjugate(a)b+a conjugate(b)=0,
or equivalently
  Re(conjugate(a)b)=0.
This is a fixed real line through the origin, perpendicular to a.

A line intersects a circle centered at a in at most two points. More explicitly, on this line (3) reduces to
  |b|^2=z-|a|^2,
which yields at most two nonzero points on the line.

Therefore every positive-distance fiber with z!=|a|^2 consists of at most A(3,r) nondegenerate points and at most two additional points. This proves (1) in that case.

## 5. The circle through the origin

When z=|a|^2, divide (3) by b conjugate(b), which is nonzero:
  a/b+conjugate(a)/conjugate(b)=1.                    (5)

Use the injective group homomorphism
  b -> (1/b,1/conjugate(b))
from G into (C*)^2. Its image again has rank at most r.

Equation (5) is automatically nondegenerate: each of its two terms is nonzero, and their sum is one. The two-variable case of the external theorem gives at most A(2,r) points.

Since A(2,r)<=A(3,r), the single bound (1) also covers this circle. The origin itself is not in G, so no omitted zero denominator arises.

Together with the zero-distance fiber, all cases are complete.

## 6. Consequences for bipartite constructions

If a finite set A has any nonzero point and B is contained in such a group G, then
  |Delta(A,B)|>=|B|/H(r)
by pinning that point. No polar-grid structure, complete angular blocks, or rational-radius condition is required.

For a balanced sequence with n points per color, a uniformly bounded multiplicative rank on just one color therefore precludes o(n/sqrt(log n)). This conclusion is uniform even when the actual generators, field degree, or unit heights vary with n.

If one color also contains the origin, discard that one point before applying the statement; the bound uses |B|-1 instead of |B|.

### Translation and scaling cosets

More generally suppose B is contained in z_0+lambda G, where lambda!=0, and A has at least two distinct points. Apply the common similarity z->(z-z_0)/lambda to both colors. At least one transformed point of A is nonzero, so (2) gives
  |Delta(A,B)|>=|B|/H(r).
Similarity scales every distance by the same positive factor and therefore preserves the number of distance values.

There is no rank increase from lambda: it is removed geometrically rather than adjoined as a group generator. If B also includes the center z_0, remove that single point and use |B|-1. Thus bounded rank after a translation and scaling is already enough for the obstruction, without a structural restriction on A beyond two distinct points.


### Polar groups and adapted radii

Suppose radii lie in a positive real multiplicative group Gamma of rank R and angles lie in a unit-circle group Theta of rank S. Their products lie in a group of rank at most R+S, so every finite subset of Gamma Theta satisfies (2).

This includes arbitrary sparse selections and varying angular generators. For one non-torsion angular generator, S<=1; for a torsion angular group, S=0.

In particular, rational radii built from a fixed number of multiplicatively independent generators are obstructed, even if their valuations are carefully balanced to keep all real radii in a bounded annulus. For example radii formed from arbitrary powers of2 and5, combined with the rotation(3+4i)/5, lie in a group of bounded rank. Adjusting the powers to pack many 5-adic valuation classes into [1,2) cannot produce a few-distance construction in this family.

### A necessary growing-rank condition

The numerical constant from the external theorem is enormous and is not intended as a practical estimate. Nevertheless it gives an asymptotic necessary condition.

If a balanced construction had
  |Delta|<=epsilon_n n/sqrt(log n), epsilon_n->0,
and one color lay in a rank-r_n group, then
  18^9(r_n+1)
    >=(1/2)log log n+log(1/epsilon_n)-log3
for all sufficiently large n. Thus uniformly bounded rank is impossible, and a successful construction must introduce growing multiplicative complexity.

## 7. Relation to the other polar-grid obstructions

This theorem applies to arbitrary subsets but retains a rank-dependent constant.

The fixed algebraic-unit polar-grid proof permits arbitrary rational radii, whose multiplicative rank may grow, but fixes the unit and uses complete adjacent blocks.

The cyclic angular-grid proof gives a uniform constant for arbitrary rational radii and every cyclic order, again for complete adjacent blocks.

The rational trace-radius proof treats a specific radius family uniformly in the rational rotation.

These are complementary scope restrictions. None establishes the required lower bound for arbitrary balanced planar point sets, and no conclusion about the full Erdos661 theorem is made.
