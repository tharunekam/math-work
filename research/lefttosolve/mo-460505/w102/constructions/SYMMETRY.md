# Symmetry restrictions for the finite Lobachevsky space problem

Let a finite geometry satisfy the four predicates of the registered MO 460505 problem. Write v for its number of points, k for its common line size, and m for its common plane size. Every plane is a proper closed set, since four of the points are in no common plane. At least one plane exists: take two of the spanning points and a third point outside their unique line. The three generators of a plane supply a contained line and a point of the plane off it.

## Point pencils

Let x be a point of a plane P off a contained line l. The k joins of x to points of l are pairwise distinct and contained in P. At least two further lines in P through x miss l. The rest of each of these lines gives k−1 points of P other than x, and the resulting sets are pairwise disjoint. All lines of P through x partition its other points in this fashion. If r is their number, then

    m = 1 + r(k−1),      r ≥ k+2.

For a point y outside P, its joins to different points of P are distinct. Otherwise their common line would lie entirely in the closed set P and contain y. Removing y from the m lines gives disjoint sets, so

    v ≥ 1 + m(k−1).

The same in-plane partition works for each point, so each has the same in-plane degree r. Counting incident point-line pairs in P gives m r = b k, where b is the number of contained lines.

## No doubly transitive point action

Kantor's classification of finite Steiner 2-designs with a doubly transitive action on points gives five possibilities for a nontrivial constant-size linear space.

* In ordinary finite projective or affine spaces a noncollinear triple is contained in a classical plane, which is closed under the ambient lines. Thus its hull is contained there. Through a point off a given line of that hull there is at most one disjoint line inside the classical plane. The same incidence argument applies to each of the exceptional affine planes. For size-two lines all hulls equal their initial sets and no three-point hull admits the required disjoint lines.
* The Hermitian and Ree unitals have k=q+1 and v=q³+1. The pencil bounds give m ≥ 1+q(q+3) and v ≥ 1+qm > q³+1.
* The two exceptional Hering spaces have v=729 and k=9. The bounds give r≥11, m=1+8r, and m≤91. This forces r=11 and m=89. The required nine divides neither 89 nor 11 nor their product, contradicting 9b=89·11.

Therefore no witness admits a group transitive on ordered pairs of different points. This also rules out an ambient unital irrespective of any group action, solely from its parameters.

Source: W. M. Kantor, “Homogeneous designs and geometric lattices,” Journal of Combinatorial Theory A 38 (1985), 66–74, Theorem 1. https://gladstone.uoregon.edu/~kantor/PAPERS/homogeneousdes.pdf

## No doubly homogeneous point action at any line size

The classification of finite 2-(v,k,1) designs with a group transitive on unordered pairs but not ordered pairs leaves ordinary affine spaces over a subfield and Netto triple systems. Only the Netto case could survive the preceding argument, and in this case k=3. The affine cases were excluded above. We give an argument ruling out every Netto system as a candidate. It does not require a classification of Netto subsystems.

In a Netto system of order p^d, the prime p is 7 modulo 12 and d is odd. The points are the finite field K. Fix a primitive sixth root e. It belongs to the prime subfield and satisfies e²=e−1. For distinct a,b and t=b−a, their third point is a+et if t is a square and a+(1−e)t if t is a nonsquare. The root can be chosen to give this convention. Translations preserve the triple system. In particular every affine subspace over the prime subfield is closed, since both coefficients of every join belong to that subfield. Four points span affine dimension at most three, so a four-point generating set forces d=1 or d=3.

The triple 0,1,2 is noncollinear, because its line on 0 and 1 has e as its third point, and e=2 would give 3=0. Let P be its hull. The affine prime subfield is closed, so P is contained in it. The joins of (0,1), (1,2), and (e,1+e) show successively that e,1+e,2e belong to P. There are now three adjacent pairs in P, with lower endpoints 0,1,e. There is always a fourth:

* If 1+e is square, the third point on (0,1+e) is e(1+e)=2e−1. This gives the adjacent pair (2e−1,2e).
* If 1+e is nonsquare, the difference e−2 on (2,e) equals e²(1+e), hence is also nonsquare. The third point is 2+(1−e)(e−2)=1+2e. This gives the adjacent pair (2e,2e+1).

In the first case 2e−1 is distinct from 0,1,e, and in the second case 2e is distinct from 0,1,e. Indeed e is neither 0 nor 1, and 2e=1 would imply 3=0 by e²−e+1=0. Also 1+e is nonzero in characteristic p≥7.

Each lower endpoint plus 1 belongs both to P and to P+1. Hence these two planes meet in at least four points. A common set of four points contains a noncollinear triple since every line has three points. Its hull is a plane inside both, so equality of all finite plane sizes gives P=P+1. Starting at 0 and iterating translation by 1, we obtain all p prime-field elements. Thus P is exactly the prime subfield, and balance forces m=p.

For d=1 this makes the entire geometry a plane, violating the four-point condition. For d=3, fix a line. Every point off it generates one plane together with two points of the line. Distinct planes through the line have no other common point by the same triangle-hull argument. Off-line points are therefore partitioned into sets of size p−3, so p−3 divides p³−3. The identity p³−3=(p−3)(p²+3p+9)+24 gives p−3 dividing 24. Since p≡7 mod 12 and p≥7, the only possibility is 7 (when p=19, the number 16 fails to divide 24; all larger p are too large). A 7-point Steiner plane has three lines through a point, below the five required. This rules out all extension degrees as well as prime order.

Classification source: A. Delandtsheer, J. Doyen, J. Siemons and C. Tamburini, “Doubly homogeneous 2-(v,k,1) designs,” Journal of Combinatorial Theory A (1986). Their classification applies to arbitrary k. https://doi.org/10.1016/0097-3165(86)90033-6

Netto operation: T. S. Griggs, “Steiner triple systems and their close relatives,” Quasigroups and Related Systems 19 (2011), 23–68, pp. 24–25. https://www.math.md/files/qrs/v19-n1/v19-n1-%28pp23-68%29.pdf

Consequently every putative finite witness has at least two orbits on unordered pairs of distinct points under its full automorphism group. At line size three this also excludes flag-transitivity: a flag determines the complementary unordered pair on its line, and every unordered pair determines such a flag. These restrictions allow prospective examples with smaller symmetry groups. They provide neither an unrestricted nonexistence result nor the requested witness.

## Regular elementary-abelian translations in a Steiner triple system

Suppose k=3, the point set is an elementary abelian 3-group V, and all translations preserve the geometry. For any plane P let H denote its subgroup of setwise stabilizing translations. If |H|>3, then P is a single H-coset. Indeed for x,y in P, the translate P+y−x and P both contain the coset y+H. More than three shared points force these planes to be equal. Thus y−x belongs to H for every x,y in P, which is the desired reverse containment.

If all geometric lines are affine F₃-lines, the geometry is AG(V,3) and violates the parallel condition. Otherwise translate one non-affine line to {0,a,b}, with a,b linearly independent over F₃. The triple 0,a,−a is noncollinear by uniqueness of the line through 0 and a. Its plane P is invariant under translation by a, which cycles the three generators, and contains b. It therefore contains both cosets ⟨a⟩ and b+⟨a⟩. For i in F₃, translate the original line by b+ia. Two of the translated points are b+ia and b+(i+1)a and lie in P; the third is 2b+ia, so closure supplies the third row as well. It follows that P contains the nine-point subspace U=⟨a,b⟩. P and P+b share U, so translation by b also stabilizes P. The stabilizer has at least nine elements and P contains zero, so P is itself a vector subspace. Consequently the common size m of all planes is a power of three. The Lobachevsky pencil bound m≥11 gives m≥27.

Moreover, every non-affine prime-field direction a determines this vector plane U_a=hull{0,a,−a}. If a non-affine direction b lies in U_a, the three generators 0,b,−b lie there, giving U_b⊆U_a. Their equal cardinalities force U_b=U_a. Distinct such vector planes intersect in at most a one-dimensional subspace, and any common nonzero direction must be an ordinary affine line. This gives an additional test for proposed translation constructions without imposing any transitivity on nonzero directions.
