# A nonlinear chart obstruction at split primes

Fix an odd finite field F of cardinality q and characteristic greater than 3. Let V₁ ⊂ ⋯ ⊂ V_N be a flag with dim V_i = i. Consider a map into three separate linear coordinate blocks

    Γ(x) = (x, Q(x), C(x)).

Here Q is any vector-valued quadratic form and C is any vector-valued homogeneous cubic polynomial map. All vector spaces and dimensions below are over F. Suppose the graph on V_N is B₃ in the additive vector group, with equality of sums of three terms implying equality of multisets, repetitions allowed. No algebra structure on the parameter space, multiplication on the output space, or simultaneous diagonalization of the forms is assumed.

## The quadratic form has a nonsingular polarization

Padding a two-term sum by the same graph site gives B₂. Comparing the pair at u,−u with that at v,−v shows Q(u)=Q(v) only when u=±v. Write B(x,y)=(Q(x+y)−Q(x)−Q(y))/2. If B(x,y)=0 then Q((x+y)/2)=Q((x−y)/2), so x=0 or y=0. In particular each single nonzero argument makes B injective in the other one.

Put W_i = span B(V_i,V_i) = span Q(V_i), w_i=dim W_i, and e_i=w_i−i≥0. For any i,r with i+r≤N and i+r>w_i,

    r(w_(i+r)−w_i) ≥ i.                                      (1)

In fact, choose r complement basis vectors u_j. The joint linear map on V_i taking v to the r residues B(u_j,v) modulo W_i has kernel of dimension at least i−r(w_(i+r)−w_i). A nonzero v there would send all of V_(i+r) injectively into W_i under B(·,v). This contradicts i+r>w_i. This argument applies also to a nonsymmetric nonsingular bilinear map on two copies of the same flag, with W_i the whole bilinear image span.

Now suppose e_j≤E for all j in the short window [i,i+E+1]. Take r=e_i+1. Then i+r=w_i+1 and w_(i+r)−w_i≤E+1. By (1), i≤(E+1)². In particular a flag of length N with e_j≤E everywhere has N≤(E+1)(E+2). More locally, every terminal window [N−E−1,N] with N>(E+1)(E+2) contains some j with e_j>E. The kernel contradiction, this localized estimate, and its finite-horizon consequence have independent Lean declarations in BilinearFlagJump.lean. The rank-nullity and graph deductions in this note are written proofs.

## Split primes force superconstant redundancy in the whole graph

Suppose F contains a primitive cube root ω. The triple at x,ωx,ω²x has sum (0,0,3C(x)). B₃ implies C(x)=C(y) only if y belongs to the three-element scalar orbit of x (the zero orbit has size one). Thus c_i=dim span C(V_i)≥i, since at least (q^i−1)/3+1 output vectors are used and q>3. This also proves that C(x)≠0 away from the origin.

Let S_i be the dimension of the linear span of Γ(V_i). Distinct scalar dilations of every x separate its terms of degrees 1,2,3 by an invertible Vandermonde matrix. The coordinate blocks are separate, giving S_i=i+w_i+c_i≥3i+e_i. Consequently for every integer E and N>(E+1)(E+2), some j in [N−E−1,N] satisfies

    S_j ≥ 3j+E+1.                                             (2)

For example, E=⌊√N⌋−2 applies for all N≥4. In any infinite flag the excess S_j−3j is thus unbounded, and exceeds √j−O(1) along a subsequence. This conclusion already holds at a fixed split prime such as 7. The argument uses separate homogeneous blocks: an arbitrary degree-three embedding need not have this property.

## Integer rank price and partial retention

Specialize to a prime field F_p, p≡1 mod 3, and a single injective linear coordinate system into digit vectors (finite support, no repeated places), with least significant digit at place zero. Encode canonical representatives 0,…,p−1 in any integer radix b≥p. The number of available varying digit positions below place k is k. An s-dimensional span needs at least s active positions; hence some graph site has integer code ≥b^(s−1).

The same conclusion holds if the retained sites have parameter density strictly greater than 3/p in every prefix V_i: every linear form on the graph that vanishes on the retained set vanishes on its full span. Indeed the pullback is a polynomial of total degree at most 3 and a nonzero such polynomial on V_i has at most 3p^(i−1) zeros (the elementary polynomial zero bound). We assume the full graph has the stated vector B₃ property; mere retention of a B₃ subgraph is a different assumption.

If the retained V_j sites exhaust the first n_j sites of the increasing integer row, then n_j≤p^j, and at the indices from (2),

    a_(n_j) / n_j³ ≥ b^(3j+E) / p^(3j) ≥ p^E.

Indices grow without bound for positive retention on an infinite flag. In particular the integer counting-function/cube-root liminf is zero: take N'=a_(n_j), at which exactly n_j sites have appeared, and use the displayed price. This inference only uses the stipulated order of prefixes. A finite chart also pays the same maximal prefix price through level N. Whether the encoded integer row is B₃ must be established by its construction; an ordinary radix can have carries. The estimate applies even before any extra radix space is allocated to prevent them.

## A different all-characteristic constraint on the cubic block

For any F of characteristic greater than 3, compare the triples at x,y,−x−y and at their negatives. Their linear and quadratic coordinates agree. If C(x)+C(y)−C(x+y)=0 then their cubic coordinates agree as well. A multiset of three vectors stable under negation must contain zero, so x=0, y=0 or x+y=0. Conversely these three linear subspaces do give zero. In coordinates on V_i² the equation is a system of c_i homogeneous cubics. Its exact number of zeros is 3q^i−2 for i≥1, nonzero modulo the characteristic. Chevalley–Warning therefore forces

    3c_i ≥ 2i.                                               (3)

This last step also follows by the finite-field monomial proof: sum the zero indicator ∏_l (1−P_l^(q−1)) over F^(2i). Every monomial in that product has degree at most 3c_i(q−1). If 3c_i<2i, at least one coordinate exponent is below q−1 and its sum over F vanishes in F, including exponent zero. Equations (1) and (3) hold without a cube root of unity. They leave open whether the full excess in (2) must diverge for an arbitrary nonsplit chart.

## Relation to Erdős 41

These bounds exclude bounded cubic price in nested, prefix-respecting split-field graphs even for unrelated quadratic and cubic coordinates. An arbitrary integer B₃ row need not admit any such parameter flag or polynomial coordinates. This is a conditional class for the original liminf problem, and no unrestricted Lean declaration is asserted.
