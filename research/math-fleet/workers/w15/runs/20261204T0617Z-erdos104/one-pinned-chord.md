# A single locally constrained chord controls rich circles

For every p in an n-point planar set P choose a rank-at-most-r multiplicative subgroup Γ_p of the unit circle and a union A_p of at most L≥1 of its cosets. Call p→q admissible if |p−q|²=2−g−g⁻¹ for some g in A_p. Then the number of unit circles containing three distinct points of P and **at least one admissible arc** is at most

    C L exp(C(r+1)) n^(5/3).

An arbitrary number of further contacts can lie on the circle. Each circle may choose its own arc and either endpoint may be its tail. The angular groups can vary without any bound on their collective rank.

## Pairs sharing a heavy circle

Use the incoming three-anchor bound in pinned-chord-spectrum-inverse.md. As in pinned-angular-doubling-and-additive-residual.md, discard arcs whose two endpoints both lie on a unit circle containing at least ceil(3√n) sites. The number of surviving arcs is O(L exp(C(r+1)) n^(5/3)). Every such arc supports at most two actual circles.

Assign every remaining qualifying circle to one heavy circle S containing its selected admissible arc p→q; charge the heavy target circles themselves separately. Let s be S's occupancy. Translate S to center zero. The other possible unit circle through its distinct contacts p,q has center p+q. Its chosen third contact z is outside S, since a third common point determines S itself. Thus

    |z−p−q|=1,        |p|=|q|=1.

For a fixed ordered pair (p,z) there are at most two possible q, using the intersection of the unit circles with centers zero and z−p. These centers differ because z lies outside S while p lies on S. Form a bipartite graph with tails p on S and heads z outside S. Keep one representative from the at most two assigned target circles per arc (p,z). Different retained arcs correspond to different target circles, by the initial assignment of just one (p,q,z) per target. In particular three distinct tails p_i at the same z give three distinct centers c_i=p_i+q_i. They lie on the unit circle centered at z, so are noncollinear. The admissibility condition puts q_i in one of at most 2L cosets of Γ_(p_i), since q_i/p_i and its inverse are the ratios for this chord.

## Rational functions of modulus one

Fix the distinct anchors p_1,p_2,p_3 on S and one coset at each. Write q_i=a_i g_i with |a_i|=1 and g_i in Γ_(p_i). The unknown z is the circumcenter of c_1,c_2,c_3. In complex coordinates solve the two linear perpendicular-bisector equations for Z=z and W=conj(z) with Cramer's rule. Denote by D the determinant. The coordinates of c_i and their conjugates are the Laurent polynomials p_i+a_i g_i and conj(p_i)+conj(a_i)g_i⁻¹. Hence Z and W are rational Laurent functions with fixed degree and bounded support in their numerators and denominators, independently of all anchors and groups. The three requirements (Z−c_i)(W−conj(c_i))=1, after clearing denominators, are Laurent polynomial equations of fixed support. Retain actual tuples only at D≠0. The finite-rank unit-equation argument in chord-spectrum-unit-circle-bound.md covers their solutions by at most exp(C(r+1)) connected torus translates for each coset choice, on which the cleared equations hold identically. Each translate considered contains an actual unit tuple with D≠0. A translate on which Z is constant contributes at most one z.

On a translate where Z varies, fix any actual tuple. Using it as basepoint, choose a monomial one-parameter curve on the translate through it at t=1, keeping Z nonconstant: separate the characters in the nonzero Laurent polynomial numerator of Z−Z(1), after writing the rational functions in torus coordinates. The denominator is already nonzero at t=1. Along this curve write c_i(t)=p_i+b_i t^(k_i), |b_i|=1. On the unit circle away from the finitely many zeros of D, W is conjugate to Z by uniqueness of the bisector solution and the cleared equations give |Z−c_i|=1. Therefore each F_i=Z−c_i is a nonzero rational function with the identity

    F_i(t) conj(F_i(1/conj(t)))=1

as rational functions. Its zeros and poles away from zero and infinity are paired under reciprocal conjugation with equal multiplicities. It has no genuine pole or zero on the unit circle. All the differences F_i−F_j are Laurent polynomials, so the F_i have identical finite nonzero poles, including their orders and principal parts. By the reciprocal relation their finite nonzero zeros and orders also coincide. Consequently F_i/F_j=d t^h with |d|=1 and integer h. At a common finite nonzero pole ξ this quotient has limit 1, since its two leading principal-part coefficients agree. Because |ξ|≠1, d ξ^h=1 forces h=0 and d=1. This would give F_i=F_j and c_i=c_j identically, contradicting distinct centers at t=1. There is no such pole.

It follows that Z, and thus each F_i, is a Laurent polynomial. A Laurent polynomial of constant modulus one is a single monomial of unit coefficient, by the same zero/pole relation. Write Z_0 for the constant coefficient of this one-variable restriction. At any anchor p_i≠Z_0, the nonconstant Laurent polynomial Z−p_i is the sum of two unit-coefficient monomials (q_i and F_i), and its constant coefficient is nonzero. Exactly one term must be constant and the other nonconstant. Thus Z=Z_0+β t^m with |β|=1, m≠0, and |Z_0−p_i|=1 for every anchor other than Z_0. There is at least one such anchor because the anchors are distinct. In particular the original z=Z(1) lies on a unit circle S′ which contains each of the three anchors or has it as center. The possible S′ are determined by the anchors, independently of the chosen component or curve.

## Counting the stars and the resulting inverse statement

Across all choices for the three cosets, the non-geometric exceptions number Q≤L³ exp(C(r+1)). Since the anchors are all on S but z is outside S, any candidate S′ that can contribute must have one of the anchors as its center: otherwise all three anchors lie on S′ and force S′=S. For a given center anchor the other two must be the two intersections of S and the unit circle about it. Therefore at most s anchor triples admit such a second candidate. Each costs at most n outside sites. With d_z the in-degree in the representative bipartite graph,

    Σ_z binom(d_z,3) ≤ Q binom(s,3)+sn = O((Q+1)s³),

because s≥3√n. Hölder yields O(n+(Q+1)^(1/3)n^(2/3)s) arcs; multiply by two to restore the possible two circles per arc. There are O(√n) heavy circles in all and their occupancies sum to O(n). This proves the claimed count.

In particular the joint additive/angular inverse from pinned-angular-doubling-and-additive-residual.md can keep **both endpoints in the same additive residual**. Choose just one ordered pair of residual contacts on each of the δn²−o(n²) surviving rich circles and let E_p be the set of distinct chosen heads. Now every E_p is a subset of R. A circle with a covered designated arc counts toward the one-arc theorem; each uncovered arc accounts for at most two circles. Its per-pin minimization and hereditary angular-doubling argument apply with no change to the constants. This is a necessary condition on a quadratic-density example; a contradiction for general planar sites remains open.
