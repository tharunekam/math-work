# Exact mixed-grid probability with repeated sums from full common fibers

Research-only W163, generation 5. This resolves one noninjective sum regime from the binary lift notes, not the asymptotic root.

## Theorem

Let W be a finite binary vector space, H≤W, h=|H|, and let A,B be nonempty unions of H-cosets. Write I=A/H, J=B/H, a=|I|, b=|J|. Assume that I×J→W/H, (i,j)↦i+j, is injective. The old direction-plane triple template restricted to A and B is internally compatible (zero four-face parity). Extend the template by a uniform independent graph g on W as in the one-coordinate lift.

Then the probability that the split set with projections A,B is compatible is exactly

    2^(-E+abh-1),
    E=b binom(a,2) h² + a binom(b,2) h² + ab binom(h,2).

This is not the injective-sum formula on the actual vertex counts ah,bh: the sum map has precisely h-to-one fibers. No assumption that A,B admit direction-affine primitives is needed.

## 1. Invariant primitives for periodic compatible restrictions

On S=A or B choose a symmetric zero-diagonal primitive f with triangle sum t, possible by the tetrahedron criterion (fix one vertex). Fix a full H-coset C⊂S and o∈C. By the full-space lemma in affine/README.md, the restriction to C has a direction-constant primitive: a compatible translation-invariant line signing on H is of the form F(d)+F(e)+F(d+e). The difference from f|C is a vertex switch. Extend this switch arbitrarily off C, so f|C is H-invariant.

For k∈H, D_k f(x,y)=f(x,y)+f(x+k,y+k) has zero triangle sum, since the direction-plane template is translation-invariant. Thus D_k f is a vertex cut p_k(x)+p_k(y), with the unique normalization p_k(o)=0. Invariance on C implies p_k=0 throughout C. Composition of translation derivatives and this normalization give

    p_(k+l)(x)=p_k(x)+p_l(x+k).

Choose a representative r of each H-coset in S and set v(r+k)=p_k(r). This is well-defined since the translation action is free. The identity shows v(x+k)+v(x)=p_k(x). Switching f by v therefore makes f invariant under every H-translation. This argument applies even when local direction-affine feasibility has not been established.

Moreover, for any nonzero d∈H, the resulting intra-coset edge profile f(x,x+d) is independent of the H-coset. Indeed for distinct cosets take x,y in them and compare triangles (x,x+d,y) and (x,y,y+d), which have the same direction plane. The cross edges f(x+d,y), f(x,y+d) agree by H-invariance, so f(x,x+d)=f(y,y+d). Within one coset the assertion follows directly by invariance.

Choose such invariant primitives α,β on A,B respectively, and denote their common intra-coset profiles by P(d),Q(d) with P(0)=Q(0)=0. Their triangle sums on any full H-coset are the same old template, so χ=P+Q is additive on H (the cocycle relation on every independent pair; dependent pairs and zero follow from χ(0)=0). In particular χ is a character H→F₂, also when H has dimension zero or one.

## 2. Mixed grid and character descent

Use the grid potential criterion in affine/README.md: compatibility is equivalent to a Boolean potential p on A×B satisfying

    g(a+b,a'+b)=p(a,b)+p(a',b)+α(a,a'),
    g(a+b,a+b')=p(a,b)+p(a,b')+β(b,b').

Under simultaneous translation of both coordinates by k∈H, graph variables are unchanged (2k=0), and α,β are invariant. Therefore the derivative p(a+k,b+k)+p(a,b) is constant on the connected grid. Denote it by λ(k); composition makes λ a character.

Choose a linear complement to H in W, and write each a=(i,u), b=(j,v), u,v∈H, so sum a+b=(i+j,u+v). Injectivity in the quotient implies two grid positions have the same sum if and only if they differ by a simultaneous H-translation. Hence exactly the possible equivariant potentials are

    p((i,u),(j,v))=R(i+j,u+v)+λ(u),

where R is a Boolean potential on the sum image. (The character term vanishes on representatives with u=0.) If k≠0, an edge between sum vertices s,s+k in a single quotient sum coset has both a horizontal and a vertical representation in the grid. The displayed equations give the same graph bit precisely when P(k)+λ(k)=Q(k). Thus λ=χ is forced, including the trivial H case.

Conversely fix λ=χ and arbitrary R. The two equations prescribe consistent graph variables. Indeed if two distinct sum cosets are involved, quotient injectivity uniquely determines the pair of quotient indices at each endpoint; a horizontal representation has the same J-index at both endpoints and a vertical representation the same I-index. They cannot both occur. Within one orientation all representations of the same unordered sum edge are related by a simultaneous H-translation (and possibly reversal), which preserves α or β and potential differences. If both endpoints are in the same sum coset, both orientations occur and their values agree by the forced character identity above. Thus there are no other consistency constraints.

## 3. Count

There are abh distinct sum vertices. Within each of ab quotient sum cosets all binom(h,2) graph edges occur. Two different cosets with equal J-index have all h² horizontal graph edges; similarly equal I-index gives vertical edges. These categories are disjoint, yielding the stated E. All other graph bits on W are unconstrained. The graph of the E variables is connected (it is the image of a connected grid). The assignment R↦g on these edges is affine, and its kernel on differences consists precisely of constant R. There are exactly 2^(abh-1) allowed E-bit assignments. Uniform independent g proves the formula.

For comparison, the injective-grid rank at the actual cardinalities ah,bh is E_grid-ab h²+1 with E_grid=bh binom(ah,2)+ah binom(bh,2). Subtracting the periodic rank E-abh+1 yields

    ab h(h-1)(h(a+b)-3)/2.

For h≥2 this is strictly positive. Thus this repeated-sum regime has *less* first-moment suppression than an injective grid at the same sizes, not more. It is an exact obstruction to gaining from common full fibers alone, and isolates the next regimes: aperiodic collisions or additional collisions in the quotient. The proof does not assert anything about the count of compatible parts or solve the Ramsey endpoint.

## Verification

The independent rank audit uses exact integer GF(2) elimination on the joint graph-variable/potential system with affine right sides. It tested 320 compatible cases with quotient sizes 1–4 and H dimensions 0–3 (arbitrary H-invariant edge profiles across distinct cosets), plus 70 deliberately inconsistent profile or character cases. It processed 1,356,520 equations; all predicted ranks and inconsistencies passed. The audit's assumptions are weaker than those needed to derive α,β from the old template. The general argument is analytic; Lean helpers are separate candidates, not a stock root-checker receipt.
