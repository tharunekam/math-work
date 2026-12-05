# An infinite family of fixed even offsets, including q+2^L+2^(2L)

Let s=2^L with L≥1 and let c>1 be odd. Assume that c divides s+1, or that c is a proper divisor of s−1. For fixed h=sc and q=2^m the monomial x^(q+h) on GF(q²) has differential uniformity at least six for every sufficiently large m, regardless of parity. In particular this holds for every fixed positive L and the cubic support q+2^L+2^(2L). An explicit sufficient condition is q≥[2h(h−2)]^4.

## Base pairs

Put b=h+1. It is not a Gold exponent since c>1. If b were a Kasami exponent 2^(2k)−2^k+1, its exact binary valuation at b−1 would give k=L and c=s−1. That case is excluded by hypothesis. The classification of exceptional APN monomials therefore gives an absolutely irreducible F₂-factor of the off-pair curve

    [H_b(X)+H_b(Y)]/[(X+Y)(X+Y+1)] =0,
    H_b(X)=(X+1)^b+X^b.

Here both inputs and their translations by one lie in the ground field. This is the proven weaker irreducible-factor assertion in Hernando and McGuire, “Proof of a conjecture on the sequence of exceptional numbers, classifying cyclic codes and APN functions,” arXiv:0903.2016, sections 2.2–2.3, Conjecture 4′ and Lemma 3. It only requires one geometrically integral factor. Its degree is at most h−2 and its function field embeds in the full splitting field of H_b(X)=y. The output y is nonconstant.

A relative-trace-one input x∈GF(q²) has third pair output F(T)=T P_(h−1)(T), where T=x²+x and P_i(x²+x)=x^i+(x+1)^i. We need the cover F(T)=y with an extra lift U²+U=T+η for ground-field η of absolute trace one. The polynomial F is separable and has degree h/2. We prove that its full normal closure with all such lifts is geometrically disjoint from the base H_b closure.

## Finite common inertia

Write B(x)=H_b(x) and G(x)=F(x²+x). One has G=B+H_h, and both derivatives equal H_h=H_c^s. The nonzero finite critical points are exactly those x for which λ=x/(x+1) is a nonidentity cth root of unity. The polynomial H_c has simple roots, so each derivative has order exactly s at such x. The passage from x to T is unramified at all finite points. Both maps have the same branch value at a common critical point, since H_h vanishes there.

Fix such a point x and let C=x^h=(x+1)^h. Both local expansions lack terms of positive order below s. The coefficients of the order-s term in B(x+z) and G(x+z) are, respectively,

    C [x^(1−s)+(x+1)^(1−s)],
    C [(x+1)x^(−s)+x(x+1)^(−s)].

The first vanishes precisely when λ^(s−1)=1, and the second precisely when λ^(s+1)=1. The coefficient of order s+1 is nonzero in both, since the derivative vanishes to exact order s. Consequently at every finite critical value one map has only tame points of index s+1 among its ramified sheets, and the other has only index-s points of different exponent s. Indeed all labels lie in the chosen group μ_(s+1) or μ_(s−1), whose intersection outside 1 is empty. Unramified sheets create no additional inertia.

For a local polynomial of the latter type, write t=A z^s+B z^(s+1)+... with A,B nonzero. Over the local root field k((z)) with algebraically closed k, make the tame extension adjoining z^(1/(s−1)). To find all roots near z, substitute z+z^(s/(s−1))W, subtract the first equation, and divide by z^(s²/(s−1)). The reduction is A W^s+B W, which is separable with s roots. Hensel's lemma therefore embeds the local normal closure in this tame extension of the root field. Its total order divides s(s−1); after the tame base extension at the branch value of degree s−1 its remaining Galois group is a 2-group. This also holds for the compositum over all the index-s points at one value. The other cover is tame of index dividing s+1. Its inertia thus has trivial intersection as a common quotient with the first local normal closure. All Artin–Schreier lifts on the trace side are étale at finite places because the tags T are integral there.

## Infinity and the joint component

The base H_b closure at infinity has maximum upper ramification break at most 1/c. In the local normal form of INTEGER-FULL-FIBRES.md (a79f7e3dd05fcc4c33e04ace9fa4f7887dde2f71), the tame cth root of y is followed by an elementary Artin–Schreier extension whose nonzero characters have simple poles. Its single positive break over the tame extension is one, hence over the original base it is 1/c. This bound persists under quotients.

The intersection of the two geometric normal closures is a Galois cover unramified at all finite places. It cannot be nontrivial. Indeed if a degree-d geometric Galois cover is branched only at infinity of local inertia order e and upper break at most U<1, its local different divided by e is at most (1+U)(1−1/e) by the upper numbering integral. This is strictly less than 2(1−1/e) for e>1, so Riemann–Hurwitz gives 2g−2<−2d+2d(1−1/e)≤−2. In the everywhere-unramified case Riemann–Hurwitz gives the same impossibility directly. Here c>1. Therefore the two full normal closures are geometrically disjoint.

F(T) defines a connected cover; adjoining a root of U²+U=T+η is geometrically irreducible over its rational T-line by the simple pole of T. Hence the selected base-pair curve and this trace cover have a geometrically integral fibre product over the ground field. In affine variables X,Y,T,U one uses the degree-(h−2) base-pair component equation, F(T)=H_b(X) of degree h, and U²+U=T+η of degree two. Bézout bounds the component degree by δ=2h(h−2). At most 3δ places are lost on the two planes X=Y, X=Y+1 and at infinity, and the normalization genus is at most (δ−1)(δ−2)/2. For q≥δ⁴ Hasse–Weil yields a point outside this boundary. The four distinct ground-field inputs are X,X+1,Y,Y+1. If w²+w=η, then U+w and U+w+1 have relative trace one and give the same derivative output. All six are inputs for the original exponent q+h.

The range in c is a sufficient unbounded family, not a classification of the remaining even fixed offsets.
