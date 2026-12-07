# Four-point lines in a product of two arbitrary configurations

Let P and Q be finite sets of sizes p and q in finite-dimensional real affine spaces. Assume no five points of either factor are collinear. Write t(P) for the number of four-point lines of P. For each such line consider the affine equivalence class C of its four points along that line. Put t(P,C) for the number with class C and h(C) for the order of the affine symmetry group of a representative of C. Then h(C) is either one or two, with two precisely for centrally symmetric four-point sets.

## Exact identity

    t(P × Q) = q t(P) + p t(Q) + ∑_C h(C) t(P,C) t(Q,C).

Every line in the product has at least one nonconstant, injective coordinate projection, so it has at most four product points. The terms q t(P) and p t(Q) count lines with a constant projection. A four-point line with both projections nonconstant projects onto four-point lines in the factors. Its points define an affine bijection between their four-point subsets, and the line itself is the graph of the extended affine map on their one-dimensional affine spans. Conversely each such bijection gives one product line. Between two equal shapes there are exactly h(C) such maps, obtained by composing one fixed identification with each self-bijection. Unequal shapes have none. Different bijections give different graphs.

## Uniform bound when both factors grow

Write α=1/132 and L(x)=(log(2+x))^α, using the dimension-independent affine ratio estimate in AFFINE-RATIOS.md. Any one shape C has a representative with four ordered coordinates. Take its two extreme points and one specified interior point. The resulting affine ratio λ is in (0,1). Any copy of C in P admits an ordering realizing that same λ, even if the affine identification reverses order. A chosen ordered extreme pair determines its line, hence

    t(P,C) ≤ C₀ p²/L(p).

The constant is independent of the shape and ambient dimension. One can also reduce to the planar case by a linear map from the factor to the plane preserving injectivity and collinearity of all its triples. Such a map preserves affine ratios on all spanned lines. Pair-counting gives 12t(P) ≤ p(p−1), since each four-line uses 12 ordered pairs of distinct points and different lines use disjoint ordered pairs. Apply the analogous bounds for Q. For p,q≥1,

    t(P × Q)/(p²q²)
    ≤ 1/(12q) + 1/(12p) + C₀/(6 L(max(p,q))).

For the last term, bound t(P,C) uniformly when p≥q, sum t(Q,C) over C, and use h(C)≤2. Reverse P and Q if q>p. Thus the four-line density tends to zero whenever min(p,q) tends to infinity, even without any bound for the overall four-line density of either factor separately.

The identity uses only the uniform bound for one shape. Consequently the stronger ratio estimate derived in convex-progression-bound.md from Raghavan's v2 preprint replaces the last term by O(exp(−c√(log M)/log log M)) for M=max(p,q) sufficiently large. The derivation using the published torsion-free Bogolyubov–Ruzsa theorem gives O(exp(−c(log M)^(1/5))) as an alternative.

If X⊆P×Q with |X|≥δpq, any four-point line of X already contains four ambient points, and the ambient product is five-free. Hence t(X)≤t(P×Q), and its bound after division by |X|² is at most δ⁻² times the displayed factor. This proves the H2 conclusion for positive-density subsets of these products if both factor sizes diverge. It also allows a density δ tending to zero, provided the displayed factor is o(δ²). A generic planar projection of the finite ambient product preserves the four-point lines exactly. These results concern actual Cartesian products and their subsets and projections; there is no assertion that every five-free configuration has such a representation.

As a check on constants, for the side-four d-cube compared with a side-four one-dimensional factor there is one centrally symmetric shape, t(Q)=1, and the identity gives t([4]^(d+1))=6t([4]^d)+4^d.
