# Bounded patterns and one-box blocker costs

Let A be a bounded subset of ℝ. Write Bₘ for the closed parameter set

    {(a,b) : 1 ≤ m|a|, |a| ≤ m, |b| ≤ m}.

Write cₘ(A) for the infimum of the Lebesgue measures of open sets U for which some finite F ⊆ A meets U after every affine map from Bₘ. In detail, for each (a,b) ∈ Bₘ there is an x ∈ F with ax+b ∈ U. The following statements are equivalent.

1. Some measurable set of positive Lebesgue measure contains no nonzero affine copy of A.
2. For each m and every ε > 0 there is an open U of measure less than ε and a finite F ⊆ A satisfying the condition in Bₘ.
3. There are pairs (Uₘ,Fₘ) satisfying the conditions on Bₘ with Σₘ |Uₘ| < 1.

The equivalence identifies the precise unresolved construction in the bounded superlacunary case. A positive lower bound for cₘ(A) for a single m disproves avoidance for that pattern. The finite interval estimate bounds the required number of components at a specified cost. It does not establish a positive lower bound over all component counts.

## From one avoiding set to arbitrarily inexpensive blockers

Shrink the measurable witness to a positive compact K by inner regularity. Every invertible affine image of K still avoids A, since otherwise the inverse map transports a copy back into K. Fix a nonempty Bₘ and ε > 0. Boundedness of A and Bₘ gives a bounded open interval J containing every ax+b with x ∈ A and (a,b) ∈ Bₘ. Choose 0 < δ < min(1, ε/|J|).

Take a Lebesgue density point t of K. There is an interval I centered at t with |I ∖ K| < δ|I|. The increasing affine bijection T mapping I onto J multiplies measure by |J|/|I|. As endpoints have measure zero, open intervals can be used throughout. Set U = J ∖ T(K). This set is open, and

    |U| = (|J|/|I|) |I ∖ K| < δ |J| < ε.

For every (a,b) ∈ Bₘ, avoidance by T(K) gives some x ∈ A with ax+b outside T(K). The choice of J gives ax+b ∈ U. For each x the parameters satisfying this last condition form an open set, by continuity in (a,b). These open sets cover Bₘ. Its compactness yields a finite subcover indexed by F ⊆ A. If Bₘ is empty, empty U and F suffice.

The density theorem used here is available in pinned Mathlib as `Besicovitch.ae_tendsto_measure_inter_div` (see the namespace in `Mathlib/MeasureTheory/Covering/Besicovitch.lean`). The named result concerns balls at almost every point for restricted measure, which suffices since |K| > 0.

## A finite union of intervals is enough on each box

The equivalence is unchanged if each U must be a finite union of bounded open intervals with disjoint interiors. For each parameter p, choose a witnessing x and a bounded open interval Iₚ around ax+b whose closure lies in U. The affine parameters q for which q sends this same x into Iₚ form an open neighborhood of p. Compactness supplies finitely many such neighborhoods covering the box. Their target intervals have a union V ⊆ U, so |V| < ε. The corresponding finitely many source points witness every parameter. Decomposing the finite union into its bounded open components gives intervals whose lengths sum to |V|. Passing to their closures preserves the hitting property and the sum of widths used in the interval complexity bound. The component count is finite for each fixed ε and box and may grow as ε decreases.

The target intervals can have rational endpoints, since such intervals form a basis for the real topology. For a nonempty box, the resulting finite open cover of Bₘ has a positive Lebesgue number. A sufficiently fine rectangular grid therefore verifies the same hitting property throughout each cell intersected with the box. The selected sample points alone would not certify coverage without this neighborhood argument. The source coordinates need not be rational; when they are computable, their interval enclosures can be refined until the strictly open containment on each compact cell is certified.

## From small blockers to an avoiding set

For 2 ⇒ 3, apply 2 on each box with εₘ = 2⁻⁽ᵐ⁺²⁾, whose sum is 1/2. For 3 ⇒ 1, the compact set E = [0,1] ∖ ⋃ₘ Uₘ has measure at least 1 − Σₘ |Uₘ| > 0. Every (a,b) with a ≠ 0 lies in Bₘ for some integer m, and the corresponding finite Fₘ contains a point whose image belongs to Uₘ. Thus its entire affine image of A cannot lie in E. This is the argument underlying canonical reduction R3. The additional implication in this note uses the boundedness of A to get a *single* interval J for the entire pattern and box.

## A Baire-category consequence for the pattern

Consider the Hausdorff metric space of nonempty compact subsets of [0,1]. Its set of nonuniversal patterns is a dense Gδ. Here the varying object is the pattern; universality still quantifies over all Lebesgue-positive measurable target sets. This is a qualitative corollary, with no claim of priority.

For each positive integer m and positive rational ε let V(m,ε) be the fixed-box blocker property in statement 2. This property is open in the pattern. For a witness U,F define on Bₘ the continuous function

    h(a,b) = max over x ∈ F of dist(ax+b, ℝ ∖ U).

The finite set F is nonempty for a nonempty box, and the complement of U is nonempty because U has finite measure. At each parameter some image point lies in U, so h is strictly positive. By compactness h has a positive minimum η. If the Hausdorff distance from A to A′ is less than η/(2 max(1,m)), select for each x ∈ F a point x′ ∈ A′ within this distance bound. Since |a| ≤ m, the image point moves by less than η/2. The points selected from A′ therefore still hit the same U for every parameter in Bₘ.

The fixed-box property is also dense. Construct one positive compact nowhere-dense K inside [0,1] by removing intervals around a dense sequence of rational numbers, of total lengths less than 1/2. A pattern containing an interval of positive length has no nonconstant affine copy in K. Every nonempty compact A ⊆ [0,1] is approximated in Hausdorff distance by the compact relative thickenings {x ∈ [0,1] : dist(x,A) ≤ t}, t > 0. Each contains an interval of positive length. Thus the nonuniversal patterns, and consequently each V(m,ε), are dense. The proved equivalence identifies nonuniversality with the intersection of V(m,2⁻ⁿ) over positive integers m and n, giving the asserted dense Gδ. Finite patterns are universal by the finite-pattern theorem and are dense in this same hyperspace.
