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

## From small blockers to an avoiding set

For 2 ⇒ 3, apply 2 on each box with εₘ = 2⁻⁽ᵐ⁺²⁾, whose sum is 1/2. For 3 ⇒ 1, the compact set E = [0,1] ∖ ⋃ₘ Uₘ has measure at least 1 − Σₘ |Uₘ| > 0. Every (a,b) with a ≠ 0 lies in Bₘ for some integer m, and the corresponding finite Fₘ contains a point whose image belongs to Uₘ. Thus its entire affine image of A cannot lie in E. This is the argument underlying canonical reduction R3. The additional implication in this note uses the boundedness of A to get a *single* interval J for the entire pattern and box.
