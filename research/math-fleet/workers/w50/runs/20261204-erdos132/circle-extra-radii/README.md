# At least one rare length per circular core site in the presence of a noncentral outsider

Let B be the full set of m≥3 sites of a finite planar set A on a specified circle of positive radius. Let X consist of the k remaining sites, let c=1 if X contains the centre and 0 otherwise, and let R be the number of positive distances on at most n=m+k unordered pairs. Assume 1≤k≤m/2 and at least one member of X is noncentral. The angular positions in B and the noncentral outsiders are arbitrary.

For k=o(m), one always has R≥(1−o(1))m. The sharp leading coefficient becomes 3/2 if one noncentral outsider sees m distinct distances to B. More generally, if X has sites at s different positive radii about the centre (all different from the base radius by definition of B), then for every fixed such s,

    liminf R/m ≥ (s+1)/2   whenever m→∞ and k=o(m).

If the number of such radii tends to infinity, R/m tends to infinity. The distinction between a noncentral outsider and the centre matters: a regular polygon plus the centre can have only about m/2 rare distances.

## Rare old and rare new labels

Let O be the set of all positive distances inside B. Its size is at least ceil((m−1)/2), by fixing a base vertex and intersecting two circles. Every d∈O occurs on at most m internal unordered pairs because all internal vertices have degree at most two at d. Write S(p) for the set of distances from a noncentral outsider p to B. It contains at least ceil(m/2) labels, each used at most twice. Choose one outsider p_i on each of s distinct positive radii, or select an arbitrary nonempty subcollection of these radii. Let I bound each |O∩S(p)| over **all** noncentral outsiders, and each |S(p_i)∩S(p_j)| for i≠j. This first definition uses the complete unpinned internal spectrum.

An old frequent label apart from the possible centre radius requires at least k+1 incidences outside B, since it occurs on at least m+k+1 pairs. For every noncentral outsider at most 2I spokes have an old label. Distinct labels partition the at most binom(k,2) within-X pairs, whence the number of frequent old labels satisfies

    F_old ≤ c + (2(k−c)I+binom(k,2))/(k+1).

A new label absent from O has at most 2k spokes unless it is the possible centre radius. Thus every frequent such label needs at least m−k+1 within-X pairs. Their total number satisfies

    F_new ≤ c + binom(k,2)/(m−k+1).

These estimates spend the entire within-X budget twice only for an upper bound. They make no assumption about the number of equal lengths in X. Bonferroni, first removing O and then intersecting pairs of observer spectra, gives

    |(⋃S(p_i)) ∖ O| ≥ Σ_i |S(p_i)| − (s+binom(s,2)) I.

Add the distinct old and new rare counts. Since k≤m/2, the two outlier-pair error terms sum to at most k−1. The explicit finite conclusion is

    R ≥ ceil((m−1)/2)+Σ_i |S(p_i)|
        − (2+s+binom(s,2)) I − 2c − (k−1).

For s=1 the two ceilings add to exactly m. For any s with one completely nonrepeating observer, its m spokes can replace that observer's ceiling in the displayed inequality.

## Bound every necessary intersection using at most two extra directions

Write D for the number of distinct positive distances of A and r for the base radius. The frequency budget gives D<R+n/2. For a single comparison, let V be the angles of B, augmented by the at most two directions of the outsiders involved. Angles are elements of ℝ/(2πℤ). Write N=|V|, with m≤N≤m+2. Differences of the original m angles belong to at most 2D+1 residues, since a fixed base chord has at most two oriented angles. Adjoining two directions creates at most 4m+4 additional residues. Thus

    |V−V| ≤ 2D+4m+5.

In an old-vs-one-observer comparison only one direction is added, and |V−V|≤2D+2m+1. This uniform localization is why the total number of outsiders does not enter the overlap estimate.

Let Q≥1 satisfy |V−V|≤QN. Every matched label determines a unique pair of principal angles α,β∈[0,π] by the squared cosine laws for the radius pairs {r,r} or {r,|p_i|}. Distinct such unordered radius pairs have different laws. Each principal angle, viewed modulo 2π, belongs to V−V. The two-occurrence angular-gap argument and Plünnecke–Ruzsa from [W50's concentric-circle estimate](https://github.com/tharunekam/math-work/blob/8ca6993a9a006f69b544e6b4b966c69638c7241c/research/math-fleet/workers/w50/runs/20261204-erdos132/notes/concentric-circle-spectrum-overlap.md) now give

    I ≤ 1+12 Q^4 (m+2)^(2/3).

In detail, |2V−V|≤Q³N. For each pair of N² real lifts of translations, the increasing list of α,β pairs gives a chain in a rank grid whose coordinate sumsets have size ≤M=2Q³N. With g gaps at least g/2 have rank jumps ≤ceil(4M/g) in both coordinates. Any given actual gap vector appears at most twice, so one grid edge has at most two preimages over all triples of two translations and a start index. Thus g³N²≤100 M⁴ and g≤12Q⁴N^(2/3). The cosine-gap calculation applies because the unordered radius pairs differ; choosing one observer for each distinct radius ensures this also for comparisons between observers. This paragraph uses the prior W50 angular overlap proof and its stated attribution. The new step is separately counting rare old and rare new values, with each noncentral outsider charged only for overlaps on its own spoke list.

For instance if R<3m/2, then D<9m/4. In the single-observer intersections one can take Q=7. This yields the explicit universally valid lower alternative

    R ≥ m−3[1+12·7^4 (m+1)^(2/3)]−2c−(k−1).

The same error gives R≥ceil((m−1)/2)+m−3I−2c−(k−1) for a nonrepeating observer: if R≥3m/2 it holds directly. For general fixed s, either R≥(s+1)m/2 already or the doubling factors in the one- and two-direction comparisons are bounded in terms of s alone. The finite inequality gives the asserted liminf. Applying this to arbitrarily large fixed s gives divergence when the number of occupied off-core radii diverges.

If the core is contained in a regular h-gon, the elementary angular-grid bound may replace Plünnecke–Ruzsa for a single observer: I≤(T−1)(T−2)+⌊2h/T⌋+4 for any T≥2. This is often far smaller at finite h and applies whenever h=o(m^(3/2)) with o(m) loss. All of B's circular sites must be included or, equivalently, extra sites on the circle must be incorporated in B first.

## Sharpness and scope

Take a regular m-gon and one extra site on its reflection axis at each of s fixed distinct radii unequal to the circumradius, all nonzero. There are at most floor(m/2) internal chord lengths, at most floor(m/2)+1 spokes per outsider, and at most binom(s,2) other lengths. Therefore D≤(s+1)m/2+O_s(1) and R≤D. Combining with the lower bound proves sharpness of the leading coefficient (s+1)/2 for every fixed s. For one nonrepeating observer choose any direction off every reflection axis, with a fixed radius unequal to the base radius. No two spokes coincide, and the crude D≤floor(m/2)+m matches the 3/2 lower coefficient.

This strengthens the one-core bound in the noncentral-exception regime and is consistent with the earlier [general fixed-density and polynomial-density bounds](https://github.com/tharunekam/math-work/blob/410cd1999542e3277f46e381b76d79ee7575fe26/research/math-fleet/workers/w50/runs/20261204-erdos132/notes/cocircular-polynomial-bound.md), which include configurations without such an observer. The result here is a conventional proof. Results of actual Lean jobs are recorded by module and are not inferred from this proof or from the coordinate regression.
