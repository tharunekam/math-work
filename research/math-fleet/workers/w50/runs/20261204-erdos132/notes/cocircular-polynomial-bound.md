# Polynomial bounds for an arbitrary circle in the Erdős 132 problem

Let A be a planar n-site set. Write D for its number of distinct positive distances, R for the number achieved by at most n unordered pairs, and h for its number of sites on a specified circle of positive radius. We obtain

    R ≥ h/2 − O(n^(4/5)(n/h)^(8/5))       whenever h ≫ n^(7/8),

where this use of ≫ means h/n^(7/8) tends to infinity. In particular, if h/n^(12/13) tends to infinity, then R≥h/2−o(h). The constant is absolute. This concerns arbitrary angular positions and arbitrary sites elsewhere. The separately recorded finite-rank argument gives an additive constant at fixed density; this bound extends to a polynomially smaller circle. The arguments are on paper; the unconditional all-n conjecture remains open.

## Input and exact finite inequalities

Dwij Mehta's independently checked proof of the second Erdős 132 assertion contains a finite convex-graph bound with constant 16. Its method is credited there to Elekes, Nathanson and Ruzsa, and to Ruzsa, Shakan, Solymosi and Szemerédi. Given finite real sets X,Y,U,V, a strictly convex or concave graph on an interval, and T selected x ∈ X for which f(x) ∈ Y, put P=|X+U| |Y+V| and N=|U| |V|. Then TN≤16((PN)^(2/3)+P+N). One may use supersets of X+U and Y+V. The explicit convex bound is RareDistances.ENRElem.enr_convex; the concave case follows by replacing f,Y,V by their negatives. The angular comparison and use of internal ring palettes plus a mixed palette also occur in Mehta's proof of no_heavy_circle; the bounds in h and n below result from keeping the parameters throughout. Sources:

- https://github.com/dwijm12/erdos-132/blob/83ad87b6d1ca47cb606b9518ca75f7042833d17f/part-2/lean/RareDistances/ENRElem.lean
- https://github.com/dwijm12/erdos-132/blob/83ad87b6d1ca47cb606b9518ca75f7042833d17f/part-2/lean/RareDistances/CircleAuxMain.lean
- https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/47615813496/job/145975592466

Each frequent label costs at least n+1 pairs, so D−R < n/2 for n≥1. We may suppose D≤n because the conclusion R≥h/2 already holds if D>n. Fix the center o. For a positive radius r and a noncentral p of radius t, consider the positive distances from p to the sites on r. Its squared lengths have the form r²+t²−2rt cos θ.

Compare two such palettes, with ring populations u,v>0. Assume their unordered pairs of radii {r,t} with multiplicity differ. The constant and amplitude cannot both agree, since agreement fixes the positive sum r+t and the product rt. The number of common labels is at most

    T(u,v) = 8192 [ n^(4/3)/(uv)^(1/3) + n²/(uv) + 1 ].

Indeed choose one pair of angles yielding each matched label. Fold both angles to [0,π], splitting the selected pairs according to their two reflection signs, then split the input angle into at most three strictly convex or strictly concave branches of y=acos(a+b cos x). Here b>0 and (a,b)≠(0,1). The derivative-sign computation is in regular-core-torsion.md. The domain before splitting is an interval on [0,π]. Isolated boundary solutions can be counted directly; a singleton is also a valid convex domain. In each sign choice the selected X is contained in a translated or reflected copy of the u original angular lifts, possibly with an integral 2π shift chosen consistently on that half; equivalently lift *relative to its pin* on a half-open circle and then take the prescribed sign. Choose U as the negative of all u of those correspondingly signed lifts, and similarly V from the other ring. Distinct differences of elements of that full lift represent ≤2D+1 residues modulo 2π (each nonzero chord gives at most two angles). Each residue in an interval of width 4π with open endpoints has at most two representatives, so |X+U|,|Y+V|≤4n+2. Thus P≤36n², and the convex inequality on at most 12 patches, with (36²)^(1/3)<11, proves the displayed estimate. The use of differences of the same angular set is essential.

Let q=ceil(4n/h), assuming h≥2. If at least q positive radii other than the core radius occur, choose one site from each. Each of their palettes pinned to the h-core has ≥ceil(h/2) labels, by intersection of two circles, and each pair shares ≤T(h,h) labels. Consequently

    D ≥ qh/2 − binom(q,2) T(h,h).

In particular, if the right hand side exceeds n, at most q positive radii occur including the core. When h/n^(7/8)→∞ the collision term is O(n^(10/3)h^(−8/3)+n⁴h^(−4)+n²h^(−2))=o(n), so this criterion applies.

Write M for any upper bound on the number of positive radii. If all sites except possibly the center lie on the core circle, its ≥floor(h/2) chords are rare except possibly for the center radius, by the degree-two bound. Otherwise take an off-core, noncentral point p. For an integer 1≤s≤h take (i) its ≥ceil(h/2) lengths to the core, and (ii) one pinned internal chord family on every ring of size h_i≥s. The second families have at least (h_i−1)/2 positive labels each. The first uses two distinct radii and the remaining ones each use a single repeated radius. Thus the pairwise intersection bound is T(s,s). Rings smaller than s contain at most M(s−1) sites in total, and there may be one site at the center. By pairwise inclusion-exclusion and D−R<n/2,

    R ≥ h/2 − (Ms+1)/2 − binom(M+1,2) T(s,s).

This exact inequality is valid at any n with the specified rings and radii bound. For the asymptotic statement choose M=q=O(n/h) and s=ceil(n^(4/5) M^(3/5)). The condition h/n^(7/8)→∞ ensures s≤h eventually. The contributions Ms and M² n^(4/3) s^(−2/3) are O(n^(4/5) M^(8/5)), M² n²/s² is O(n^(2/5) M^(4/5)), and the remaining term M² fits the first error. Dividing by h shows that h/n^(12/13)→∞ suffices for relative error o(1). No numerical assertion about the first unresolved finite cardinality is implied.
