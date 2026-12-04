# A positive-density line forces at least n minus a sublinear error in distinct distances

Fix 0<α≤1. For any n-point planar set A with at least αn collinear points, its number J of distinct positive distances and its number R of lengths of unordered multiplicity between 1 and n satisfy

    J ≥ n − O_α(n^(2/3)),       R ≥ n/2 − O_α(n^(2/3)).

The first inequality is sharp in its leading coefficient, as an equally spaced set on a line has n−1 distances. The second inequality gives the half-linear lower bound. No claim is made here that one half is the best coefficient for R under the positive-density-line hypothesis.

Take J≤n; if J>n both inequalities already follow, using R≥J−n/2. Rotate the line to be horizontal. The hyperbola incidence proof in positive-density-line.md shows that for n large enough in terms of α there are only r=O_α(1) occupied horizontal rows: otherwise sufficiently many anchors of distinct absolute heights above the chosen dense row yield more than n lengths. The same note's distinct-gap lemma applies to all rows regardless of occupancy. Two different nonnegative vertical gaps give length sets overlapping in at most O_r(n^(2/3)) lengths. These steps are uniform for all J≤n; they do not require R=o(n).

Write n_i for the number of points on the row of height y_i. Let V be the set of all nonnegative vertical gaps between rows, including 0. For v∈V define

    W_v = max {min(n_i,n_j): |y_i−y_j|=v}.

For a pair giving this maximum, let X_i,X_j be its sets of horizontal coordinates. The set X_i−X_j has at least n_i+n_j−1 distinct signed offsets by the one-dimensional sumset inequality. At a nonzero vertical gap, taking absolute horizontal offsets identifies at most two, and all resulting Euclidean lengths are positive and pairwise distinct. There are at least W_v−1 distinct positive lengths at gap v. This bound also holds for v=0 by taking the heaviest row and pinning at its leftmost point.

For each positive integer q let I_q consist of row heights y_i with n_i≥q. When I_q is nonempty, subtracting its smallest member from each member gives |I_q| distinct nonnegative gaps v with W_v≥q. Thus

    Σ_v W_v = Σ_{q≥1} |{v: W_v≥q}| ≥ Σ_{q≥1}|I_q| = Σ_i n_i = n.

The union of the length sets over V contains at least the sum of their cardinalities minus the sum of pairwise intersections. Since |V|=O(r²), the distinct-gap lemma gives J≥n−O_α(n^(2/3)). The frequent-length pair budget gives the claimed bound for R.

This is a conventional deduction of the two-degrees-of-freedom incidence theorem of Pach and Sharir and the Plünnecke–Ruzsa inequality, with the exact applications detailed in positive-density-line.md. It leaves the unrestricted Erdős 132 theorem open.
