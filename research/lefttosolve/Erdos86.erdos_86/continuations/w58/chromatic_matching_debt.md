# Chromatic and weighted matching debt for near-optimal vacancy ratios

Status: written mathematics with independent exact integer replay. This is not a new Lean theorem or a proof of CofinalSparseWitnesses.

Use the notation of face_ratio_stationarity.md. Let delta>0, v>0, lambda=delta/v, and let B cap the excess minus lambda times vacancy of every parity-row replacement of every sampled m-face. Put theta=4B/delta-1 and A_F=delta_F/2-lambda*v_F/4. The local debt d_F=B-A_F is nonnegative and E d_F=theta*delta/4. In a face with positive vacancy use the unordered pair probability weights w_ij=q_ij/sum_{i<j}q_ij. Write E_v for expectation in the vacancy-biased face law v_F/v. Faces with no vacancy have zero contribution in this law.

## Correlated retention by color classes

For a partition of the m directions into c>=2 nonempty classes, let I be the sum of the unordered vacancy weights within classes (the monochromatic vacancy fraction). Retain all rows in a uniformly random floor(c/2)-subset of the classes, or in its complement, with equal probabilities. Every resulting parity replacement is square-free. A direction is retained with probability 1/2. Two distinct classes are both retained with probability (1-rho_c)/4, where rho_c=1/(c-1) for even c and 1/c for odd c. Two directions in the same class are both retained with probability 1/2. Therefore the exact expected excess minus price is

    A_F + lambda*v_F/4 [rho_c-(1+rho_c) I].

Since each individual replacement is below B and the independent half-retention already gives A_F, we get pointwise

    4d_F >= lambda*v_F [rho_c-(1+rho_c) I]_+.

The partition and c may depend arbitrarily on the whole restricted graph. Averaging gives

    E_v [rho_c-(1+rho_c) I]_+ <= theta.                  (1)

For any fixed c>=2 allow empty classes as well; the same computation applies to the c labelled classes. Let tau_c(F) be the minimum monochromatic fraction among all c-colorings (not necessarily proper). Then for even c,

    E_v tau_c >= (1-(c-1)theta)/c,                     (2)

and for odd c, E_v tau_c >= (1-c theta)/(c+1). The positive-part bound (1) is stronger than the mean bound. Random coloring gives tau_c<=1/c. In particular along any small-gap sequence, for every even c=c(theta) with c theta ->0, even an optimal coloring leaves (1-o(1))/c of all vacancy mass monochromatic on average. This is uniform in c and does not follow by naively summing the previous one-mark covariance errors across c colors.

Let chi(F) be the chromatic number of the graph on directions whose positive vacancy pairs are its edges. In the vacancy-biased law chi>=2. Taking a proper coloring with c=chi in (1) yields

    E_v (1/chi) <= theta,
    Pr_v(chi<=h) <= h theta,
    E_v chi >= 1/theta.                               (3)

The last inequality follows from Cauchy-Schwarz. The same argument gives the robust version: for a family admitting a coloring with c even, the expected monochromatic fraction cannot be less than 1/c by more than theta. In particular sparse support of bounded chromatic number is incompatible with small relative price gap, even if the count of distinct positive pairs diverges. The earlier support-window theorem controlled the number of pairs and did not by itself exclude bounded-chromatic support of increasing size. No assertion is made that actual cubes admit such colorings.

## Weighted matching debt

Choose any disjoint unordered pairs H of directions, retain exactly one endpoint of each pair independently by fair signs, and retain each unmatched direction independently with probability 1/2. Pair marginals are 1/4 except that the paired directions have zero joint retention. Thus the expected price is exactly A_F+lambda*v_F*w(H)/4. Taking an optimal matching separately on each face gives

    E_v max_H w(H) <= theta.                           (4)

A further computable lower bound is available. Give each positive pair an independent exponential clock of rate w_ij, and select the edges whose clock is the earliest among edges sharing either endpoint. These selected edges are disjoint. If d_i=sum_j w_ij, the probability that pair ij is selected is w_ij/(d_i+d_j-w_ij), by integrating the exponential density against the survival probabilities of its competitors. Consequently

    E_v sum_{ij:w_ij>0} w_ij^2/(d_i+d_j-w_ij) <= theta. (5)

This needs neither independence of geometric vacancy squares nor uniform pair weights. For example a support graph with maximum degree D has a greedy edge coloring with at most 2D-1 colors: each edge conflicts with at most 2D-2 other edges. One color is a matching of weight at least 1/(2D-1). A proper vertex coloring gives the stronger order 1/(D+1) by (3), while (5) can exploit actual weight concentration. The matching inequality itself is sharp for constant weights on a complete even-dimensional direction table, where the maximum matching weight is 1/(m-1).

The arguments give necessary conditions on the normalized pair support in actual ratio-extremizing face sequences, not a geometric reason those conditions must fail. Dense diffuse tables meet the conditions. The unrestricted root is still open.

## Replay

The companion JavaScript independently enumerates all balanced color-class retention choices and all partial matchings, checks their integer price expectation identities and debts, and checks the same integer price by literally replacing rows of actual cube graphs. It enumerates the complete Q3 square-free census, deterministic greedy Q4/Q5 graphs, and the existing 55-edge Q5 mask. The exponential-clock and cofinal conclusions above are analytic. The exact replay is not a kernel certificate. It does not assert any 683-edge witness.
