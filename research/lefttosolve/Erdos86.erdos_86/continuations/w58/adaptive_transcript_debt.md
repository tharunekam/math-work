# Adaptive coordinate transcripts at the vacancy price optimum

Status: written mathematics with independently executed exact rational checks. No new Lean certificate. CofinalSparseWitnesses remains open.

## 1. Adaptive parity gluing

Let G be square-free in Q_n, n>=2, with surplus delta=p-1/2>0 and geometric empty-square fraction v>0. Put lambda=delta/v, let B be the maximum of surplus minus lambda times vacancy in Q_n, and write D=B-delta/4 and theta=4D/delta. Half-retention row replacement gives D>=0. All pair probabilities in this note use distinct ordered uniformly chosen axes, independent of a uniform root.

Take any binary decision tree that queries an unqueried coordinate of a vertex at each internal node. The choice of axis and stopping rule may depend on all previous answers and on G. Require at least two free axes at every leaf. Thus each leaf L is a coordinate subcube, with weight w_L=2^(-depth L), and the leaves partition the cube. Independent randomization of the tree is also allowed, with the seed included in its transcript. The tree does not receive the hidden vacancy pair or a marked edge as input. Let k be the expected number of queries at a uniform root, not the maximum depth.

At each internal node replace the entire crossing row in its own subcube by the parity row, retaining the i-edge at x iff the parity of the bits transverse to i is odd. At each leaf independently choose any subset of its free directions, keep their original rows, and replace the others by parity rows. The resulting global graph is square-free. Indeed a square not contained in a leaf has a first split in one of its two moving directions: before that split all four corners follow the same path, and the two parallel split edges have opposite parity. It has at least one and at most one edge in that direction, so cannot be empty or full. A square entirely in a leaf is safe by ordinary row replacement. Every internal split row has exactly half its crossing sites (at least one transverse free axis), as does every replaced leaf row. All vacancy remaining lies entirely inside leaves.

For a leaf, let a_i=(p_Li-1/2)/n for each free axis, where p_Li is the original row density conditional on the leaf. Let q_ij be the original conditional empty-square probability at the leaf root divided by n(n-1) for two distinct free axes (zero otherwise). Write U=sum_i a_i and V=sum_ij q_ij. These are normalized in the *ambient* dimension n, not the leaf dimension. Thus U=(m/n) delta_L and V=m(m-1)v_L/[n(n-1)] for a leaf of dimension m. If the kept free axes have retention probabilities t_i, the expected global surplus-minus-price contribution of the leaf is

    sum_i a_i t_i - lambda sum_ij q_ij t_i t_j.                (1)

The global expected price is the w_L-weighted sum of (1). For each particular leaf all of its deterministic expressions (1) are individually <=B, even for adaptive, variable-dimensional leaves: repeat the chosen restricted rows in every parallel copy of that leaf in Q_n, filling all other rows by parity. Each mixed square is covered and square-free, and its total normalized surplus and vacancy are exactly the leaf's ambient-scaled statistics. This separate embedding is essential: a bound on the weighted sum alone would not yield the individual cap.

## 2. A joint budget for queried axes and local price debt

Use E for the leaf-weighted expectation (and the independent seed if present). Let A_L=U/2-lambda V/4, d_L=B-A_L>=0, A_R=delta-E U, and V_R=v-E V. At a root the queried directions have signed occupancy in [-1/2,1/2]; a vacancy is omitted exactly when at least one of its axes has been queried. Consequently

    |A_R| <= k/(2n),   V_R>=0,
    E d_L = D + A_R/2 - lambda V_R/4.                         (2)

In particular, putting epsilon=theta+k/(n delta),

    4 E d_L/delta + V_R/v = theta + 2 A_R/delta <= epsilon.   (3)

Thus under the original vacancy-biased law (uniform root and distinct axes, conditioned on a vacancy), the probability that the decision tree queries either of the two hidden directions is at most epsilon. The scale is k=o(n delta), not k=o(n v). Although v may be quadratic in delta, the cost of losing vacancies has already been accounted for at its correct price. This assertion is about the actual pair of geometric axes at the root, not the abstract support graph.

## 3. Relative transcript concentration

Let U_all and V_all be the conditional mean of the original rooted signed degree divided by 2n (equivalently, d_G(x)/n-1/2) and of the original rooted vacancy fraction, respectively, with *all* ambient directions allowed. Then |U_all-U|<=depth(L)/(2n), V_all>=V, E U_all=delta and E V_all=v.

Write r_i=sum_j q_ij and M=E sum_i |a_i-lambda r_i|. Apply (1) at t_i=1/2 +/- s b_i with 0<s<=1/2, b_i=sign(a_i-lambda r_i). Both deterministic-rounded expected prices are <=B. The signed linear term is sum_i b_i(a_i-lambda r_i); the quadratic term has absolute value at most V. Averaging gives

    M <= E d_L/s + lambda E V*s <= delta(epsilon/(4s)+s).

For 0<epsilon<=1 choose s=sqrt(epsilon)/2; if epsilon=0 take s down to zero. Thus M/delta<=sqrt(epsilon). In particular E|U-lambda V|<=M.

Since A_L<=B=delta/4+D, the positive part of A_L-delta/4 is at most D. From (2),

    4 E|A_L-delta/4| <= 8D+2 A_R-lambda V_R.

Using 4A_L=U+(U-lambda V) gives bounds on U and V. Restoring the queried directions costs at most k/(2n) for the signed degree and V_R for vacancy. The latter exactly cancels the negative V_R contribution in the preceding inequality. Therefore, for epsilon<=1,

    E |U_all/delta-1| <= 2 epsilon + sqrt(epsilon),
    E |V_all/v-1| <= 2 epsilon + 2 sqrt(epsilon).              (4)

The density estimate uses 2theta+3k/(2n delta)<=2epsilon. The vacancy estimate uses 2theta+k/(n delta)<=2epsilon. In particular the total variation distance between the ordinary transcript law and its vacancy-biased law is at most epsilon+sqrt(epsilon), since the latter has Radon-Nikodym derivative V_all/v. These bounds hold uniformly over adaptive algorithms of the stated mean cost. They do not bound the variation of the actual vacancy link with no querying restriction.

## 4. Actual full-root conditional covariance

Choose arbitrary transcript-dependent marks g_i in [0,1] on all n directions. On a leaf with V>0, the free-pair coupling has ordered masses q_ij/V and common marginal r_i/V. Center g by its mean for this marginal and use the two retention selectors 1/2 +/- (g_i-mean)/2 in (1). The linear terms cancel. Their average price is A_L-(lambda V/4) cov_free(g), where cov_free is E[g_i g_j]-(E g_i)^2 in the free coupling. It is at most B. Hence V*(-cov_free)_+<=4d_L/lambda, also with zero on the left when V=0.

The actual vacancy coupling conditional on the transcript, including the queried axes, is a mixture of its free and removed subcouplings. Both are symmetric. For a symmetric coupling and marks in [0,1], covariance is at least -1/4 by Cauchy-Schwarz and the variance bound. The covariance of a mixture is the mixture of covariances plus the nonnegative between-component variance of marginal means. This includes the cases of zero free or removed mass by omitting that component. Thus

    V_all*(-cov_all(g))_+ <= V*(-cov_free(g))_+ + (V_all-V)/4.

Average and apply (3), retaining the sign of the removal term:

    E[V_all*(-cov_all(g))_+]/v
      <= 4 E d_L/delta + V_R/(4v) <= epsilon.                 (5)

In particular at vanishing relative price gap, and with k=o(n delta), the full geometric vacancy pair conditioned on the actual adaptive transcript has asymptotically nonnegative covariance in vacancy-biased expectation, uniformly in the marks. This strengthens the previously written face-only comparison to adaptive root information and permits queried axes in the marks. It does not assert covariance at the full root (which takes n queries) or a triangle in the simultaneous rooted link. It does not show that a low-cost adaptive transcript can learn the required geometric coloring. That remains a potential route: any persistent conditional covariance deficit would force query cost of order n delta. In a hypothetical superhalf ratio-optimal diagonal with delta tending to zero, the available depth can nevertheless tend to infinity by choosing the ambient dimension sufficiently large.

## 5. Replay and limitations

The companion exact BigInt-rational replay enumerates all square-free labelled Q3 graphs and samples deterministic greedy Q4/Q5 graphs, including the specified 55-edge/one-vacancy witness. It builds adaptive, variable-depth leaf partitions; separately constructs each repeated-leaf embedding and literal global gluing; independently counts geometric squares; checks the exact stopped debt, all indicator-mark mixture inequalities and the averaged covariance budget. For the replay a common cap is taken over the actual tested repeated-leaf embeddings and root replacements, which suffices for these finite inequalities. This is not a claim to have computed the global price maximum. The scalar relative concentration bounds are checked by squared rational comparisons only when epsilon<=1. No unrestricted density bound or 683-edge witness is asserted. The previously accepted canonical MarkedReplacement algebra is unchanged; the adaptive geometric gluing and transcript theorem still require a Lean translation.
