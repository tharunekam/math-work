# Independent review of positive-root degree transport and the critical trims

The `private_balance` proof agent reviewed `private-degree-obstruction.md`
at SHA256 `8b2c41fa613c4c120dc10c11affcbefa422e573fab169a6a6519e33d382cb677`.
The author of this review did not build the trims or write their two
executables. The local degree argument and the quantified finite claims
below pass independent mathematical and source review.

## The degree argument

For a positive root `v`, each nonprivate neighbor `q` of graph degree at
most two has old support `{v,w}` and has no other neighbors. Thus it avoids
the selected representative of `v` and that of `w` whenever `w` is positive.
Distinct such `q` give distinct `w` by common-neighbor uniqueness at the
two anchors `v,w`. This remains valid with an arbitrary choice of private
representatives.

If `w` is positive, the two-root exchange forces an actual edge between the
chosen representatives. That `q` becomes private to `w` after swapping `v`,
so `w` is excluded from the actual loss set. If `w` is zero-private, it
instead contributes an actual gain. The gain count is bounded by the loss
count by the primary optimization hypothesis. Every actual loss is a
representative-graph neighbor of `v`, because the chosen old private vertex
of the lost root would have survived unless it met `p_v`. The lost roots
and the positive partners from the first case are disjoint. Adding their
counts gives `ell_v <= deg_R(v)`.

The vertex `p_v` has `|P_v|` distinct neighbors outside the chosen
representative set, namely `v` and the `|P_v|-1` other members of `P_v`.
Maximum cardinality is used for the fact that the private fiber is a clique.
Those other fiber members cannot be selected representatives of other roots.
Consequently `deg_R(v) + |P_v| <= deg_G(p_v)`. Adding the remaining
high-degree nonprivate neighbors yields (D2). A positive root whose entire
neighborhood has degree at most two therefore has degree at most two. In
particular the subdivision corollary follows whenever all high-degree
vertices form an independent set. No upper bound on the remaining
high-degree-neighbor count follows from (D1).

For the proposed induction with exponent `1+beta`, the difference
`a^(1+beta)-(a-1)^(1+beta) >= a^beta` follows for `a>=1` and `beta>=0`.
Thus a root of degree at most `K a^beta` would contradict the expansion
of a minimum-order counterexample for `C>K+1`. The cited lower bound
`r(C4,t)=Omega(t^(3/2)/log t)` rules out `beta<1/2` via this implication.
The exponent and logarithmic denominator agree with the cited paper,
§1.2 immediately following Conjecture 3.
<https://arxiv.org/html/2503.22094v2>

## Certificate and quantifier review

The recorded proof-search and replay receipts have SHA256
`a0e5d73f92fab7d632ab4ec6baa4f7f4cea68939d61897fc5f2783b768da0f02`
and `fd5252971b42f65d5dc0cb2fba9441bdd6c106bb04c73ac60734779d890c1917`.
Both record exit zero and empty stderr. This reviewer recomputed all ten
referenced source/input/result/log digest entries across the two receipts.
They match the saved files. The first result digest is
`6804a2d94148927e4048dac82a7a8e635953aaf96ad62761d05f91f487b59107`.
The replay result digest is
`721b184fe31cc9619ec943d67a8f409a23d9f1866e92a849638f6547d9aa1d52`.

The replay's binary recursion includes both values of the chosen vertex and
tests actual clique covers at leaves. The saved independent witness proves
the corresponding lower bound. The verifier reconstructs each intermediate
edge set, checks every accepted deletion preserves alpha, and checks all
retained edges have an `a+1` witness with that edge as its sole adjacency.
It then enumerates all maximum sets of the final graph and all selected
representative choices of each primary optimum. Its opposite branch order
serves as a check of the profile enumeration. The independent review here
examines the mathematics, replay code, receipts, and result totals. The
reported process durations and exiting statuses belong to the recorded
original executions.

| Field | q=3 | q=5 | q=7 | Total |
| --- | ---: | ---: | ---: | ---: |
| Final critical edges | 16 | 67 | 202 | 285 |
| Exact maximum sets | 50 | 741 | 3023 | 3814 |
| Primary optima | 30 | 2 | 7 | 39 |
| Representative choices | 34 | 2 | 7 | 43 |
| Pointwise degree checks | 170 | 18 | 56 | 244 |
| Certificate nodes replayed | 138 | 5759 | 258842 | 264739 |

At `q=7` the seven minimum positive-root degrees have multiplicities
`4:2`, `5:4`, `6:1`. The final minimum graph degree is four, so the
largest of these minima exceeds the minimum graph degree by two. This
disproves an assertion about every primary optimum while permitting an
optimum that attains the graph's minimum degree. The `q=3` example has
two components, and the `q=5` and `q=7` examples are connected. These
finite conclusions and the proposed asymptotic estimate have different
quantifiers. The general existence statement with `1/2<=beta<1` and the
original Ramsey problem remain open in this work.
