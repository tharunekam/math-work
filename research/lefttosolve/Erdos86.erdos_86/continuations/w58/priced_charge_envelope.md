# Exact vacancy-charge allocations and cut envelopes

Written mathematics, independent finite replay, not a kernel certificate. Use the notation of priced_horizontal_deletion.md. Fix a law on layer labels of ALL double-horizontal edges L, before selecting T; restricting a draw to D=L[T] defines a legal literal repair. The law can have arbitrary dependence. For each vulnerable horizontal face F let P_F be its nonempty projected retained edge set and a_F the probability that all its labels delete the copies in F. The expected new horizontal vacancies are exactly H(D)=sum_{P_F subset D} a_F, by linearity (no independence assumption). In particular a deterministic label on all L has a_F in {0,1}; correlated parity labels from priced_correlated_deletion.md are another special case.

## Exact envelope of finite capacities

A charge allocation assigns nonnegative numbers w_{F,l} for l in P_F summing to a_F. Put w_l=sum_F w_{F,l}, and capacity c_l=1+mu*w_l on L arcs. As before use unit boundary capacities and mu on Z. For every D, sum_{l in D} w_l >= H(D), and the difference comes exclusively from partially selected P_F. In fact

    H(D)=min_w sum_{l in D} w_l.

To attain equality send the whole charge of each F with P_F not contained in D to any edge of P_F outside D; for contained P_F choose any recipient. The minimizing allocation can therefore be integral in the sense of a single recipient per face. This works for all subsets D of L, not just induced conflicts. In particular the earlier equal-sharing capacities are just one point in this family.

For a fixed law, write B(T)=K-|T|+|D(T)|+mu*z(T)+mu*H(D(T)), so the expected raw objective gain is B(T0)-B(T). If F(w) denotes the maximum flow in the allocated capacity network, finite cut enumeration and commuting the two minima give the exact identity

    min_T B(T) = min_w F(w) = min_{single-recipient allocations w} F(w).

Indeed each cut has the allocated cost, and its own minimizing allocation attains its expected cost. Thus the family of all finite-price duals is complete for this fixed-label-law expected repair objective, whereas equal splitting is only a sufficient improvement test. Further, minimizing over all deterministic global labels also gives the exact optimum among arbitrary horizontal-only repairs: every legal labeling of D extends to L, and a law never improves on its best deterministic outcome. This is an exponential envelope, not a polynomial algorithm.

At any graph of raw global priced deficit Delta, every member has F(w)>=B(T0)-Delta, since a repair attains at least its expected gain. Conversely that family of inequalities for every deterministic law and allocation implies that no horizontal-only repair exceeds Delta in gain. This is an equivalence for the specified repair class, not global optimality.

## Subset-robust routing capacity

For every prescribed subset S of L, the minimizing allocation for D=S above gives total capacity on S exactly |S|+mu*H(S). Hence at an exact global priced optimizer there exists a maximum flow saturating the current vacancy cut with total mass on S no greater than this number. The statement is for each S separately, not a common flow for all S. At a near optimizer it supplies the same short path trimming and single-crossing debt argument as priced_short_flow.md, with initial gap at most Delta and total Z mass still at most 2 lambda K. A particularly useful case is a set S containing no fully supported vulnerable face of positive weight: one may enforce *unit* capacity on every L arc of S simultaneously without losing optimal dual value. This may apply even when every arc of S individually has large vulnerable incidence. It is not a bound on |S| or on the hard coverage matching penalty.

More generally prescribed nonnegative charge ceilings u_l can be met iff for every subset S of L, H(S)<=sum_{l in S}u_l. Necessity is summation. For sufficiency construct a transport network with source->face arcs a_F, face->its member edges arcs of capacity larger than the total charge, and edge->sink arcs u_l. A finite minimum cut with chosen edge set S can save source capacity only for faces wholly in S; its smallest capacity is total charge-H(S)+sum_{l in S}u_l. The inequalities ensure full flow. This proves the exact minimal uniform charge ceiling max_{nonempty S} H(S)/|S| (zero when L is empty), with no exchange assumption. A fractional allocation attaining it exists. For integer face weights and integer ceilings the same network gives integral allocations, not necessarily one recipient per face of weight greater than one.

These results isolate the finite capacity issue from finding a good global label law or controlling intrinsic charge density in cofinal extremizers. Neither the transport criterion nor the envelope gives an unrestricted vacancy-price bound. The hard infinite-price limit remains uncontrolled.

## Exact finite controls

The replay exhausts Q2 and Q3 square-free inputs, samples 32 Q4 graphs, tests every crossing mask and a deterministic axis-parity phase law per row, checks literal repairs and the exact adaptive allocation identity, and compares the two minima independently when the allocation family has at most 128 elements. It additionally checks all subsets of L when |L|<=12. The equal-split strict count concerns individual cut costs only, not improvement of an optimized row or extremal value. The transport criterion is a written max-flow proof, not a finite computational claim.

Exact output: {"schema":1,"graphs":{"2":15,"3":2902,"4":32},"row_masks":172184,"allocation_identities":172184,"literal_repairs":172184,"allocation_family_minima":8864,"subset_capacity_checks":20700,"strict_equal_split":1760}. No kernel certificate, unrestricted root proof or 683-edge witness.
