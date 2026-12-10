# Simultaneous matching support of optimal priced cuts

Written proof and exact finite replay, not kernel-certified. Use the additive singleton-capacity networks of priced_bounded_conflict_degree.md. Fix row site cube Q_m of K sites, L double present, Z double absent. Nonnegative charges w_l fixed before selecting T give B(T)=K-|T|+|L[T]|+mu*(z(T)+sum_{l in L[T]} w_l). The source-side set X=(T intersect even) union ((V minus T) intersect odd) parametrizes cuts. Boundary arcs have unit capacity, L arcs capacity 1+mu*w_l, Z arcs capacity mu. Let B* be the minimum.

## Common bounded-degree support

The minimum cuts form a lattice: B(X)+B(Y)-B(X intersect Y)-B(X union Y) equals the sum of capacities of arcs between X minus Y and Y minus X in either direction, hence is nonnegative. For minimizers this is zero and both new cuts minimize.

Let P be the union of L[T] over ALL minimizing masks. At an even site u choose a witness minimum cut for every incident edge in P. Each has u on its source side and the specified odd endpoint on its sink side. Intersect all these cuts; all specified conflicts occur together. At an odd site take the union instead. The local trimming bound of priced_bounded_conflict_degree.md gives degree at most r=floor((1+mu*m)/(1+mu)) in every minimizing mask, hence in P itself. If mu(m-2)<1, P is one matching containing every optimal conflict set, even when there are exponentially many optimal masks.

If an L edge lies in P, no minimum cut can omit both its endpoints, since the witness and reverse cut would have a positive-capacity arc between their incomparable parts. Likewise for mu>0, a Z edge vacant for one minimum cut cannot have both endpoints selected for another. If the initial independent T0 is a minimum cut, every edge of P has exactly one endpoint in T0. Every arc in P is saturated by every maximum flow, because it crosses some minimum cut. This is for a fixed network, not arbitrary changing charges.

## Quantitative common near-optimal support

Assume kappa=1-mu*(m-2)>0. For a cut of gap delta=B(T)-B*, repeatedly remove a selected site of conflict degree d>=2. Each removal decreases cost by at least d-1-mu*(m-d)>=kappa*(d-1), since removed singleton charges are nonnegative and mixed vacancy increase <=m-d. Each removes d<=2(d-1) conflicts. Thus at most 2*delta/kappa edges need be discarded to leave a matching (vacuous for m=1).

For q near-minimum cuts of gaps delta_j take the q original cuts and their source-side meet and join for every unordered pair. Trim every one of these masks, and collect the discarded edges R. Submodularity bounds the sum of the two gaps for a pair by delta_a+delta_b. Thus |R|<=2*q*sum_j delta_j/kappa. The union P_q of original conflict sets minus R is a matching: two surviving edges sharing a vertex have witnesses either in the same original cut (contradicting its trimming) or two cuts. Their source-side meet contains both conflicts at a common even vertex; their join contains both at a common odd vertex. The corresponding trimming forbids that pair. In particular a fixed family of cuts with o(K) gaps at fixed normalized lambda<1/4 (mu=4*lambda/m) has a common matching support up to o(K) edges. For a growing family the required condition is q*sum(delta_j)=o(K).

## Phase balance at global priced optima

At 0<lambda<=1/4 use the fair singleton charge w_l=(s_l^0+s_l^1)/2, and deterministic charges w_l=s_l^{p(l) xor b_j} for each axis parity phase b_j, with s_l^a the number of original horizontal singleton faces with retained edge copy a of l. The fair cost is the average of the deterministic costs at every mask. All networks have matching-conflict optimal masks. Matching conflicts cannot activate adjacent or triple vulnerable faces, and axis-parity deletion labels prevent opposite-pair vacancies. Hence the singleton objective for these minima equals the literal repair cost (priced_correlated_deletion.md).

At a global priced optimum every phase network has minimum B(T0), as does the fair network: T0 attains this with no conflict, and a smaller minimum gives a valid literal improvement. The fair minimum-cut lattice therefore equals the intersection of the deterministic phase minimum-cut lattices. A fair-optimal mask must minimize every phase, since its fair value is their average and every phase is bounded below by B(T0). The converse is immediate. Comparing phases differing only in j gives the exact equality

    sum_{l in L[T], axis(l)=j} (s_l^{p(l)}-s_l^{1-p(l)})=0.

Thus simultaneously neutral fair-optimal repairs live on a common matching with per-axis signed singleton balance. The same conclusion holds under the stated row-phase optimum conditions alone. No control of all positive-gap cuts or unrestricted limiting density follows.

## Exact replay

Exhaust Q2/Q3 square-free inputs, sample 24 Q4 graphs, enumerate all crossing masks, every axis parity phase and its fair average at five rational prices. Test every minimum-cut pair, positive-arc reverse exclusion, union degree, sampled triples of near-minima with trimming, and signed balance when the initial cut minimizes every phase. Output: {"graphs":{"2":15,"3":2902,"4":24},"networks":222420,"minima":478322,"lattice_pairs":1140593,"union_checks":222420,"reverse_checks":319597,"near_families":132480,"trim_steps":10096,"phase_balances":10407}. No new Lean certificate or root proof.
