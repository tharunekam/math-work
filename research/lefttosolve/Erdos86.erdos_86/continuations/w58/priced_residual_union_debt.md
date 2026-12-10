# Residual-union debt removes the family-size factor in simultaneous priced repair stability

Written theorem; exact finite replay, not kernel-certified. Fix one additive capacity network of priced_optimal_cut_lattice.md, with nonnegative fixed charges w_l and raw price mu >= 0. Write B* for its minimum cut, P for the union of L[T] over an arbitrary nonempty finite family of crossing masks T_j, and delta_j=B(T_j)-B*. The family can contain every cut of interest; it need not be a lattice or have bounded cardinality.

## Residual union bound

Fix any maximum flow f, and form its residual directed multigraph, including the reverse residual arcs. The residual capacity crossing a source set X is exactly B(X)-B*: this is the usual cut-flow identity, with forward slack plus backward flow. Let R be the union of the positive residual arcs crossing at least one of the original source sets X_j, and write M for their total residual capacity, counting each arc once. Then M <= sum_j delta_j. Every set obtained from the X_j by any finite sequence of meets and joins crosses only arcs of R. Indeed if an arc a->b crosses none of the original sets, each satisfies a in X implies b in X, an implication preserved by both union and intersection.

Let m=n-1 and r=floor((1+mu*m)/(1+mu)), gamma=(1+mu)(r+1)-1-mu*m > 0. If r>=m the conclusion is vacuous. Otherwise for every site u of degree d_P(u)>r, choose one witness cut per incident edge of P. At an even site intersect all these cuts; at an odd site take their union. In the resulting crossing mask T all d_P(u) conflict edges are present, and no other L edges can occur at u because every conflict in a meet or join occurs in an original cut (if the even endpoint is in a meet and odd outside, use a witness omitting the odd endpoint; for a join use a witness including the even endpoint). In particular its conflict degree at u equals d_P(u).

Removing u from this mask increases the missing crossing count by one, removes d_P(u) unit conflict costs and nonnegative charges, and adds at most m-d_P(u) vacant Z edges. Thus the cost decreases by at least

    d_P(u)-1-mu*(m-d_P(u))
    >= gamma*(d_P(u)-r).

The inequality uses gamma<=1+mu. On the other hand changing only u changes the residual crossing sum only at residual arcs incident to u. Every initially crossing residual arc is in R by the closure observation, while newly crossing arcs can only reduce the gain. Hence

    gamma*(d_P(u)-r)_+ <= sum_{a in R incident to u} residual_capacity(a).

Summing over all sites counts each internal residual arc at most twice and each terminal arc once. Therefore

    gamma * sum_u (d_P(u)-r)_+ <= 2 M <= 2 sum_j delta_j.

Greedily delete an edge incident to any vertex of degree greater than r. Each deletion decreases the integer excess sum by at least one and never increases it elsewhere. This gives a common support of maximum degree r after at most 2 M/gamma deletions from P. The proof handles arbitrary real capacities and any chosen maximum flow. It does not presume that any witness repair minimizes the original literal label objective.

## Small vacancy price and cofinal implications

For mu(m-2)<1, r=1 and gamma=1-mu*(m-2)=kappa, so there is a common matching after deleting at most 2 M/kappa <= 2 sum_j delta_j/kappa edges. This improves the factor q in the earlier near-optimal lattice theorem to no family-size factor. At fixed normalized lambda<1/4, kappa>=1-4 lambda>0. Thus even growing families have common matching support up to o(K) edits whenever their aggregate cut deficit is o(K); more generally the sufficient hypothesis is the residual-union capacity o(K), which can be much smaller than aggregate deficit when cuts share debt. In particular exact minima recover the previous common matching theorem. The result is within one fixed network; it cannot be applied across changing rows, layers or charge choices without further comparison. It gives neither an unrestricted vacancy-price bound nor a sublinear cumulative sweep cost.

## Exact controls

Exhaust Q2 and Q3 square-free graphs; sample 32 Q4 inputs. For every axis and five rational prices, construct the actual fair singleton capacity network, compute integral max flow by independent augmenting paths, and check every cut against its residual crossing sum. For families of exact minima, low-cost cuts, random cuts and (through Q3) all cuts, test the witness meet/join, the residual-union containment, local debt inequality and bounded-degree trimming. Integer capacities are scaled by 8m. Results:

`{"schema":1,"graphs":{"2":15,"3":2902,"4":32},"networks":44320,"cut_residual_identities":860920,"families":265280,"local_debt_checks":26152,"matching_checks":264640,"degree_checks":265280,"strict_union_debt":217801,"positive_trim":23250,"max_family":45}`

This is an independent finite replay, not a Lean certificate or unrestricted solution. Run node priced_residual_union_debt.js.
