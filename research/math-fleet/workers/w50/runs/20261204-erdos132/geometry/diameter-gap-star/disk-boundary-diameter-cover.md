# Two competing cover bounds from the boundary of equal disks

Use the notation of [the original diameter-cover proof](linear-diameter-cover.md): n sites, second length r=1, k diameter-cover hubs F, f unit edges within F, and z globally unit-inactive sites in B=A∖F. The earlier estimate was m(1)+z≤n+3k−f. A second finite estimate is

    m(1)+z ≤ n+2k+f.

Consequently 2(m(1)+z)≤2n+5k. For a one-rare sequence the finite form n+1≤3z+T (T minimum edges incident to either of the two exposed sets) yields 2n+8≤15k+2T, so k≥(2/15)n−o(n). The maximum matching differs from a minimum diameter cover by at most one, so the same leading coefficient holds for the maximum original diameter matching. A maximum matching contains an induced matching of size at least half its size minus one; the resulting coefficient for an induced original diameter matching is 1/15.

## An incidence property of disks

For k distinct unit disks, let K be their intersection and let W be any collection of points in K touching at least two disk boundaries. Write d(x) for the number touched. Then

    Σ_(x∈W) (d(x)−1) ≤ k.                                  (1)

For one disk the claim is immediate. On any chosen boundary circle, every other unit disk restricts its feasible directions to a closed arc of length strictly below π (possibly empty or a singleton); this follows from 2 u·(c'−c)≥|c'−c|² for a unit direction u. The intersection of any finite family of such arcs is connected if nonempty: two distinct common directions have angular separation below π and the unique shorter connecting arc is in every constraint. Each disk thus contributes at most one interval or singleton to ∂K. If K has more than one point it has interior, since the open chord between any two points lies in the interior of every disk. The boundary is a simple closed curve. The nondegenerate contributing arcs have disjoint relative interiors; at a switch exactly two positive-length arcs end, and all leftover incident disks contribute only a singleton. There are at most as many switches as positive-length arcs, and each singleton disk can contribute to at most one corner. Summing d−1 charges one to each switch and one to each further singleton disk. If a singleton disk touches the interior of a smooth arc, charge only the singleton disks there. This proves (1). When K is a singleton its only contribution is ≤k−1, and the empty case is immediate.

## Edges on the residual diameter

Let M⊆B consist of sites with an internal B-unit mate, and T⊆B of sites having a unit mate in F. Then |B∖(M∪T)|=z. The unit graph on B is a diameter graph or empty, so it contributes at most |M| edges. Let d(x) count hub-unit neighbors. Counting the union M∪T once gives

    m(1) ≤ n−k−z+f + Σ_(x∈M∩T) d(x)
                      + Σ_(x∈T∖M) (d(x)−1).                (2)

For each hub e, its unit neighbors in B are in a supporting semicircle about e, since e is an exposed diameter endpoint. They are pairwise ≤1 apart, since B contains no D-pair, so their ordered angular range is at most π/3. Only the two extremes among these neighbors can have an internal B-unit edge: any internal mate lies within one of both extremes, and the short-arc lemma makes its distance to a strict middle vertex less than one. Further, every site in B active at the original D that is a unit neighbor of e must occupy an extreme, regardless of its internal B-unit status. Indeed take its original D-mate w. If the site were angularly intermediate between two unit neighbors, from e all three directions and w are in the supporting semicircle. The middle angle is strictly closer to arg(w) than one of the extremes, so one extreme would be farther than D from w.

Let d₀ be the number of hub incidences with sites x∈T∖M active at D. They occupy d₀ of the extreme slots, leaving Σ_(M∩T) d(x)≤2k−d₀. The contribution from these same D-active sites to the second sum of (2) is at most d₀. All remaining sites contributing to that second sum are ordinary: they are within one of every hub and lie in K. Therefore (1) bounds their sum by k. Substitution proves the second cover estimate. The finite transfer and matching consequences follow as stated. The analytic short-incidence input and the scope of the asymptotic conclusions are those in the companion note.
