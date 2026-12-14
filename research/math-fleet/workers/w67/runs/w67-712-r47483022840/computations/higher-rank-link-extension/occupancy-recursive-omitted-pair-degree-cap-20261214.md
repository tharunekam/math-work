# Capped degree-excess envelope and odd-rank omitted-pair constructions

Scope: W67 independent repeated-fibre lower construction, not an upper bound on the unrestricted Turan density. Use the previously proved q=r+2 omitted-pair graph compression and recursively complete monochromatic fibres. The graph score at fixed rates and whole-profile precoverage is S(H)=B(v)+mL+wD+tE, where v,m,w,t are nonisolated vertices, edges, wedges and triangles; D,E>=0. The replay independently recomputes the clock integrals and word masses as exact fractions, then uses a common positive denominator (including q^r-q).

New all-rank envelope: for v>=3 let h=2m-v and c=v-2. The positive degrees have excesses e_i=d_i-1 in [0,c], sum h. Since w=sum binom(e_i+1,2), if 0<a<=b<c, replacing a,b by a-1,b+1 increases this sum by b-a+1. Repeated transfers terminate (the integer sum strictly increases and is bounded); at termination at most one excess is strictly between 0 and c. Thus with h=uc+j, 0<=j<c, we have
    W=min{u binom(c+1,2)+binom(j+1,2), binom(m,2)} >= w.
The second bound counts unordered pairs of edges; each wedge determines a distinct pair. Also t<=floor(W/3) since each triangle uses three distinct wedges. For v=0 or 2 the only feasible h is zero, W=0; v=1 is impossible. Consequently S(H)<=B(v)+mL+WD+floor(W/3)E. This applies to all ranks and graph edge counts, independent of whether the old affine slope test is negative.

For each v the smallest feasible m=ceil(v/2) is attained by v/2 disjoint edges if v is even, and one three-vertex path plus (v-3)/2 disjoint edges if v is odd. Their wedge counts are 0 and 1, respectively, with no triangles. The clique on v labels has m=binom(v,2), w=v binom(v-1,2), t=binom(v,3). Evaluate both actual graph constructions, choose the largest score, then compare against the exact capped envelope for every feasible pair (v,m). A unique equality pair certifies a global optimizer class when it is one of these sparse or clique endpoints: with minimal m, the degree excess sum is 0 or 1 and determines the graph up to isomorphism; with maximal m, all edges are present. No graph enumeration or floating point is required.

Results at pinned parameters (rate p^s d^(r-s) a^h b^(r-h), optional profile indicated in receipt). The letter h in the clock rate denotes singleton count rather than degree excess.

|r|q|best family|v|m|50-digit floor / 10^50|feasible pairs|envelope failures|
|---|---|---|---|---|---|---|---|
|6|8|sparse|8|4|55721539633206722224531585862751603984084892643409|73|0|
|8|10|sparse|10|5|60629413797645577744398636217317377724773512905039|146|0|
|10|12|sparse|12|6|64725566908993633288832047879246893471087711697638|257|0|
|5|7|sparse|6|3|52121500473784850875812114105568369329707036572980|48|0|
|7|9|sparse|8|4|58098846046801845411840441192714887359015524161471|105|0|
|9|11|sparse|11|6|62809707867890863103364687087946926327077168426161|196|0|
|11|13|clique|13|78|66436474165309474904200074605809297925788931447656|329|0|

The even ranks 6,8,10 reproduce the preceding rate-refined certificates exactly and establish global graph optimality at those rates. At rank 7 the new certificate strictly exceeds the pinned fixed-cardinality upper endpoint 57881938019337728207719251242859905693609369588618/10^50. For rank 5 the displayed graph family is below the preceding q=6 fixed-cardinality result. Ranks 9 and 11 are additional explicit constructions, without a global catalogue comparison. Only rows with no failures and a unique equality pair are certified global restricted optima. Any envelope failure is a limitation of the certificate, not a proof that another graph wins. No unrestricted exact density, no kernel credit, and no foreground work modified.
