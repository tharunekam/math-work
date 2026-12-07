# Mixed marked continuations at every even upper-tail rebound

In the projective marked group at even n, fix j≥1. Let X=L_(j+2), t=|X|. Count a site x as having a mixed continuation if its rotation neighbor xs lies at rank j+1 and at least one of xst, xst⁻¹ belongs to X. There is at most one such sign: the middle vertex xs already sees x uphill and must have a lower neighbor at j. Let e count these sites. Each continuation is realized by the two literal consecutive right generators. For each component C of U_j let τ(C) be its filled first Betti number (native complete hexagons filled). Then

    4(h_(j+1)−h_j) + (t−e) + |U_(j+3)|/2 ≤ 8 Σ_C (τ(C)−1)_+.

This finite inequality applies to every marked level in the native hexagon cell structure. In particular, at any sequence of strict signed increases in subpolynomial even tails, **a proportion tending to one of the projective sites exactly two ranks farther has this mixed continuation**. At the penultimate comparison, these are the actual farthest projective sites. If any fixed positive proportion of them lacks the continuation, the signed penultimate rank eventually does not exceed the preceding rank when the signed terminal mass is subpolynomial.

## Component bookkeeping

In one component write Δ=|L_(j+1)∩C|−|L_j∩C|. Let F be the number of complete faces, k the number of components of their face adjacency graph, β its Betti number, and b₀ the number of degree-zero level-j vertices of C (one for a singleton and zero otherwise). A rotation pair (two endpoints of a right s edge) is shared if its two incident native faces are both complete, and unshared if exactly one is complete. Their counts are

    A=F−k+β,   B=F+2k−2β.

Indeed A counts dual adjacency edges, while 2A+B=3F. Charge each level-j vertex of within-C degree two and each vertex at level at least j+2. A covered pair, meaning shared or unshared, receives at least one charge. It receives two precisely when neither endpoint lies at level j+1. Call such pairs exceptional. Let a count exceptional shared pairs, b exceptional unshared ones, and u charged vertices in uncovered pairs. Then the excess over one charge per covered pair is E=a+b+u. In particular E≥|U_(j+3)∩C|/2. The elementary Euler/degree identity in structure/terminal-four-layer-contraction.md becomes the equality

    Δ=2τ+β−k−2+b₀−E.

It also follows immediately from Σ degrees, with 2F−2+2τ the excess of the total degree above twice the vertex count.

Each of the A−a normal shared sides has one middle endpoint at j+1 and one high endpoint at j+2. The middle endpoint needs a level-j predecessor by a translation, and both translation edges there are in complete faces since the rotation side is shared. Every such predecessor belongs to a normal unshared side: a shared endpoint has within-C degree three and cannot be at j. A level-j vertex on an unshared side can serve at most one such shared middle. Exactly one of its translation edges belongs to its sole complete face, and every translation edge at the shared middle is in a complete face. Choosing one predecessor therefore gives A−a distinct low endpoints on normal unshared sides.

A normal unshared side has either a level-j endpoint or a level-(j+2) endpoint. Thus at most B−b−(A−a) normal unshared sides contain a site of X. An exceptional pair contains at most one vertex exactly at j+2 by bipartiteness. Uncovered sites of X are among the u charged sites. Writing t_C=|X∩C| gives

    t_C ≤ (A−a)+(B−b−(A−a))+(a+b)+u = B+a+u.

For each face let q be the number of its normal shared sides. Each pair of such sides in a hexagon is joined by one direct translation edge. That edge joins the high endpoint of one to the middle endpoint of the other. The middle endpoint's rotation partner is high, yielding a genuine mixed continuation from this partner through that middle endpoint to the first high site. These contacts are all different: a marked translation edge occurs in only one face, and a high site can originate at most one such continuation. Hence, with e_C the true contact count in C,

    e_C ≥ Σ_faces binom(q,2) ≥ Σ_faces(q−1) = 2(A−a)−F.

Subtracting yields t_C−e_C≤4(k−β)+3a+u. Add four times the equality for Δ to obtain the stronger component form

    4Δ+(t_C−e_C) ≤ 8(τ−1)+4b₀−a−4b−3u.

This bounds the left side plus E by 8(τ−1)_+, including singleton components. Summation proves the displayed theorem.

## From the inequality to the actual signed spheres

Use the dual-graph girth bound of README.md. Along a strict signed increase with V_j=n^{o(1)}, the unbounded case has Σ(τ−1)_+=o(U_j), U_(j+3)=o(U_j), h_j of order U_j, and h_(j+1)−h_j≥−4. Cubic incidence gives 3h_(j+2)≥3h_(j+1)−2h_j: rank-(j+1) vertices have 3h_(j+1) total edges, while rank j supplies at most two upward edges per point. Thus t≥h_j/3−4 is also of order U_j. The finite inequality proves (t−e)/t→0. Bounded tails eventually have rank zero and cannot witness a signed increase. The signed terminal-mass version follows from the sector argument in README.md.

Already the integer inequality gives a test for arbitrary even n: a signed increase requires at least (t−e−16)/8 excess independent homology classes in the relevant components, regardless of tail size. For the independent reconstruction at all even n=4…28, check-collars.py verified the finite inequality on all 3,714 true components, with 17,591 sites failing the mixed continuation across those component/rank tests.

For the separate terminal support census in contacts.md, only eight of the 1,682 paired farthest sites across 277 even levels have such a continuation. Six of 16 sites have it at n=22, and two of 76 have it at n=1186. The remaining 275 levels have none. The all-level necessary density at a hypothetical subpolynomial penultimate rebound goes in the opposite direction from this finite behavior.

## Stability of the alternating marked path

More is forced at a rising rank. For every fixed integer m, all but o(t) of the sites x in L_(j+2) have one of the following two actual alternating right stretches. For some η=±1, put W_η=t^η s t^(−η) s. Then every xW_η^i and xW_η^i t^η s for |i|≤m has height j+2; the intervening translations from a high site go to j+1.

Here are the quantitative details. Put H=1+Σ_C τ(C). Components with τ>0 have at least σ/4 vertices by the incident-dual-graph argument, hence H=O(1+U_j log(2U_j)/σ). Since β≤τ, b₀≤1 per component, and the aggregate Δ≥−4, the exact component identity gives Σ(k+E+1)=O(H). All subsequent counts are summed across components. The bound on t_C proves t≤F+O(H), and A−a=F+O(H) normal shared pairs already supply one site of X each, so |F−t|=O(H) and at most O(H) sites of X lie elsewhere.

Let n_i count faces with q=i. The identity binom(q,2)=q−1+1_(q=0)+1_(q=3) and e≤t show n₀+n₃=O(H). Since Σq=2(A−a)=2F+O(H), also n₁=O(H). Discard faces that have any exceptional side and faces without exactly two normal shared sides. Only O(H) faces are discarded. Each remaining face joins its two normal shared pairs by one direct translation edge, oriented from the pair whose high endpoint it uses to the pair whose middle endpoint it uses.

This directed graph on normal shared pairs has undirected degree at most two, since each pair meets two faces. Its vertex and edge counts are each t+O(H). Its indegree is at most one, since a middle endpoint needs a predecessor and its rotation partner is high. Hence all except O(H) pairs have one incoming and one outgoing edge. Removing those exceptions and their neighborhoods of graph radius 2m+3 costs O((m+1)H) pairs; the maximum undirected degree is two. At every remaining site follow the oriented chain in both directions. A high vertex traverses t^η to the next middle and s to the next high. The same face would continue at that high by t^η; the outgoing chain uses its other incident face, hence t^(−η). The shear signs alternate exactly. This proves the stated universal stability and the quantitative exceptional bound for variable m as well. No assumption of distinctness beyond the true order of the marked product is used.
