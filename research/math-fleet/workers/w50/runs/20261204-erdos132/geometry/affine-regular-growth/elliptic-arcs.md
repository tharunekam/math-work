# Equally spaced elliptic arcs have many rare distances in arbitrary supersets

Let n distinct plane points contain h≥8 sites of the form

    P_i=(A cos(β+iδ), B sin(β+iδ)),    0≤i<h,

after a Euclidean isometry, with A>B>0, 0<δ and hδ≤2π. Any consecutive run on the orbit is enough. The set of sites need not be cyclically closed. Let k=⌊h/4⌋, q=⌊h/2⌋ and let R count the distances of the whole set occurring on at most n unordered pairs. Then

    R > (k−1)√(⌈q/2⌉/2) − ⌊n/2⌋ + 1.

In particular this also gives the order h^(3/2) lower bound for noncircular affine-regular h-gons. For regular closed configurations the full direction grid in rare-distances.md gives the slightly stronger constant ⌈h/4⌉ in place of ⌈q/2⌉ for certain odd h.

Use each center index c=k,…,k+q−1 and each integer offset j=1,…,k. The indices c−j and c+j lie between 0 and h−1 because 2k+q≤h. The distance between these two sites is exactly

    |P_(c+j)−P_(c−j)| = sin(jδ) · 2√(A² sin²(β+cδ)+B² cos²(β+cδ)).

Both factors are strictly positive. The k factors indexed by j increase, and their consecutive ratios strictly decrease by the sine identity in rare-distances.md. All q midpoint directions β+cδ+π/2 are distinct modulo π since the angle difference between the first and last is (q−1)δ<π. Each squared stretch value occurs on at most two distinct directions modulo π because A²−B²≠0. The q centers thus provide at least b=⌈q/2⌉ distinct positive right-hand factors, each present for every j. The finite rank inequality of rare-distances.md applied to this product subset gives the claimed bound after subtracting the at most ⌊n/2⌋−1 frequent distances.

Exact Lean commitments for rank codes, positive products and the strictly decreasing sine ratios are in e70b5e7a2e5b40d111fe7c75b6183824e572c22c and 53210a0ab2c6007259929b47946f9ed48b8fbca3. Their standalone native stock run is 48041455207.
