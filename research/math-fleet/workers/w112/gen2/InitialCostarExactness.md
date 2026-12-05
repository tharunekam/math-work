# Exact physical row deletion in the original marking chart

Let X satisfy the registered original hypotheses in dimension n≥2. Fix its marking vertex v and let K=deletion_v X, L=link_v X. Their relative integral chain complex is acyclic: it is the relative complex of (X,v*L), whose two spaces are acyclic. Use the original signed physical orientations or consistently switch coordinate signs. In the differential A on the present old n-element faces, take an active marked row r, of cardinality n−1, with r∈K and v+r absent. Thus r∉L and no face of L contains r. A padded row r∉K has no incidences and can simply be discarded.

Set K′=costar_K r, deleting r and all its cofaces. The matrix on the remaining old n-element columns is exactly the relative physical differential for (K′,L), with the now-zero row r deleted. Its literal next columns are precisely the old (n+1)-element cofaces not containing r. This distinguishes physical generators of the child from arbitrary linear combinations of old top columns.

**These literal surviving cofaces generate the complete integer kernel in the child exactly when the actual link graph lk_K r is a forest.** The graph has vertices j for the old chambers r+j and edges jk for the present old top faces r+j+k. It is precisely the original lk_X r, since v+r is absent. A disconnected forest suffices for exactness at the old chamber degree. A nonempty connected tree preserves acyclicity in all degrees. Image primitivity at the old chamber degree survives any forest, including disconnected ones.

## Relative chain proof and missing generators

Use the triple L⊂K′⊂K. Its quotient is the ordinary relative (K,K′), since L⊂K′. Relative chains of (K,K′) are the augmented link chains shifted up by |r|: faces are r joined to a link face, and deleting a vertex of r vanishes in the quotient. The link has dimension at most one. The long exact sequence and acyclicity of (K,L) give

    H_{n−1}(K′,L; ℤ) ≅ H_n(K,K′; ℤ) ≅ H̃₁(lk_K r; ℤ),
    H_{n−2}(K′,L; ℤ) ≅ H_{n−1}(K,K′; ℤ) ≅ H̃₀(lk_K r; ℤ).

Thus the first obstruction is not just bounded by the graph cycle rank: it is the entire free group of that rank. For a cycle take its signed sum of actual top faces r+j+k. Its star-row coordinates cancel and its remaining boundary gives a representative in the child. Up to coordinate orientations this relation has support (r minus {a})∪{j,k} for a∈r and edges jk of that cycle, after dropping any coordinates in L. A spanning-forest fundamental cycle basis gives an integral basis of the difference between the full child kernel and its literal surviving physical generators. These generators are sums of physical cofaces; they should not be silently counted as individual higher simplices.

Any later costar only deletes vertices and edges from the links of surviving rows. Forest links are hereditary under this process. Starting from the original pair, after a forest deletion the top relative homology remains zero by dimension and the chamber-degree homology is zero by the test. These are exactly the two outside terms required to apply the same kernel criterion at the next deletion. The lower relative homology remains free: the new piece H̃₀(link) is free, as is the relevant subgroup of the previous lower homology. This preserves the saturation of the child image. For a general middle-exact physical pair not known exact at the top, the required criterion is surjectivity of the map from the old top homology to the indicated link homology; a forest is still sufficient.

Apply the costar to the genuine deletion/link pair before restricting to rational column-matroid blocks. Its generators then project blockwise by zero extension of relations. A physical row can meet more than one rational block. In contrast the nonzero marked faces reached by any single old column are contained in a single initial Johnson component.

## Simultaneous nonadjacent stars

Let R be a set of active rows pairwise not adjacent in their Johnson graph. Thus two distinct rows do not lie in the same old n-element chamber, although a top coface may contain several. Delete all stars, writing K₀ for the resulting costar subcomplex. For each r∈R choose orientation switches making the local star differential the directed incidence B_r of its actual link graph. Let E′ be the direct sum of free edge groups of all those graphs, and Z=ker(⊕B_r), the direct sum of their integral graph cycle lattices. An actual removed top coface has an edge copy in each local graph it meets. Let E⊂E′ be the lattice where copies belonging to one physical top coface have equal coefficient, with the necessary fixed orientation switches. Thus E is the actual relative top chain group of (K,K₀), and P=E′/E is free, with one independent signed coefficient difference per duplicate copy. Write π:Z→P for the induced restriction.

The next map of the relative complex (K,K₀) is the block graph incidence restricted to E. Its kernel is ker π. Hence **the new literal cofaces generate the whole residual chamber kernel iff π is injective**. To control the next lower degree, the quotient of the full block incidence image by the restricted image is

    im(⊕B_r)/im((⊕B_r)|E) ≅ E′/(E+Z) ≅ P/im π.

The residual relative cokernel also has the free graph component-augmentation portion; integral torsion occurs exactly when P/im π has torsion. In the original acyclic pair this is equivalent to nonprimitivity of the new old-chamber image. Consequently an injective, primitive matching of the fundamental graph cycles into the shared-edge coefficient differences certifies both middle exactness and primitivity. The matrix can be written from any spanning forest of each actual link graph.

For two rows at distance two there is at most one shared physical top. If it exists the matching target has rank one. With both link graphs forests the residual is exact. A unicyclic link paired with a forest also gives exactness precisely when the common edge belongs to the unique cycle; the matching coefficient is ±1, so saturation holds too. If the links have more than one independent cycle in total, a single shared edge cannot remove them all. With no shared edge, the criterion is simply that all links be forests.
