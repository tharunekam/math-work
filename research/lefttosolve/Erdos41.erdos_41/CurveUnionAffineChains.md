# Bounded unions of curve models and integer affine chains

Fix coprime positive r,s whose prime-to-characteristic parts differ; s/r and r/s are then non-Frobenius slopes. Let a modular B₃ set A of n≥cQ points in a bounded-dimensional split torus or abelian variety over F_Q be contained in the union of at most m geometrically irreducible curves of degrees ≤Δ. Use the same projective embeddings as in *ToricCurveGapObstruction.md* and *AbelianCurveGapObstruction.md*. Encode A by the bounded-rank mixed-radix integer encoding E of *AlgebraicGapCarries.md*. For every signed scalar relation on the encoded row with any integer offset t,

    r E(x)=±s E(y)+t,

the number k of sites x lacking a solution y satisfies k≥(1/m−o(1))n. The little-oh is uniform in offsets, radices, curves and rows at fixed b,m,Δ,c,r,s. Consequently, if the physical row E(A) is itself B₃, the fraction of unordered physical gap labels missing their r/s-scaled counterpart, normalized by n², has lower limit at least v(1−v) with v=min(1/2,1/m). Physical B₃ follows automatically for the usual carry-free encoding bases B_i≥3M_i. For m=1 the direct O(Q) match bound for differences from the preceding notes is stronger. This result constrains attempts to realize persistent rational homotheties by finitely many chart components.

## Component maps

Remove intersections of distinct curve components, which contribute O_(m,Δ)(1) sites by Bézout. Components with many rational points must be defined over F_Q, since otherwise intersection with a distinct Frobenius conjugate accounts for all rational points on that component. Any curve which is a coset of a one-dimensional algebraic subgroup carries at most O(Q^(1/3)) of the B₃ sites: its rational points, when nonempty and the coset is defined over the base, lie in a coset of a group of O(Q) rational elements, containing all unordered triple products or sums after translation. Thus all removed sites total o(n). Constant-size ambiguous components can also be discarded at this cost.

Write the integer t in mixed-radix coordinates, allowing its top digit to be any signed integer and all earlier digits to lie in [0,B_i). The usual successive carry equations then give one of O_(r,s,b)(1) modular affine offsets in r x=±s y+τ, uniformly in t. This is the site-version of the four-site identity in *AlgebraicGapCarries.md*: in each earlier coordinate the extra offset digit has size <B_i, so the intermediate carries remain bounded in terms of r+s. The top digit is fixed for the whole correspondence.

For a fixed ordered component pair C_i,C_j and offset τ, site matches have images in

    [r]C_i ∩ (τ+[±s]C_j).

If the two irreducible curves differ, they have only O_(b,Δ,r,s)(1) common points by Bézout. The degree and fibre sizes of each multiplication map are bounded at fixed parameters, including inversion if the sign is negative. Deleting all sites incident with these exceptional pairs costs O_(b,m,Δ,r,s)(1). The remaining transitions i→j therefore obey an exact translated equality of the two curve images.

The directed graph of such transitions has no cycle. Going around a cycle of length l would give [r^l]C_i equal to a translate of [(±s)^l]C_i, by composing the multiplication identities and offsets. Traverse twice if necessary to make the net sign positive. The stabilizer-degree theorem for the torus or abelian variety then makes C_i a coset since the two separable scaling parts differ. Such components were removed.

## Counting unmatched sites

On integers the displayed affine relation defines a partial injective map from x to y. After the deletions each surviving directed path visits distinct components, so it has at most m sites and there are no directed cycles. Removing one site increases the number of path ends, equivalently unmatched outgoing sites, by at most one. There were initially k unmatched sites; after removing o(n) vertices there are at most k+o(n) ends, but at least (n−o(n))/m are required. This proves the vertex estimate.

Finally, on rE(A) consider the gap graph of sE(A). A missing edge is a distinct missed directed-positive gap when E(A) is B₃. If at least n²/4−o(n²) edges are missing the asserted inequality already holds. Otherwise, along any subsequence lying a fixed amount below this normalized threshold, the finite edge-count lemma supplies a signed template on more than n/2 sites. Its missing-site count k is at least (1/m−o(1))n, and the outsiders miss at least k(n−k−2) edges between them and the template. This gives the stated lower limit.
