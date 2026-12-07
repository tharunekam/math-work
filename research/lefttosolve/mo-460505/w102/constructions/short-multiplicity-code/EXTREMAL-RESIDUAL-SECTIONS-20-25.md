# The 32 residual columns have \(d_2\ge20,\ d_3\ge25\)

Continue under the [extremal regular realization hypotheses](EXTREMAL-RESIDUAL-SECTIONS.md). Every rank-five subspace contains at most twelve members of \(C\), and every rank-four subspace contains at most seven.

## Rank five

If \(p\in K\), the total weight is \(12+3t\) where \(t=|K\cap C|\), and is at most 48 by the [rank-five endpoint obstruction](RANK-FIVE-PERFECT-SECTION.md). Thus \(t\le12\).

If \(p\notin K\), all 37 pivot hosts meet the rank-five space \(K\) in at least one projective point by dimension. Their intersections with \(K\) are mutually disjoint, since any two pivot hosts meet only at \(p\). At most \(t\) of them contain a point from \(C\cap K\): each residual column is on just one pivot host. We therefore find at least \(37-t\) distinct non-\(C\) points in \(K\) whose **residual** host degree is zero. A nonshort on a pivot host belongs to no other host, and a zero-weight short is on its single pivot host.

With \(a,b,c\) the [three residual intersection counts](EXTREMAL-RESIDUAL-SECTIONS.md), subtract these defects from the ordinary incidence budget:
\[
  72+12a+3b\le121+8t-(37-t)=84+9t,\qquad
  9t\le72+3a+b .
\]
It follows that \(3a+18t\le228\), so \(t\le12\).

## Rank four

The [first residual section bound](EXTREMAL-RESIDUAL-SECTIONS.md) gives \(t\le8\). Suppose \(t=8\). Distinct points of \(C\) have exactly four missing residual neighbors among the other 31.

If a residual host is contained in \(K\), it contains four of the eight columns. A line joining two of the other four meets the contained plane in a nonshort: otherwise three short axes would lie on that line. Such a pair cannot share a residual host, by uniqueness at the nonshort intersection. Each of these four columns already misses the other three, so it must be a residual neighbor of at least three of the four columns of the contained plane. The resulting at least twelve crossing secant hosts each consume two distinct nonshort points outside the contained plane. Only \(40-8-9=23\) points are available. This is impossible.

If no residual host is contained in \(K\), the [exact matching bound](rank-four-weight-receipt.json) for the secants of a ternary eight-cap says at most twelve secants can be selected with disjoint noncap interiors. Each column must be a residual neighbor of at least three of the other seven. Consequently the graph of selected secants has exactly twelve edges and is cubic. No ternary eight-cap admits this.

For the last finite assertion, normalize an independent four-subset of the cap to the four coordinate points. Such a subset exists since a plane contains at most four cap points. Extend the basis to an eight-cap by adding a point only if it is on none of the existing pair-lines. This gives 890 basis-normalized eight-caps. The [standalone checker](verify-eight-cap-cubic.mjs) generates every labelled simple cubic graph on eight vertices by filling the remaining degree of one vertex with higher-numbered neighbors. For each of the 19,355 such graphs and each of the 890 caps, it computes the two other projective points of each selected secant from \(u+v,u-v\). None of the 17,225,950 cap–graph pairs has all 24 interior points distinct. A second enumeration searched compatible secants while enforcing vertex degrees and returned zero on all 890 caps.

Thus \(t\le7\) in rank four. The 32-column code has generalized weights \(d_1\ge13,d_2\ge20,d_3\ge25,d_4=28,d_5=30,d_6=31,d_7=32\). The same \(d_2,d_3\) lower bounds hold for its rank-six subcode annihilating \(p\).
