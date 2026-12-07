# Many essential dyadic levels force superlinear rarity

Let L be the number of realized squared distances in the relatively irrational complete dyadic class. Under the same hypotheses as essential-terminal-sharp-asymptotic.md there is an absolute constant c>0 with

    R ≥ c n min(L,n^(1/7))    for n≥79.

In particular R/n tends to infinity along any sequence on which L tends to infinity. For fixed L, the height-ratio theorem in essential-terminal-four-cross-edges.md extends the following estimate from stars to the whole class: one has R≥((L+3)/2)n−O_L(n^(2/3)). These statements separate uniformity of the coefficient-two theorem over the whole family from sharpness in a multiple-level subfamily.

## Rows of distinct heights

In a reflection star every leaf has signed height equal to a fixed nonzero multiple of its positive marked square. The L levels give exactly L leaf height magnitudes. The centre cannot share any leaf's absolute height when there are two axis anchors, since the two-anchor calculation in the preceding note would put that marked squared distance in F. We can therefore choose L+1 off-axis sites with distinct absolute heights. In K₂,₂ there are four off-axis sites, at most three levels and at least L+1 distinct absolute heights by essential-terminal-four-cross-edges.md.

Write B for the m axis coordinates and D for the total number of positive distances. For distinct absolute heights, the intersection of their two spectra of distances to B has size at most 4U+2, where

    U = 1 + (32 |B−B|^4/m²)^(1/3).

The previous strictly convex grid proof yields this directly. For t such rows, the union has cardinal at least tm/2−(t choose 2)(4U+2). Its union with the m−1 positive endpoint labels has the stronger lower bound m−1+tm/2−2tU−(t choose 2)(4U+2).

For a fixed L and a star there are at most 2L+1 off-axis sites. We may assume R<((L+3)/2)n as otherwise the estimate is immediate. Then D=O_L(n), U=O_L(n^(2/3)), and m=n−O_L(1). Take t=L+1, include the endpoint labels, and use q≤4e for the number of frequent labels as in essential-terminal-sharp-asymptotic.md. This gives the stated fixed-L estimate.

## Uniform optimization

In the star case, if m<n/2 then there are l=n−m−1 leaves, so D≥l(l−1)/720≥n²/6480 for n≥79. Suppose m≥n/2. Since D≥m−1≥m/2, the quantity T=D^(4/3)/m^(2/3) exceeds one. Also |B−B|≤2D+1≤4D. Thus U≤22T and 4U+2≤90T. Put t=ceil(4D/m), so 4D/m≤t≤6D/m. If L+1<t then D>mL/4. Otherwise use t of the available rows. The overlap bound gives

    D ≥ tm/2 − 45 t² T.

Since D≤tm/4, it follows that 180 tT≥m. Substituting t≤6D/m gives D^(7/3)≥m^(8/3)/1080. In either case, after using m≥n/2, D≥(n/6500) min(L,n^(1/7)). In K₂,₂ we have L≤4 and at least n−4 axis sites, giving the same weak bound by the axis endpoint spectrum alone.

Finally, if D≥n then R>D−n/2≥D/2. If D<n, the preceding bound forces min(L,n^(1/7))<6500. Since 6R≥n−1 yields R≥n/7 when n≥79, one may take c=1/45500 uniformly. No claim of sharpness for the exponent 1/7 is needed.

The open_frontier worker independently checked the convex-grid and circle-chord inputs, recovered the many-row inequality, and independently confirmed the same exponent 1/7. These are mathematical proofs; their full Lean verification remains pending.

## Uniform fixed-level estimate

The four-cross-edge classification in essential-terminal-four-cross-edges.md supplies at least L+1 distinct absolute heights in every case. Write t=L+1. For n≥max(79,4L+2) we have e≤2L+1, m≥n/2. If R<(1+t/2)n, then D≤O(tn), |B−B|≤O(tm), and the grid-intersection bound satisfies U=O(t^(4/3)n^(2/3)). Counting the endpoint spectrum, all t axis-to-site spectra, and subtracting at most 4e frequent labels gives

    R ≥ (1+t/2)n − (5+t/2)e − 1 − 2t²U − t(t−1).

Consequently R≥((L+3)/2)n−O((L+1)^(10/3)n^(2/3)+(L+1)²), with absolute implicit constants. The same inequality holds trivially when R≥(1+t/2)n. This recovers the lower leading coefficient 1/2 per level uniformly over L=o(n^(1/7)). For each fixed L≤6 the exact integer families achieve the corresponding upper leading coefficient as well.
