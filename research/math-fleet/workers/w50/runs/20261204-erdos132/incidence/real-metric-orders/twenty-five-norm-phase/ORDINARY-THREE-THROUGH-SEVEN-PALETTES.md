# Three to seven distances in arbitrary disjoint planar groups

Let G₁,…,Gⱼ be finite planar point sets, counted separately even when their geometric images overlap. Let n be at least the sum of their orders. Count unordered pairs only within each group. If exactly k distinct positive distances occur and 3 ≤ k ≤ 7, at least two of the k occur on at most n pairs. No arithmetic hypothesis on coordinates or restriction on the number of groups is needed. A single group gives the Erdős 132 conclusion for every planar configuration using three through seven distances. For n≥5 any configuration using exactly two distances has n=5 and is a regular pentagon, with five edges of each distance.

The statement applies to any partition of a single configuration whose internal lengths never occur between groups. When all pairs are included, its two rare internal lengths still have the same multiplicities. Without this separation the statement is about within-group multiplicities only.

## Large groups from the pair budget

Write m for a group order, E=Σm(m−1)/2 and L=n+1. The largest internal distance has at most n edges: whenever it occurs in a group, it is that group's ordinary diameter, whose planar graph has at most m edges. Suppose it is the sole rare length. Then E≥(k−1)L+1, forcing at least one group of order 2k or larger. Otherwise E≤(k−1)Σm≤(k−1)n. At k=3,4,5,7 the bounds g(2)=5, g(3)=7, g(4)=9 and g(6)=13 imply that every 2k-point subset of this group realizes every one of the k distances. Here g(j) is the largest order of a planar set using at most j positive distances. For k=6 a twelve-point anchor can have five distances; we address it separately.

To transfer information from an anchor to all groups, use the actual shared squared-distance values, normalized by any common positive factor. A colour of degree at most two at every vertex of every group has total edge count at most n. It suffices to certify a nonmaximal such colour, or two distinct colours with that edge-count bound. In a few cases degree three can occur, but exact pinned extensions still bound the edge count.

## Planar circle and pin certificates

If three distinct sites A,B,C are all at squared distance R from another site, their mutual squared distances u,v,w satisfy

    R·(2uv+2uw+2vw−u²−v²−w²)=uvw.

They are noncollinear, since a line meets a circle in at most two points. This identity follows from the circumradius and Heron formulas or the planar Gram determinant. If no unordered triple from the common squared palette satisfies it, the R-colour has maximum degree two everywhere.

The programs algebraic-metric-pins.mjs and six-site-palette-elimination.mjs certify nonexistence in algebraic squared palettes. In the power basis of a listed algebraic parameter, clear denominators prime to p=1009. If the Heron equation and the defining polynomial are coprime modulo p, their resultant over the rationals is nonzero and they have no common root. This checks all real conjugates at once. For rational spectra the same test specializes their constant entries.

For a hue admitting a three-spoke, the programs also give a finite upper bound on its edge count. Fix the three neighbors as A,B,C with AB²=a, AC²=b, BC²=c. Put d=a+b−c and Δ=4ab−d². Encode any site X by its two scalar products x=2(B−A)·(X−A), y=2(C−A)·(X−A). If AX²=u, BX²=w, CX²=q, its encoding is (a+u−w,b+u−q). Its squared norm is (bx²−dxy+ay²)/Δ. The common center has encoding (a,b). Vertex distances and compatibility are obtained from the same form on differences. Specialize the irreducible coefficient parameter to the displayed root modulo p. The three anchor lengths are nonzero, and RΔ=abc, so Δ remains invertible. Each actual vertex outside the triangle has one of the enumerated palette triples; distinct vertices stay distinct because their squared distance specializes to a nonzero palette entry. Thus every real group with this pin injects as a compatible labelled clique. The recursion checks all subsets of compatible extensions geometrically possible, and may include extra finite-field cliques. Bounding all enumerated cliques bounds every real one. All field entries used as colours are pairwise distinct and nonzero in each four-pin replay.

## Three squared lengths

Amit–Claude's six-point certificate catalogue has 20,229 surviving words on at most six labels. Seven use exactly three labels, with indices 2,82,282,295,6162,8183,11638. Normalize the first squared length to 1 and name the others x,y. From each of the six Gram bases and every 3×3 minor of its doubled Gram matrix, the replay computes exact rational polynomial consequences using primitive BigInt coefficients. The printed bases give the following necessary solutions after discarding zero or repeated squared distances.

| Word | Necessary squared palette in label order | Labels with edge count at most group order |
|---|---|---|
| 2, 282 | (1,3,4) | 1,2 |
| 82 | (1,y/2,y), y²−8y+4=0 | 0,2 |
| 295 | (1,2,y), y²−4y+1=0 | 1,2 |
| 6162 | (1,5−y,y), y²−5y+5=0 | 1,2 |
| 8183 | (1,(y−1)²,y), y³−5y²+6y−1=0 | 0,1,2 |
| 11638 | (1,1/4,3/4) | 0,2 |

Labels are zero-based. At 82 the first hue has one three-spoke anchor triangle and eight compatible clique visits, with maximal excess zero over group order. The third colour has no three-spoke. At 295 exchange the roles: the second colour has no three-spoke and the third has the same bounded clique profile. The other rows need only the Heron test.

## Four and five squared lengths

The eight-point certificate catalogue has 1,565 words; fourteen use four labels. Their complete algebraic solution lists reduce to fourteen displayed entries in algebraic-metric-pins.mjs. In eleven rows at least two colours have no three-spoke. In row 188 the single displayed pin-free value 2 is strictly below max(t,4−t), since t²−4t+1=0 and t≠2. In row 494 the pin-free value (1+t)/2 is strictly between the distinct positive entries 1 and t. In the last case, row 495, double every squared level to give (2,1,t,2t), t²−4t+1=0. At t=151 modulo 1009 each of the first and fourth colours allows one three-spoke triangle. Their four clique visits give at most four target edges for each order four through six, so both colours have at most m edges. This applies to either real conjugate of t because the quadratic is irreducible.

At ten sites the complete catalogue on at most six distances has 228 words; nineteen use five labels. The aligned exact solution records give the nineteen entries replayed in algebraic-metric-pins.mjs. In every row at least two of the five squared radii admit no three-neighbor pin, even when the three neighbors belong to a different group from the ten-site anchor. This includes all four nonrational rows 19,62,63,139, with respectively three, four, five, five pin-free colours.

## Six squared lengths

The order-12/13, at-most-six-distance classification has fifteen 12-site models and three 13-site models. If any group of size at least twelve realizes six colours, the geometric catalogue fixes its palette. The two lattice palettes are {1,3,4,7,9,12} and {1,3,4,7,9,13}. Neither admits a three-spoke at the nonmaximal square 9, by the circle equation. The remaining six-hue palettes are those of R12, R13, and R11 plus center, up to scale. The radius contribution in the relevant centered R12 model is already a chord. The regular R12 has the three pin-free chord steps 3,4,6. All chord steps of R13 and all five chord steps in R11 plus center pass the same pin-free test. For a regular m-gon with circumradius one, put T=2cos(2π/m), C₀=2, C₁=T and Cⱼ₊₁=TCⱼ−Cⱼ₋₁. Step j has square 2−Cⱼ. The code uses the real cyclotomic minimal polynomial of T, adding squared radius 1 where required.

Otherwise every group of size at least twelve is the unique twelve-point five-distance set; none is larger. Its squared spectrum is P={1,3,4,7,9}, with multiplicities (24,15,12,12,3). All its occurrences use the same scaling: any two five-subsets of the six common levels overlap in at least four, and distinct scalings of P overlap in at most three levels. The palette is thus P with an arbitrary sixth positive q outside P. The previously archived proof DEEPEST-GRADE-DIAMETER-OR-RHOMBI.md, section Six terminal hues, and unknown-sixth-hue-ordered-pins.mjs use only real planar geometry in this case. For q<9, every group has at most m square-4 edges. For q>9 the full four-pin certificate gives C(m,2)+2f₉≤7m in every group with a three-spoke at square 9. Groups with no such pin have f₉≤m. Their order is at most eleven or they are the twelve-site model with f₉=3, giving the same weighted inequality. Summing it contradicts E≥5L+1 and f₉≥L.

## Seven squared lengths

Every fourteen-site subset of the large group uses seven colours. In the complete fourteen-site seven-distance catalogue its squared palette is either A={1,3,4,7,9,12,13}, or that of a regular 14-gon, a once-punctured regular 15-gon, or a regular 13-gon plus its center. The 81 lattice models all use A. For this palette neither 9 nor 12 permits a three-spoke; the complete 84 Heron tests for each can also be found in checks/six-distance-facets/SevenLatticeRadii.lean. In each of the three regular-polygon palettes at least two chord radii are pin-free by the exact cyclotomic check. This completes the contradiction for each k.

## Scope, dependencies and replay

Amit–Claude's ordinary classifications and discarded-word certificates are mathematical inputs; assembly of this result into a native Lean proof is outstanding. The aligned small-catalogue inputs all use alonamit1729/planar-distance-sets at revision f60293a1805d5574a842e128c09d9d1d884dc78c, under seven-distances: certificates/L6.json, certificates/L8.json, fourteen/solutions8.json, data/L10.json, data/solutions.json, fourteen/result.json. Their certificates/README.md gives the inductive coverage of real words. The independently checked order-12/13 geometric catalogue is at checks/six-distance-facets/all-twelve-thirteen-metric-profiles.json. Szöllősi–Östergård supplied the complete order-13 similarity classification; Shinohara and Wei give the relevant five- and six-distance extremal bounds. Replays from this directory:

    node algebraic-metric-pins.mjs
    node six-site-palette-elimination.mjs
    node unknown-sixth-hue-ordered-pins.mjs

The first two outputs are preserved in the matching JSON receipts. These field-independent arguments establish two rare lengths whenever the total number of distances is at most seven and n≥5. Many configurations use eight or more distances; the unrestricted all-size problem and its upstream theorem are still open.
