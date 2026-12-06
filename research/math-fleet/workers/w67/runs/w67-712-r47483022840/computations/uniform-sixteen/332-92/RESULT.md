# Excluding 332 ordinary triples and 92 directed pairs on sixteen colours

Consider a tetrahedron-free repeated-colour template with 332 ordinary triples and 92 directed pairs. It has 28 blank pairs, those joined in neither direction. A hole is a missing ordinary triple containing no pair of arcs with a common source. Write h for their number, hᵢ for the number through i, bᵢ for blank degree, dᵢ=6+uᵢ for outdegree and Dᵢ for ordinary degree. A fork on a triple has a unique source. Counting forks gives Σu=−4 and Σu²=20−2h. Thus h≤8.

The hereditary eleven-hole bound gives at most 271 ordinary edges after any single deletion. Write Dᵢ=61+gᵢ, where gᵢ≥0 and Σg=20. Counting missing triples containing i gives

    Σ(j→i) uⱼ = 5bᵢ−16−hᵢ−uᵢ(uᵢ+1)/2−gᵢ.

Indeed these missing triples consist of i's own forks, dⱼ−1 forks at each incoming source j, and the hᵢ holes. Put Qᵢ=uᵢ(uᵢ+1)/2. Since Qⱼ≥0 and Qⱼ≥uⱼ for integral uⱼ, and ΣQ=8−h, the identity implies 5bᵢ≤24+gᵢ−(h−hᵢ).

Any set C meeting all holes has Σᵢ∈C(bᵢ−1)≥12. Its complement has a fork on every four-set, so its blank graph has at most as many edges as vertices, by the blank-cycle characterization. Deleting C removes at most Σᵢ∈C bᵢ of the 28 blank edges. A two-element cover therefore forces bᵢ+bⱼ≥14 and gᵢ+gⱼ≥70−48=22, contradicting Σg=20. This also rules out smaller covers by extension. Hence h≥3 and every point misses at least two holes.

Now Σu²≤14, so uᵢ≥−3. Cauchy–Schwarz gives Σ|u|≤√224<15 and hence negative mass at most nine. The incident identity gives bᵢ≥2. The complete sixteen-point ordinary bound is 335. Deletion averaging gives an ordinary bound of 406 at seventeen points. Duplicating colour i in the template produces an ordinary seventeen-point family with exactly 332+Dᵢ+dᵢ edges, so gᵢ+uᵢ≤7. Combining the two upper bounds gives 5bᵢ≤31−uᵢ−(h−hᵢ)≤32. Thus bᵢ≤6.

If h=3, the three holes are pairwise disjoint. The minimum-degree point from each hole forms a cover, whose three degrees sum to at least fifteen. The nine supported points contribute at least 45 and the other seven contribute at least 14. This exceeds Σb=56.

## The remaining hole systems

For each possible blank triangle T which is not a hole, let m count outsiders occurring in a hole with two points of T. Every other outsider must send at least two arcs into T, since the four-set with T must contain a fork or a hole. The counts of these incoming arcs and their weighted sum at T satisfy the three incident identities. For each signed-degree histogram the native checker bounds each individual incoming weight by the sum of the smallest and largest admissible numbers of other deviations. It intersects the resulting g interval with 0≤g≤7−u and g≥5b−24+h−hᵢ. It then minimizes and maximizes the aggregate incoming weight subject to the total incoming count, allowing any m outsiders the exemption. The independent Python verifier checks every rejected signature by exact subset enumeration at each point and integer dynamic programming over the outsiders.

Let F consist of the holes and all triples still possible as nonhole blank triangles. On any nonempty set avoiding F the blank graph is a forest, by the blank-cycle characterization. A graph on n≥1 points with this property has at most n−1+|F| edges. Induct on n, with n≤2 immediate and the forest bound handling |F|=0. Sum the bounds after single deletions. This gives (n−2)e≤n(n−2)+(n−3)|F|, strictly less than (n−2)(n+|F|) for |F|>0. Integrality proves the claim. In particular |F|≥13. After deleting i the bound gives bᵢ≥14−|F avoiding i|. After deleting i,j it gives bᵢ+bⱼ≥15−|F avoiding i,j|.

| Holes | Shapes | No two-point cover | At least 13 triples in F | Singleton bound | Pair bound |
|---:|---:|---:|---:|---:|---:|
| 4 | 66 | 8 | 0 | 0 | 0 |
| 5 | 445 | 124 | 6 | 0 | 0 |
| 6 | 4,277 | 2,097 | 312 | 1 | 1 |
| 7 | 53,286 | 38,142 | 1,269 | 26 | 0 |
| 8 | 844,165 | 735,602 | 23,128 | 0 | 0 |

The only survivor has seven nonzero point-incidence masks (21,26,38,41,3,12,48), indexing its six holes by bits. The three points with masks (21,26,38) meet all six holes. So do the three with masks (3,12,48). Their blank-degree sums are each at least fifteen. The first three points each miss three holes, the second three each miss four. Consequently their six nonnegative g values sum to at least 5·30−6·24+3·3+3·4=27, contradicting the available twenty.

## Replay

Run `python verify.py` with Python 3.10+ and a C++20 compiler. Alternatively `python verify.py --eight-roster PATH` reuses the eight-hole roster after checking its SHA-256. The generator extends from the empty system, canonically renaming hole labels at each stage. The eight-hole input digest also appears in the sibling eight-holes packet. The hereditary 171 bound is in the eleven-hole-exclusion packet and the ordinary 335 bound in the sibling sixteen/ordinary336-exclusion packet. These are finite computations outside Lean. The registered limiting-density problem remains open.
