# A sharp near-equality obstruction for three occupied residue digits

Let B be a first residue digit containing m physical sites, and let A,C be two other digits with a,c sites. Assume their first digits are noncollinear, the cross edges use at most q true lengths, p=a+c, and max(a,c)≤q−1. In the stable F25 setting of this directory, both following ranges are impossible:

* p=q+1, q≥5, and m≥q²−2.
* p=q+2, q odd with q≥7, and m≥q(q+1)/2−2.

The proof uses planar circle intersections, the five-element residue line, and the numerical bounds below. In particular the obstruction concerns arbitrarily large configurations at the near-extremal radius-pair count.

## Witness counting

Both ranges have m>2⌊q²/4⌋. For two distinct anchors in A, a nonperpendicular initial difference forces a nonzero leading increment between the two true squared distances to a point in B. The ordered pairs of slots permitting that increment form an oriented triangle-free graph on q vertices (clusters of a fixed leading tag lie on a cyclic length-five grading); each unordered pair has at most one orientation. Mantel's bound and the two-circle intersection bound give at most 2⌊q²/4⌋ sites in B. Hence every pair of anchors in A is initially perpendicular to BA; likewise for C.

Say a B-pair is witnessed by a pin with equal distances to its two members. Its physical perpendicular bisector contains the B-pair midpoint, which reduces to B. Noncollinearity precludes witnesses in both A and C. Two in the same outside digit would have initial difference parallel to its line to B, contradicting the preceding perpendicular condition and anisotropy. Each B-pair therefore has at most one witness. Pairs witnessed in A and C have two different fixed initial directions H and V.

For a pin with q possibly empty slots of sizes fᵢ, let e=Σ binom(fᵢ,2)−F, where F is the minimum, attained at balanced slot sizes. The sum of its excess e over the p pins and the number of unwitnessed pairs is K=binom(m,2)−pF. Cauchy's inequality gives

    p(m²/q−m) ≤ m(m−1),     m ≤ q(p−1)/(p−q).

Set r=(p−1)/(p−q). In the two cases r=q and r=(q+1)/2 respectively. It remains to consider m=qr−b with b=0,1,2. Balanced slots have b copies of r−1 and q−b copies of r. Since p(r−1)=qr−1, direct substitution gives K=b(b−1)/2. Thus K≤1. A pin has block sizes at most r+e, because each balancing move from a group of size greater than r to a smallest group saves at least one pair.

## All first child digits of B are collinear

The first nontrivial residue split of B can have at most one pair of child digits whose direction differs from H,V. Delete one child incident to such a pair if it exists. The others have every pair in H or V and hence are collinear (in coordinates along H,V, a noncollinear triangle has a side on neither axis). They number at most five, so there are at most six original children. One has at least ⌈m/6⌉≥2 sites. All other children must be on one of the two axes through this heavy child; otherwise there would be at least two unwitnessed site pairs. If both arms are nonempty each contains exactly one site because all cross-arm pairs are unwitnessed and K≤1. A point in either arm then has m−2 neighbors along one of H,V. But every physical vertex has at most (q−1)(r−1)+1 such neighbors: its at most q−1 eligible pins give r−1 each, plus the total slack allotted to excess or unwitnessed edges. Since m−2≥qr−4>(q−1)(r−1)+1 (q+r>6), this is impossible. Therefore all child digits lie on a single allowed line.

## Variance bound for the final cut

For a bipartition of B with smaller side k, let jᵢ of the fᵢ sites in each radius class belong to that side. Completing squares and applying Cauchy yields the exact general bound

    Σ jᵢ(fᵢ−jᵢ)
      ≤ [Σfᵢ²]/4 − (k−m/2)²/q
      = k(m−k)/q + [Σfᵢ²−m²/q]/4.

Here Σfᵢ²−m²/q equals b−b²/q+2e. Every cut between an entire child and its complement is wholly in one direction H or V. At most q−1 pins witness its edges. Its size L=k(m−k) must therefore obey

    L ≤ (q−1)L/q + (q−1)(b−b²/q)/4 + K,
    L ≤ q(q−1)(b−b²/q)/4 + qK.

The addition of K pays simultaneously for all excess (coefficient one half) and any unwitnessed edge (coefficient one). For b≤2 the right side is at most q(q−1)/2+1. Meanwhile L≥m−1≥qr−3. In the smaller-r case qr−3=q(q+1)/2−3>q(q−1)/2+1 because q>4. This contradiction finishes both families.

For nine pins split as (3,6) or (4,5), taking q=7 excludes every m≥26 whenever at most seven true cross lengths are available. Thus in particular (3,6,27) and (4,5,27) in the 33-extra grade and their 28-site analogues in the 34-extra grade are excluded by the same inequality.
