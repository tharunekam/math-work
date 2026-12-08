# A quantitative planar rank obstruction for nearly full two-pin distance tables

Let B be a finite set of m real planar sites and let p≥4 points serve as pins. At each pin at most q distinct squared radii occur, with q≥2. Assume that for every two distinct pins, the ordered pair of their squared radii separates B: two B sites never have equal radii to both pins. The radii sets may vary between pins. Put b=q²−m. When b<q, the following necessary inequality holds:
 
    [b(q−1)/(q(q−b))]² ≥ (p−3)/(3(p−1)).

In particular m=q² is impossible already for four pins. More generally b≥q²/(4q−3) for any four pins. Nine pins with seven possible radii cannot see more than 46 sites under the injectivity condition.

## Nearly complete tables

Take the q possible squared radii at pin i; if b<q every pin necessarily uses exactly q since any two columns have no repeated ordered pair. Subtract their *unweighted* mean to obtain values a_i(v) with sum zero, and rescale by a positive scalar so that Σ_v a_i(v)²=1. Every |a_i(v)|²≤(q−1)/q by Cauchy applied to the q−1 other values. Write F_i for the vector of these numbers on B, and G_i for F_i centered over the sites. The complete q by q table of any two pins would have zero cross sum. Exactly b pairs are missing, so the actual cross sum is the negative of the contribution on the missing cells.

Let D_i be the sum, over the b missing cells in any ordered table including i, of the squared i-values. It depends only on the observed level frequencies of i. Thus D_i≤b(q−1)/q and ‖F_i‖²=q−D_i. Let t_i be the sum of F_i over B. The complete sum would vanish, so t_i²≤b D_i. For i≠j the missing table and Cauchy give |F_i·F_j|≤√(D_i D_j). After centering over B,
 
    ‖G_i‖² = q−D_i−t_i²/m,
    |G_i·G_j| ≤ √[(D_i+t_i²/m)(D_j+t_j²/m)].

The right side of the second inequality follows by Cauchy in two coordinates. Put e=b(q−1)/(q²−b); then every D_i+t_i²/m≤qe. Each normalized G_i has positive norm and absolute inner product with the other normalized vectors at most e/(1−e)=b(q−1)/(q(q−b)).

## Rank from planar squared distances

The centered squared distance from a variable site X to a pin Y equals the centered function |X|² minus 2Y₁ times the centered first coordinate minus 2Y₂ times the centered second coordinate. Any additive shift in the values disappears under centering, and multiplying one column by a positive factor preserves this common span. Consequently the p unit vectors G_i/‖G_i‖ span a real space of dimension at most three. For their positive semidefinite Gram matrix H one has tr(H)=p and tr(H²)≥p²/3 by Cauchy on the at most three nonzero eigenvalues. If μ is the largest absolute off-diagonal entry, then tr(H²)≤p+p(p−1)μ², giving the claimed bound.

At b=0 this reduces to a direct contradiction: the centered columns are exactly orthogonal, nonzero, and there are more than three. In the stable-field problem, uniqueness of each equal-radius witness is established whenever all outside-pair directions are perpendicular to their displacement toward B, with two outside digits noncollinear with B. The result then applies regardless of how the p pins are distributed between those digits and does not assume balanced outer arms.