# A density-free gap for four positive and two negative summands

Let A be any finite set of distinct real labels and fix a real t. A proper block is a pair (P,Q) of disjoint subsets of A with |P|=4, |Q|=2 and sum P - sum Q=t. The argument applies to any specified family of these blocks such that two distinct members share at most two coordinates with the same sign. The full family of proper B3 blocks meets this assumption by three-slot cancellation, as proved in RESEARCH_DENSE_SIX_SUM_BOUNDS.md.

Writing m=|A| and F for the family size, we prove the finite bound

    48 F <= (72/37) m^3.

Consequently an integer B3 set, with repeated summands allowed, has

    E42(t) <= (72/37) m^3 + 78m^2

at every integer t. Here E42 is the ordered four-positive/two-negative count; its repeated-coordinate estimate is proved in the companion note. This bound does not impose an interval-density hypothesis.

## Select a subset by its induced family

For a nonempty subset B let F(B) count members of the original family all six of whose labels lie in B. If F=0 the result is immediate. Otherwise choose a subset B maximizing theta=F(B)/k^3, k=|B|. Then theta>0 and k>=6. Every v in B has incidence degree at least

    deg(v) = F(B)-F(B minus {v}) >= theta [k^3-(k-1)^3].

Set X_i=a_i-t/2, so every block has signed sum zero on the X labels: the total of its four plus signs minus its two minus signs is 2. Let R=max_i|X_i|>0, H=max a_i-min a_i<=2R, and M1=(sum_i|X_i|)/k.

## Control the first absolute moment using the extremal label

For distinct i,j the following bounds refer to blocks of the induced family on B. The numbers placing both i,j positively or both negatively are at most (k-2)/2 and (k-2)/4, respectively: each block uses its two other positive labels in the first case, or four positive labels in the second, and these labels cannot recur among distinct blocks in that role. For a fixed signed orientation i positive and j negative, the three other positives in each block cannot recur, giving capacity (k-2)/3. The reverse orientation has the same bound.

Take v with |X_v|=R. In a block containing v write its role sign as s_v and the other role signs as s_j. From the exact signed sum, R equals the signed sum of the other magnitudes after multiplication by -s_v sign(X_v). To upper-bound this expression, retain only the terms with sign opposing s_v X_v. For each fixed j with X_j X_v>0 these require opposite roles; together the two orientations have capacity 2(k-2)/3. If X_j X_v<0 these require equal roles, of combined capacity 3(k-2)/4. Zero labels contribute nothing. Summing over all blocks through v gives

    R deg(v) <= (3/4)(k-2) sum_(j!=v) |X_j| <= (3/4)(k-2) k M1.

Thus M1/R >= 4 theta [k^3-(k-1)^3]/[3k(k-2)].

## Average the fixed positive-pair deficit

For each distinct positive base pair i,j the two complementary label matchings from the companion note give d_ij/(k-2)>=|X_i+X_j|/(2H+|X_i+X_j|), where d_ij=k-2-2n_ij. Since |X_i+X_j|<=2R and H<=2R, the missing fraction D averaged over distinct pairs is at least their average of |X_i+X_j|/(6R).

For independent uniform draws X,Y from these k labels,
    
    E|X+Y|-E|X-Y| = 2 integral_0^infty [Pr(X>u)-Pr(X< -u)]^2 du >= 0.

This identity follows pointwise from |x+y|-|x-y|=2 sign(x)sign(y) min(|x|,|y|). The triangle inequality 2|X|<=|X+Y|+|X-Y| therefore gives E|X+Y|>=M1. Removing the diagonal yields

    average_(i!=j) |X_i+X_j| >= [(k-2)/(k-1)] M1.

Together with the moment estimate this gives

    D >= [k-2]/[6(k-1)] * M1/R
      >= 2 theta [3k^2-3k+1]/[9k(k-1)]
      >= 2 theta/3.

The exact positive-pair count says 1-D=24F(B)/[k(k-1)(k-2)]>=24 theta. Hence 24 theta<=1-2 theta/3, or theta<=3/74. By the maximizing choice F(A)/m^3<=theta. Multiplication by 48 proves the claimed leading coefficient 72/37. The argument uses the fixed real signed sum and the pure/mixed incidences; it does not require bounds on the span, spacing, or additive rank of the labels.
