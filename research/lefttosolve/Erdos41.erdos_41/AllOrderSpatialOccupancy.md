# Entire-axis sliding occupancy for an ordinary B_h set

Let h≥2 and let A⊂ℕ be ordinary B_h, so two multisets of h elements of A with the same sum are equal. A can be infinite. For R≥1 and x∈ℤ put n_R(x)=|A∩(x,x+R]| and M_R=max_x n_R(x). Let D denote the positive differences of A. Padding equal short sums by common sites shows that each d∈D has unique endpoints.

For any nonempty finite anchor set T⊂A of size m≥2 and diameter d_T, write K=binom(m+h−4,h−2). Then the following global two-scale estimate holds:

    K Σ_{x∈ℤ} n_R(x)(n_R(x)−1)
      ≤ (h−1)(R−1)[R+2(h−2)d_T].

One may take T in any length-L window attaining M_L and replace d_T by L−1. At L=R the result gives

    Σ_{x∈ℤ} (n_R(x)−1)₊^h
      ≤ (h−2)! (h−1)(R−1)[R+2(h−2)(R−1)].

In particular the leading constant is (h−2)!(h−1)(2h−3). For h=3 the sharper distributional estimate is (M_R−1)Σ_x n_R(x)(n_R(x)−1)≤2(R−1)(3R−2). These are estimates over every integer starting point on the entire number line. At any fixed R only finitely many starting points contribute: a nonzero term requires a native difference less than R, each with unique endpoints.

## The triangular count and the signed padding bound

For every H≥0,

    K |D∩[1,H]| ≤ (h−1)[H+(h−2)d_T].

For each d=g−l>0 in this range, choose any multiset V of h−2 sites from T excluding g. At least K choices remain since at least m−1 sites are available after the exclusion. Charge (d,V) to g−l−sum(V). This signed label lies between 1−(h−2)max T and H−(h−2)min T. Comparing two records of equal value gives two equal h-term sums. Since g∉{l}∪V, multiset equality forces the same g in the second record. It then recovers the unordered (h−1)-multiset [l]+V. Marking which element is l gives at most h−1 different records, including repeated elements. This proves the finite budget. For h=2 the multiset V is empty, K=1 and the proof reduces to uniqueness of the directed difference.

Every old pair at distance d<R lies inside exactly R−d integer windows of length R. Consequently

    Σ_x n_R(x)(n_R(x)−1)
        = 2 Σ_{d∈D∩[1,R−1]} (R−d)
        = 2 Σ_{H=1}^{R−1} |D∩[1,H]|.

Multiplying by K, applying the integral signed budget and summing the arithmetic progression gives the displayed two-scale result. If M_R≤1 the critical moment is zero. Otherwise K≥(M_R−1)^(h−2)/(h−2)!, and for every x,

    (n_R(x)−1)₊^h ≤ (M_R−1)^(h−2) n_R(x)(n_R(x)−1).

This proves the global critical moment. At general anchor scale L the triangular weight is important. Under a lower model M_L≥c L^(1/h), the continuous leading expression [R+2(h−2)L]/L^((h−2)/h) is minimized at L=R/4 for every h>2. No growth bound on A was used in the exact integral inequality.

## Uniform clustering and scale sharpness

For 0<η≤1, the origins with n_R(x)≥1+ηR^(1/h) have total cardinality at most (h−2)!(h−1)(2h−3)R/η^h. An elementary covering argument controls the number of clusters too. Select exceptional windows from left to right with disjoint site intervals. If k=ceil(1+ηR^(1/h)), each selected interval spends binom(k,2) distinct differences in [1,R−1], disjoint across the selected intervals. Use the anchor padding bound with any one of those intervals as T; it has at least k sites. Since binom(k,2)≥(k−1)²/2 and K≥(k−1)^(h−2)/(h−2)!, at most 2(h−2)!(h−1)²/η^h windows are selected. All exceptional origins lie in intervals of at most R integer origins following the selected starts. If the origin set is nonempty it has a least element since A⊂ℕ and R is fixed. This conclusion is invariant under moving the anchors or translating the row.

The R² spatial order of the critical moment cannot be improved uniformly over all finite B_h rows. For a prime p>h, assign each 0≤j<p the integer with h digits (j,j²,…,j^h mod p) in base hp. Summing h such numbers produces no carries. Equality of sums gives equality of the first h power sums in F_p, and Newton's identities determine the h elementary symmetric functions since 1,…,h are invertible. Hence the h input multisets agree. All p sites lie in an interval of diameter at most (hp)^h. At R=2(diameter+1), at least R/2 starting points contain the whole row, so the critical moment is at least (R/2)(p−1)^h ≫_h R². This sharpness statement uses an unbounded family of finite rows; it does not require a single infinite extremizer.

The full-gap anchor method is related to the previous rank-indexed free-anchor bounds at git 92cdea0dbde46fb220fddf8018a597c6d9b1e39c. Here the triangle comes from an exact identity for all spatial translations and permits independent anchor and measurement windows. UniformDoubleHitClusters.md applies a related cubic budget to the more specific excess in an anchored signed-gap matrix. The present estimates do not assert the unrestricted zero liminf.

The companion checkers/verify_all_h_spatial_occupancy.mjs compares a sweep of actual occupancy changes with a separate pair-distance count, then tests the integer two-scale charge and critical moment on 305 cases. It independently checks every multiset sum of the finite no-carry moment rows used, through h=5 and p=17. All coordinates and moment bounds use exact integers.
