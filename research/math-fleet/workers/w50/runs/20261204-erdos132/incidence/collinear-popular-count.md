# Popular distances in a set with a collinear subset

Let a finite planar set contain m distinct points on a line and k remaining points, with n=m+k. Let F be the number of distinct positive distances realized on at least n+1 unordered pairs, and let R be the number realized on one through n pairs. If m≥1 the line need not be a line of maximum occupancy.

## A uniform bound on every popular distance

If F≤m, then

    F(F+3−2k) ≤ k(k−1).

Indeed, orient line pairs from smaller to larger coordinate. For any prescribed set of F positive distances, the i-th line site in zero-based order has at most min(i,F) incoming marked pairs. Their sum is mF−F(F+1)/2. Each of the k exterior sites has at most two line neighbours at each distance. There are at most k(k−1)/2 pairs with both endpoints outside. Sum the three contributions for the F popular distances and compare with F(n+1).

The same polynomial inequality holds if F>m. Pair counting gives 2F(n+1)≤n(n−1), hence 2F<n for n>0. Thus F<k if F>m, which implies F(F+3−2k)≤k(k−1) when k≥2. The cases n=0, k≤1 are immediate from the definition or directly from the line and circle bounds. For any k the positive-root bound therefore gives

    F ≤ floor((2k−3+sqrt(8k²−16k+9))/2).

In particular no distance is popular when k≤1. For k≥1 this gives F≤(1+sqrt(2))(k−1). To see the latter, put t=k−1. The radical is sqrt(8t²+1)≤2sqrt(2)t+1. The m−1 distances observed from an end of the line subset to the other sites on its line are distinct. Consequently R≥m−1−F for m≥1. This proves uniform divergence whenever m−(1+sqrt(2))k tends to infinity. It bounds the number of *all* popular lengths using k alone.

## The two-exterior-site case

For k=2 the bound gives F≤2. In fact F≤1. Here is the equality obstruction. If F=2, pair counting implies m≥3. Both popular distances u<v must attain equality in every intermediate bound: the line contributes 2m−3, each outsider contributes four cross edges, and its pair with the other outsider contributes one. The first three line sites form a triangle all of whose edge lengths belong to {u,v}. Their two positive successive gaps must both equal u and v=2u. Every later site has both predecessors at distances u and 2u. Induction makes the entire line an arithmetic progression of difference u: its predecessor at distance u is in the progression and the new site exceeds its former largest term. 

Translate and scale so the line sites have integer abscissae and u=1. Each outsider (x,y), with y≠0, would see two line sites at distance 1. Their horizontal separation is a positive integer strictly less than 2, hence 1. Thus x is a half-integer, y²=3/4. Two line contacts at distance 2 would have squared horizontal separation 4(4−3/4)=13. No integer has square 13. This contradiction proves the assertion. It implies R≥m−2=n−4 for all such sets. One popular length is attainable for each m≥4: use abscissae 0,…,m−1 and outsiders (1/2,sqrt(3)/2), (5/2,sqrt(3)/2). The unit length already occurs on (m−1)+4=n+1 pairs.

The unrestricted Erdős problem still includes sets without a large collinear subset. This proof handles their collinear-subset parameter only.
