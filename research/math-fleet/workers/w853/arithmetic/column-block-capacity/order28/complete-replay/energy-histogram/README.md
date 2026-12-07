# The squared-displacement distribution at order 28
Let d_j be the distance receiving label j and L=sum (d_j-j)^2 for a permutation of 1,...,27. The completed 28-by-28 reflection-scale test compares every labelling at L>=144 with the natural one. The attached coefficient table enumerates exactly 916169402012355 labellings at L<=142. There are 72 even coefficients, from zero to 142 inclusive. All L are even since d_j^2 and d_j have the same parity and the sums of the labels and distances agree.

Two independent transfers computed the integers. The first appends d at position k+1 and increments the degree by (d-k-1)^2. With occupied set M, the minimal future energy pairs the sorted unused distances with the increasing remaining labels. Pruning a partial degree exceeding 142 after adding that minimum is exact. This variant stores the integer coefficient array independently for every first distance as well as for the unrestricted root.

The second transfer sets A_k=sum_{j<=k} d_j-k(k+1)/2. The subset of k distinct positive integers attaining the minimum sum is the initial interval, so A_k>=0. Also
```
sum_k A_k = sum_j (28-j)(d_j-j)
          = sum_j j^2 - sum_j j d_j = L/2.
```
The transfer walks backwards through predecessors of M, shifting by the single integer A_k common to all predecessors. It builds its mask list separately by splitting 1,...,27 into two ordered lists, using the exact minimum total displacement of any ordering that realizes that mask at level k. Dropping masks whose sorted used/unused groups already cost more than 142 cannot remove a contributing permutation. No level needs more than 880 masks. Both recurrences are over nonnegative integers.

Every coefficient agrees between the two transfers and also with the sum of its 27 first-distance-conditioned coefficients. A direct permutation enumerator at orders 2 through 9 supplies a third control, for every coefficient in the same range. The histogram concerns finite energy counts. It alone makes no permanent comparisons in the low-energy region.

To replay run `node replay.cjs` beside the two sources and receipt. The exact-energy shortest-path routine uses the same sorted-mask bound to minimize an integral assignment cost, with directed log coefficients checked separately wherever the method is used.
