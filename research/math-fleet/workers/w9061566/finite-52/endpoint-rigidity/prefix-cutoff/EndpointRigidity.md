# Sharp loss at the nineteen smallest distinct sums

Let A be a finite set of integers, with at least 19 distinct sums and at most seven ordered representations of each integer. For the nineteen smallest distinct sums, the total of δ(r)=6r+7(r mod 2)−r² is at least **64**. The set {0,1,2,3,4,5,6,8,10,12,15} attains 64. By reflection, the nineteen greatest distinct sums satisfy the same bound. In particular, when |A+A|≥38, the energy is at most 6|A|²+7|A|−128. The support hypothesis follows from |A|≥20 because |A+A|≥2|A|−1.

**Seven-sum classification.** Order the pairs (i,j), i≤j, of sorted elements by both coordinates. A new sum consumes a nonempty selection of minimal cells outside the order ideal already consumed. In a nonempty row i, the occupied cells extend from (i,i) through (i,i+ℓᵢ−1), with strictly decreasing positive row lengths. Row zero can extend one cell, and another row can extend when the preceding length exceeds its length by at least two. A diagonal can start a row if the last length is at least two, or if the ideal is empty. Every chosen off-diagonal extends a single row and contributes two representations. Starting a row contributes one. There are at most three off-diagonal additions. These finite rules overapproximate all possibilities, since they omit the bound on the number of elements and the arithmetic requirements on ties. The 27-line loop in endpoint-rigidity.py records all seven-step paths with total loss at most 60. The five sequences it gives are

| Loss | Ordered representation counts |
|---|---|
| 56 | 1,2,3,4,5,6,6 and 1,2,3,4,5,6,7 |
| 60 | 1,2,1,2,4,5,6 and 1,2,2,1,4,5,6 and 1,2,2,2,2,2,2 |

Translation makes min A=0. Write d for the first positive point. In the first two sequences of loss 60, the third and fourth sums must be 2d and a new point e≠2d in either order. Indeed, the first sum after d can only be 2d or a new point. If a new point occurs first, the first later diagonal is 2d. Its single representation excludes 2d from A. The fourth sum in the ordering with 2d first has to arise from a new point, since the available elements are 0,d. Thus the elements before the fifth sum are exactly 0,d,e. Its count four requires adding the new point d+e and using the old strict pair {d,e}. The sixth sum cannot exceed 2e, and its odd count requires a new diagonal. The only available diagonal after 2d and at most 2e is 2e. Among the old points 0,d,e,d+e, the only pair summing to 2e is {e,e}, since d+e<2e and 2d+e≠2e. Adding 2e creates only two further ordered representations, contrary to the required five.

In the all-twos sequence except for its first entry, 2d is absent from the first seven support sites because its count is odd. Below 2d each positive sum is a single element of A with its two ordered representations using zero. If the next site is still below 2d it costs eight. If the next site is 2d it has one or three representations and costs at least twelve. Either case exceeds the hypothesized total 60.

**Rigidity at loss 56.** The sixth sum s has six ordered representations. All six different first summands are among the points in [0,s]. Conversely each point in this interval is itself a sum (translate by zero). Thus exactly six points lie there and they comprise all six sums in [0,s]. This six-point set is closed under reflection at s. For any of its x≥y, (s−x)+y is a sum in [0,s], and reflecting again gives x−y. A finite set of nonnegative integers containing zero and closed under nonnegative differences is an arithmetic progression with common difference its least positive point: repeated subtraction reaches zero from every element, and applied to its largest element gives every multiple up to the largest. Hence these six points are 0,d,…,5d.

The seventh sum occurs no later than 6d. A first nonmultiple of d before 6d would have exactly two representations, as its only earlier possible summands are multiples. At 6d the old points give five representations, so the required count six or seven forces 6d∈A and r(6d)=7.

All nonzero values of δ(r) are at least eight and divisible by four. To keep total loss below 64, every subsequent supported site up to the nineteenth must have count six or seven. The first nonmultiple of d below 18d would have count two, and its ordinal among distinct sums would be at most 19. For normalized target n=7,…,18 along the remaining lattice the number from previous choices is given below. An optional new point changes only that count by two at this target.

| n | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Prior count | 6 | 5 | 6 | 5 | 6 | 5 | 6 | 6 | 4 | 7 | 4 | 8 |
| Forced addition | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 0 | 1 | 0 | 1 | impossible |

All these targets already have representations, so zeros cannot advance the induction. The forced count at 18 exceeds seven. This eliminates every possible total below 64. Direct convolution of the attaining set gives the first nineteen counts 1,2,3,4,5,6,7,6,7,6,7,6,7,6,6,6,7,4,6; its global maximum count is seven. The enumeration and direct convolutions are reproduced by endpoint-rigidity.py.
