# A paired redistribution and exact certificates for n = 17 through 39

**Result.** For every n=17,…,39, the rounded H2 difference has a nonnegative rational certificate by permutation means of monomials times squared coordinate differences. Consequently all coefficients of the original cumulative polynomial are nonnegative in each of these 23 dimensions. The method below gives a sufficient three-dimensional test for any n. A proof that this test passes uniformly is still open.

## One fixed law of pair redistributions

Write A for the multinomial count law of r=2n−2 independent uniform choices. To obtain the rounded RHS count law C, draw a fair subset S, fold the full subset into the empty subset, set s=|S|, and write r−2s=qn+t with 0≤t<n. Independently given s, draw a uniform t-subset R and put Cᵢ=q+2·1(i∈S)+1(i∈R).

In a count vector choose a maximum matching between coordinates of value 1 and of value 3, uniformly among the possibilities (or symmetrize after a fixed matching). Treat the g matched pairs independently. With probability 3/4 keep the pair unchanged. With probability 1/8 each replace its ordered entries (1,3) by (2,2) or (0,4). Denote the result by C′. For any one pair the change in the expected monomial is exactly 1/8 times

    a^(c−eᵢ−eⱼ) (aᵢ−aⱼ)².

The increments for different pairs telescope, since every conditional increment has this form with nonnegative monomial multiplier. Hence the expected monomial of C′ minus that of C already has a rational square certificate. Every entry of C′ is at most 4.

For a vector k of total r let Hⱼ(k)=Σᵢ(j−kᵢ)₊. A vector u of the same length and total as k majorizes k exactly when Hⱼ(u)≥Hⱼ(k) for all integer j. If k is bounded by 4, only j=1,2,3 need checking: at j≥4 its Hⱼ equals nj−r, always a lower bound on Hⱼ(u). Use coordinates

    X(k) = (H₁(k),H₂(k),H₃(k)−(n+2)).

The final shift is harmless and equals Σᵢ(kᵢ−3)₊ in the third coordinate. A coupling X(A)≥X(C′) therefore gives a coupling of exponent shapes in exact majorization order. A unit balancing step from donor entries U≥V+2 to U−1,V+1 gives, after pairing the two assignments of variables x,y, the polynomial

    (xy)^V (x−y)² Σ_{j=0}^{U−V−2} x^j y^(U−V−2−j).

Averaging over coordinate permutations and telescoping such steps yields a rational square certificate for the donor mean minus the target mean. Combining both stages proves H2 under the three-dimensional coupling condition. No monotonicity or optional sampling assumption on the unmodified pair law is used.

## Exact grid certificates

The left mass at each signature is computed by counting labeled assignments of r balls. If z,o,t boxes have counts 0,1,2, respectively, there are h=n−z−o−t heavy boxes receiving N=r−o−2t balls. The number of assignments is

    [n!/(z!o!t!h!)] [r!/(N! 2^t)] T(N,h),

where T counts onto assignments with all box occupancies ≥3. The generator uses T(N,h)=hT(N−1,h)+h binom(N−1,2)T(N−3,h−1). The independent verifier chooses the size of one entire heavy box and uses T(N,h)=Σ_{j≥3}binom(N,j)T(N−j,h−1). Both start at T(0,0)=1 and divide by nʳ to obtain probabilities.

To count C, let j=|S∩R|. Given s, this has mass binom(s,j)binom(n−s,t−j)/binom(n,t), and its count histogram is explicit. Each activated outward pair increases X by (1,1,1); each inward pair changes X by (0,−1,0). The generator counts choices of activated and outward pairs with binomial coefficients. The verifier instead convolves the three integer outcomes with weights 6,1,1 and divides by 8ᵍ.

For each of the three coordinates retain every level appearing in the demand X(C′) and round each supply signature downward to the largest eligible level. Thus any descending path from a coarsened supply point to a demand point certifies the exact three majorization comparisons. The vertices are the Cartesian grid of levels. Directed edges decrease one level along one axis. All probabilities are scaled to integers, and the witness is the nonnegative flow along these edges. At every vertex the divergence equals its supply minus its demand. The grid has no directed cycles, so exact flow decomposes into pairwise transports. A common signature can be split among its shapes arbitrarily, since all pairs on a valid match satisfy majorization. These two facts guarantee all target mass is accounted for without reusing any donor mass.

The 23 stored witnesses contain 71,778 positive integer edges. At n=39 the grid has shape 21×39×20 and the witness uses 7,067 edges. The compressed primal edge lists are in `grid-witnesses/n17.json.gz` through `n39.json.gz`. The receipt `finite-17-39.jsonl` gives the SHA-256 of each uncompressed witness. Run `python3 verify_grid.py` to verify every edge and all vertex balances. This verifier uses only the standard library, recomputes both distributions independently, and imports neither the flow solver nor the certificate generator. An observed successful run checked the 23 dimensions and 71,778 positive edges.

## Passage to the original polynomial

In the original product term indexed by a pure-factor subset S, the exponents are r−2s+2n on S and r−2s off S, with full and empty subsets folded. Writing aᵢ=xᵢⁿ, the only unrounded factor is ∏xᵢᵗ. The normalized t-subset average of ∏_{i∈R}xᵢⁿ dominates this balanced monomial after the cumulative substitution by integer Muirhead: the exponent vectors (n,…,n,0,…,0) with t positive entries majorize (t,…,t). Multiplication by the nonnegative monomial ∏aᵢ^q ∏_{i∈S}aᵢ² and averaging over S proves the rounding inequality. The H2 square certificate has nonnegative coefficients upon substitution because aⱼ−aᵢ for j≥i is the ordered gap xⱼ−xᵢ times the positive sum of intermediate powers. The two comparisons together prove all original coefficient inequalities in these dimensions. This is a finite mathematical and computational result, separate from any full-root Lean checker.
