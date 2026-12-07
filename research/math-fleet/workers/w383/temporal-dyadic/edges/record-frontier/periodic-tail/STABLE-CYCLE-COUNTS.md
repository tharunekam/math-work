# Stable finite cycle counts and the 2-adic fixed point set

Let Φ(x)=x XOR ((2x) OR (4x)), with x read least-significant bit first. The lag-64 graph gives

    Fix(Φ^64 on Z₂) = {0} ∪ { ±2^k/3 : k≥0 }.

The two normalized alternating tails have geometric series −1/3 and 1/3. Φ exchanges them. Multiplication of the input by 2 commutes with Φ, so removing the initial zero bits reduces any nonzero 2-adic point to the odd case. Every finite period on a finite level is a power of two by triangular lifting; thus every nonzero 2-adic periodic point of **least period less than 128** has least period two. This argument does not classify points of period 128 or higher.

Let N be the binary modulus exponent. At every N≥106, exactly 171,776 odd residues are fixed by Φ^64 modulo 2^N. Among odd residues there are exactly 2,651 cycles of least period 64. Counting all residues, the number of lag-64 fixed residues is 171776 N − 9033728, and the number of least-period-64 cycles is 2651 N − 140759.

| Lag p | Least stable exponent N | Fixed odd residues | Exact p-cycles among odd residues | Fixed residues of all valuations at N or later |
|---:|---:|---:|---:|---:|
| 2 | 3 | 4 | 2 | 4 N − 4 |
| 4 | 4 | 8 | 1 | 8 N − 16 |
| 8 | 6 | 32 | 3 | 32 N − 128 |
| 16 | 7 | 64 | 2 | 64 N − 320 |
| 32 | 17 | 2112 | 64 | 2112 N − 25152 |
| 64 | 106 | 171776 | 2651 | 171776 N − 9033728 |

## Count

Set n=N−1 for the number of free bits beyond the normalized edge. For n≥1 there are two no-defect prefixes. In each of the two phase choices, the first defect can occur at k=2,…,n; its bit is then determined. A continuation through k+m (m=n−k) survives exactly when the rooted, labeled binary tree after that defect still has a node at depth m. Let t_m be the number of these nodes and L_d the number of terminal paths whose first discrepancy occurs at k+d. Then t_0=1 and t_(m+1)=2(t_m−L_(m+1)). The odd fixed count is exactly

    O_p(N) = 2 + 2 sum_{0≤m≤N−3} t_m     (N≥2),     O_p(1)=1.

When the longest possible delay is h, every terminal path has depth at most h−1, so the displayed sum is complete for N≥h+2. The finite binary tree is full, hence its number of nodes is 2L−1, where L is the sum of the L_d. Therefore the stable odd fixed count is 4L. The six leaf totals are 1,2,8,16,528,42944. At lag 64 its precise cutoff h=104 cannot be reduced: some terminal prefixes have depth 103. Taking successive differences of the fixed counts and dividing by p gives the least-period cycle counts. No odd residue is fixed at lag one modulo 2^N when N≥2.

The identity Φ(2x)=2Φ(x) gives one zero residue plus sum_{j=1}^{N} O_p(j) for the total fixed count. This yields the affine expressions displayed above. At lag one the total is exactly two for N≥1, since the only fixed residues are zero and 2^(N−1). All formulas for finite cardinalities through N=17 were further checked by enumerating every residue directly, independently of the temporal graph. The infinite statements follow from the specific four viable ordered column pairs, not from interchanging finite-level cardinalities with an inverse limit.
