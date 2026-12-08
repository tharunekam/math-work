# A common Euler budget for primitive sectors with a five in either position

On the repeated-41 branch of Erdős 1052, the primitive-sector forest identities and counts imply the following conditional lower bounds. Here a = 2u and D is the total 41-adic valuation of the binary forest.

| Factorization of u | Minimum unanchored sectors | Minimum without a denominator five | Lower bound on D | Lower bound on a |
|---|---:|---:|---:|---:|
| p²q for distinct primes | 3 | 2 | 2,304,900 | 12,348,626 |
| pqr for three distinct primes | 7 | 4 | 5,238,242 | 28,064,158 |

Both results hold for every allowed choice of prime residue classes. They exploit the once-only ordinary Euler budget across all primitive indices. In the squarefree three-prime case the earlier joint argument using prime indices alone yielded D ≥ 2,063,620.

## The signed exponent and its rounding error

For a selected unanchored sector let P,I ∈ {0,1} indicate a numerator or denominator five, with P+I ≤ 1. Its normalized ratio is

$$
 R=5^{P-I}2^{B-r}41^v=C E_F, \qquad E_F=\prod_{p\in F}(p+1)/p.
$$

A strong unshifted row has P=I=0 and v>0. Both shifted classes allow v=0 as input to the theorem. Write Q = 2^755. The primitive correction bounds give 1−1/Q < R and R ≤ (1+1/Q) E_F. The selected ordinary forests are disjoint from each other and from the known set K of ten primes. The ambient Euler product therefore gives E(K) ∏ E_F ≤ 2. Exact integer comparison gives 2/E(K) < 18129/18128.

Take S = 10^30, L = 357552004618083693165971307522, H = 321928094887362347870319429489, and W = 79581600311927913573401911. These are the lower endpoints at scale S for the binary logarithms of 41/32, 5/4, and 18129/18128 respectively. Put

$$
 x=5v+2(P-I)+B-r,\qquad t=Sx+Lv+H(P-I).
$$

The error satisfies **−I ≤ S log₂ R − t ≤ v+P**. Indeed it equals v times the fractional cell error for 41/32 plus (P−I) times that for 5/4; both individual errors lie in [0,1]. At the lower physical endpoint, (1−1/Q)^(−S)<2 gives t > −1−v−P. At the joint upper endpoint, the extra inverse-five unit goes in the opposite direction. Applying (1+1/Q)^S < 2 to each sector and charging the ordinary product only once gives

$$
 \sum t \le W+1+N+N_-,
$$

where N is the number of selected sectors and N₋ the number with I=1. The upper correction follows from 1+1/Q < Q/(Q−1) and the existing kernel-checked reciprocal cell at 755 bits. The Lean proof uses the corresponding non-strict bound. It multiplies cross-products of nonnegative integers and cancels the positive total Euler denominator.

## Lattice charges for the three classes

The integer constants are Δ = 1186S−3317L = 681816389768473172949526 and E = 3317H−1067S = 835490741380907885849547615013. Use

$$
 z=1186v+3317x+1067P-1068I.
$$

For I=1 the coefficient −1068 is the floor of −3317H/S. Its nonnegative remainder is S−E. Thus

$$
 Sz=3317t+\Delta v-EP-(S-E)I.
$$

For a strong unshifted sector, t > −1−v and v≥1 imply Sz>0, so z≥1. For P=1 the same lower bound with one further error unit gives Sz > (Δ−3317)v−6634−E > −S. For I=1 the lower bound gives Sz > (Δ−3317)v−3317−(S−E) > −S. In both shifted cases z≥0. Summing these integer inequalities and inserting the joint upper bound gives

$$
 \Delta D+3317(W+1)\ \ge\ (S-3317)N_0+(E-3317)N_+ +(S-E-6634)N_-.
$$

Here N₀, N₊, N₋ are the numbers of strong unshifted, numerator-five and denominator-five rows respectively. Each inverse row pays for both its physical correction and its denominator rounding error. All three coefficients are positive.

## Inserting the forest counts

Suppose the three guaranteed counts are T ≤ N₀+N₊+N₋, U ≤ N₀+N₊, and J ≤ N₀. The previous inequality gives

$$
 \Delta D+3317(W+1)\ge
 (S-E-6634)T+(2E-S+3317)U+(S-E)J.
$$

For a primitive inventory of h strong unshifted, m numerator-five and l denominator-five groups before deletion of at most four anchored groups, one may use T = (h+m+l−4)₊, U = (h+m−4)₊, J = (h−4)₊. The positive part means max(0,x).

* If u=p²q, the primitive-divisor count gives h≥4, m=2, l=1. Thus (T,U,J)=(3,2,0) are guaranteed. Integer ceiling in the inequality gives D≥2,304,900.
* If u=pqr, the count gives h≥4, m=4, l=3 for all residue configurations. Thus (T,U,J)=(7,4,0) are guaranteed, giving D≥5,238,242. Additional favorable unshifted groups increase these lower bounds through the same formula.

In each case, the forest gives 41^D<2^b, b+2≤a, and a≡2 modulo 4. The lower 41 cell implies (5S+L)D<bS, giving b≥12,348,622 and b≥28,064,154 in the two cases. Rounding b+2 upward to the branch residue gives the a bounds in the table. Each of the two factorizations also implies a ≥ 2 · 1523³ = 7,065,285,334 from the inherited prime-divisor floor alone. The substantive gains for these cases concern D.

The Lean module proves the signed lattice charges, joint physical estimate, general count inequality, and both numerical consequences from the stated natural-number hypotheses. The primitive divisor inventory, construction of pairwise disjoint forests, and transfer from the registered hypotheses supply those inputs as in the primitive-sector manuscript. The registered uniform upper bound on a remains open.
