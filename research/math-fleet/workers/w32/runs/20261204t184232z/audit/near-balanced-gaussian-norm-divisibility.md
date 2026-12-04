# An explicit near-balanced construction by forcing Gaussian norm divisibility

Worker w32 / Erdos661.erdos_661. Ordinary mathematical proof; not Lean-checked, not an equal-cardinality Erdos661 solution, and no novelty claim. This construction allows the larger color to have vanishing density in its ambient disk. The independent companion construction based on a prime-count threshold keeps that color at density tending to one; the two results have different constraints.

## 1. Quantitative result with prescribed color sizes

Write K for the Landau–Ramanujan constant. For integers 1≤m≤n let h=n/m. Whenever h→∞, there are disjoint Gaussian-integer point sets A,B of exactly n,m elements with
    |Δ(A,B)| ≪ [n/√log n] exp(−(log 2+o(1)) log h/log log h).          (1)
The o(1) is as h→∞; finite initial ranges have no bearing on the assertion. In particular an arbitrarily slowly diverging imbalance suffices to obtain little-o of the larger grid benchmark, for all sufficiently large n, not just a subsequence. This does not beat the threshold expressed in terms of the *smaller* color or the geometric mean in the nearly balanced regime, and does not show the equal-size result by interpolation.

There is an actual asymptotic, with uniform geometric realization and a fixed arithmetic function rather than a conjectural ray-class count: for any integer M>1 with only split prime factors (p≡1 mod 4) put
    U(M)=∏_{p^e∥M} [1+e(1−1/p)],    F(M)=M U(M),    H(M)=F(M)−1.
If n/H(M)→∞ and m→∞, our construction has
    |Δ(A,B)| ∼ K X / √log X,
    X=(M/π)(√(n/H(M))+√m)².                                          (2)
Allowed sequences include moduli M growing simultaneously with the geometry. This proof of (2) uses no progression or prime-angle asymptotic uniform in M. It reduces the actual count to the single fixed function counting ordinary sums of two squares near argument X. For equal limiting radii, equivalently m∼n/H, one gets X∼(4/π)nM/H. The construction therefore has a completely specified tradeoff between imbalance and gained palette values.

## 2. Masks, counts and disjointness

Put O=Z[i], Q(z)=z z̄. A consists of points a inside a disk centered at 0 satisfying M|Q(a), except points in MO. B consists of points b∈MO in a (possibly different) concentric disk. All endpoints are distinct across colors. Every norm of a cross difference is divisible by M:
    Q(a−b)≡Q(a)≡0 mod M.
Thus every nonzero squared cross distance equals M t with t itself representable as two integer squares. Indeed, by the Gaussian norm criterion an integer is representable iff its valuations at rational primes 3 mod 4 are even, and multiplying/dividing by the split-only integer M does not affect that criterion.

We compute the number F(M) of pairs modulo M with Q=0. At an odd split prime p^e choose i²=−1 in Z/p^e; its existence follows by lifting the two simple square roots from F_p. The invertible map (x,y)↦(x+i y,x−i y) converts Q into coordinate product. For first coordinate valuation j<e there are (p−1)p^(e−j−1) choices and p^j second coordinates giving product 0. For the first coordinate 0 there are p^e choices of second coordinate. Hence
    F(p^e)=p^e+e(p−1)p^(e−1).
CRT gives the product F(M)=M U(M). Removing the single origin residue leaves H(M) disjoint allowed Gaussian residue classes for A. B has one residue class. Their untrimmed densities in the plane are H/M² and 1/M².

## 3. All-n trimming and the matching lower realization

For a square lattice coset of MO, a nearest-point cell has radius at most cM, say c=1. The number of its points in an open disk of radius R is between π(R−cM)_+²/M² and π(R+cM)²/M² (boundary choices do not affect these covering bounds, increasing c slightly if necessary). These inequalities are uniform in the coset. Sum them over the H selected A residues and use them separately for B. With
    R_A=M√(n/(πH)),     R_B=M√(m/π),
one can keep every allowed A point up to radius R_A−2M and fill arbitrarily from the annulus out to R_A+2M to get exactly n. Likewise keep B points up to R_B−2M and fill to exactly m from radius R_B+2M. Empty inner disks are understood as empty. These statements use the explicit cell bounds, not an uncontrolled point-counting error when M varies.

Conversely, let s>0 be representable and divisible by M. There is v∈O with Q(v)=s which is not divisible in O by any rational prime p|M: for each such split p=π_p π̄_p put the entire p-exponent of s onto π_p in v, and none onto π̄_p. Such allocations are independent by Gaussian unique factorization, with the inert valuations even and all other factors chosen in any legal way. Therefore v mod M is one of the H allowed nonzero A residues. For any b∈MO also v+b is an allowed A residue.

If R_A,R_B≫M (in the limit R_A/M,R_B/M→∞), take inner radii r_A=R_A−4M and r_B=R_B−4M, positive eventually. Whenever |v|≤r_A+r_B choose b∈MO within distance M of −(r_B/(r_A+r_B))v. Then
    |b|≤r_B+M<R_B−2M,   |v+b|≤r_A+M<R_A−2M.
Thus b and a=v+b lie in the mandatory retained inner portions of B and A. This realizes the squared distance s by actual endpoints. Upper inclusion follows from |a−b|≤R_A+R_B+4M. Consequently the palette size lies between S((R_A+R_B−8M)²/M) and S((R_A+R_B+4M)²/M), where S(Y)=#{1≤t≤Y:t is a sum of two squares}. Each distinct t gives exactly one candidate squared distance Mt; there is no representation-multiplicity weighting. This sandwich plus S(Y)∼K Y/√log Y gives (2). Although the input masks depend on M, the only large argument of the analytic theorem is Y itself.

## 4. Selecting M from the required imbalance

Let p_1=5<p_2<⋯ be the rational primes 1 mod4 and M_r=∏_{j≤r}p_j. For squarefree M_r,
    F_r=∏_{j≤r}(2p_j−1),    U(M_r)=2^r∏_{j≤r}(1−1/(2p_j)).
Take the largest r with F_r−1≤h; it tends to infinity as h→∞. By the prime number theorem in the fixed progression 1 mod4, p_j∼2j log j, so log F_r∼r log r. The logarithmic gap to F_(r+1) is only O(log(r+1)). Thus
    r=(1+o(1))log h/log log h,
    log U(M_r)=(log 2+o(1))log h/log log h.
The latter follows already from Σ_{j≤r}1/p_j=o(r). The sharper correction ∏(1−1/(2p_j))≍(log p_r)^(−1/4) follows by fixed-modulus Mertens but is not needed. Since H=F−1 and F→∞, H/M∼U(M).

For (1) we only need the upper sandwich and it remains uniform even at m=1. Since H≤n/m≤n, R_A≥M/√π and R_B≤R_A. The outer radii are therefore O(R_A) with absolute constants. There are at most
    S(C M n/H) ≪ (n M/H)/√log(nM/H)
different values. Here M≤h+1≤n+1 and U(M)=n^o(1) on the chosen primorials, so log(nM/H)∼log n. This proves (1). If m→∞, then n/H≥m→∞ too, so (2) gives the actual leading value for this same choice of M and the trimmed concentric disks. No assumption that h itself is monotone is needed.

When m tends to infinity very slowly relative to n, r may still be chosen by the same rule. In the regime log h=o(log log n) one has |Δ|=o(m) as well, but |Δ| / (m/√log n) diverges along this construction as h→∞. For m asymptotic to n/H, the latter ratio is asymptotic to (4K/π) M. More generally (2) gives the exact comparison for other radius ratios. The failure to balance is therefore quantitative, not a missing trimming instruction.

## 5. The divisor-rate gain cannot be improved by alternative split exponents in this cost range

For any split-only M with H(M)≤h, M≤h+1 and U(M)≤τ(M)=∏(e+1). The elementary maximal-order upper bound gives
    log τ(M)≤(log 2+o(1))log M/log log M.
For a self-contained upper estimate write X=log M and split primes at Y=X/(log X)^3. There are at most Y primes below Y and each log(e+1)=O(log X), for total o(X/log X). At primes >Y, log(e+1)≤e log2 and Σe≤X/log Y=(1+o(1))X/log X. This proves the displayed upper estimate. The increasing function x/log x for large x permits replacement by log h/log log h for M≤h+1. Squarefree split primorials reach this logarithmic scale. This is an optimality statement for the gain U(M) in THIS all-divisibility construction subject to H(M)≤h, not an extremal theorem about all point sets or even all choices of periodic masks. For h bounded this construction cannot produce an indefinitely growing gain.

## Arithmetic inputs and checks

Only Gaussian factorization, fixed-modulus prime number theory at 4, standard lattice covering, and Landau's 1908 sum-of-two-squares asymptotic enter the construction. The explicit Landau constant and representation test are recorded in O. Gorodetsky, *Sums of two squares are strongly biased towards quadratic residues*, §1A, https://arxiv.org/pdf/2111.12662v4 . The smaller-order conditional bias theorem there is not used. For the prime-in-progression statement one may use fixed-modulus Siegel–Walfisz, as in W. Kai, §1.1, https://arxiv.org/pdf/2209.11816v3 . This standalone proof does not invoke the earlier Gaussian periodic orientation theorem or its nonuniform onset.
