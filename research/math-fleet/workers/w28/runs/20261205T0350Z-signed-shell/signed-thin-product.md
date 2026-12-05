# Shell-sensitive affine incidence for signed defects

Paper theorem, generation 5. Fix positive integers a,b and nonnegative real κ,γ. Fix a finite set S of d≥2 distinct prime bases. Write N=bφ(m)=am+k=∏q∈S q^{n_q}, all exponents positive, nonzero integer k, M=max n_q. Choose two wide coordinates; B* is the product of all other exponents (empty product 1). For positive k, or either sign when the reduced denominator of a/b is not squarefree, the actual raw weight ∑1/(|k| log²(2N/|k|)) converges on B*≤M^γ and 1≤|k|≤exp(M^κ) whenever κ+11γ/9<1/3. Omit any finite zero-log denominator in the general signed formulation. At 3/4 there is no pole. For polynomial defects every γ<3/11 suffices, improving the preceding 3/14 cutoff; this includes negative defects. No homogeneous quotient divisibility or squarefree m assumption is needed. For rank three and one thin coordinate this attains the previous homogeneous defect-one exponent for arbitrary fixed signed k at 3/4.

## Signed prefix
For the squarefree product D0 of primes dividing m with log p≤Y, the absolute ratio gap satisfies
    |φ(D0)/D0−a/b| ≤ |k|/(bm)+(log m/log 2)e^(−Y).
For positive k the prefix ratio exceeds a/b. For negative k, if the reduced denominator of a/b is nonsquarefree, equality is impossible because the reduced denominator of φ(D0)/D0 divides squarefree D0. Thus the left side is ≥1/(bD0). In particular 4φ(D0)=3D0 implies 4|D0, impossible. The possible negative pole at 3/4 would give 2N=|k|=3m−N, hence N=m and φ(m)/m=1/4, also impossible. For other signed centres with squarefree denominator, exact-ratio prefixes are a genuine uncovered exception.

In J≤M<2J, log N≍_S J and m=(N−k)/a≍_a N uniformly for |k|≤exp((2J)^κ), κ<1/3. For a thin box with upper endpoints C_i≥1 and product B≪J^γ, γ<3/11, take Y=J^(2/3)B^(−4/9). Then κ<1/3<2/3−4γ/9 and Y=o(J). The gap bound gives log D0≥Y−O(log J). Deleting p∈S and p|k costs ≤O_S(1)+log|k|=o(Y), leaving ≥Y/3 eligible mass. Every retained p has p−1|φ(m) and N≡k mod p a unit.

## Whole-box packing cancels the shell dependence
Fix signed k and thin box 1≤n_i≤C_i. For dyadic K≥1 put Q(K)=∏_thin min(C_i,K). The candidate prime logarithmic mass in K≤log p<2K is W(K)≪_S K³Q(K): each wide valuation of p−1 has O_S(K) choices, thin valuations O_S(min(C_i,K)) choices including zero, and each log p=O(K). Finitely many primes below e can be included in first shell.

Any two distinct exponent tuples with N≡k modulo p have sup distance ≥c_S K, since otherwise clearing negative exponents yields distinct positive integers less than p with difference divisible by p. So the entire d-dimensional coset has packing count
    O_S((J/K)² ∏_thin(1+C_i/K)) = O_S(J²B/(K²Q(K))).
This is the key improvement: apply packing simultaneously to all thin coordinates in the small-order step, even for affine k.

Let H2 be the subgroup order of the two wide bases mod p, λ_p the shortest nonzero relation in sup norm. Each fixed thin tuple gives a coset of index-H2 lattice in the wide square: full affine dimension gives O(J²/H2) by triangulation with area≥H2/2, while collinear and singleton cases give O(1+J/λ_p). Thus total incidence per prime is O(BJ²/H2+B+BJ/λ_p). The earlier cleared-relation product bound gives ∑log p/λ_p≪_S W^(2/3) for any finite candidate set of log mass W, via log mass O_S(L³) of primes with λ_p<2L and dyadic summation. This does not require independence of shortest vectors and subgroup orders.

H2 is S-smooth; primes of order H2=h divide A1^h−1 for the first wide base A1. Summing one geometric progression after fixing other base powers gives small-order log mass O_S(H0 log^(d−1)(2H0)). Choose H0=Q(K)K^(5/2). The small-H2 mass times whole-box packing is O_S(J²BK^(1/2)log^(d−1)(2J)); large-H2 volume contributes O(BJ²W/H0)=O_S(J²BK^(1/2)). The other large-order terms are O_S(BW+BJW^(2/3))≤O_S(B²K³+B^(5/3)JK²).

Summing dyadic shells K≤Y and dividing by ≥Y/3 eligible prefix mass per true solution gives
    # ≪ J² B Y^(−1/2) log^(d−1)(2J)+B^(5/3) JY+B²Y².
With Y=J^(2/3)B^(−4/9), first and second terms balance at J^(5/3)B^(11/9); the singleton term is absorbed since B^(1/3)Y/J=J^(−1/3)B^(−1/9)≤1. The resulting per-defect count is O(J^(5/3)B^(11/9)log^(d−1)(2J)), uniform in k and box.

Dyadic grouping of each thin exponent costs O(log^(d−2)(2J)) groups, each B≪J^γ. Each tuple and k determines at most one m; denominator log(2N/|k|)≍J for large blocks. Summing over signed k costs a harmonic factor O(J^κ), or O(log J) for polynomial k. The dyadic block weight is O(J^(−1/3+11γ/9+κ)log^(2d−3)(2J)), summable under the strict inequality. Initial blocks finite, excluding any zero logarithm.

## Refutation and limitations
The prefix is squarefree, not necessarily m. Thin valuations in p−1 may be zero, absorbed by constants since C_i,K≥1. The packing step must fix k and delete primes dividing k. Singleton fibres are retained even for λ_p>J. No homogeneous quotient condition is used. Exact finite checks: 2,046 cases with rank 2–6, C_i∈{1,2,4,8}, K∈{1,2,4,8,16,32} verified Q∏max(1,C_i/K)=B and Q∏(1+C_i/K)≤2^(d−2)B. Totient sieve to 500,000 found +1 solutions 1,5,85,21845, −1 solution 3, no zero defect or negative logarithm pole. Neither finite test proves the asymptotic estimate. The independent review of the original draft is in independent-review-signed-shell.md. This revision states the nonnegative parameter domain explicitly. For κ<0 the sufficient condition is max(κ,0)+11γ/9<1/3. A separate Lean request checks only 4∤D nonresonance and finite packing product inequality. Balanced three-large-coordinate and unrestricted growing-support sectors and the full derivative remain open.
