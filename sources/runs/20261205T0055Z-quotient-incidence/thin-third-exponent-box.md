# Thin third-exponent boxes: quotient-order incidence saving at defect one

## Claim and scope

Fix distinct odd primes ℓ,r. For actual solutions 4φ(m)=3m+1=N=2^T ℓ^b r^c, with J≤max(T,b)<2J and 1≤c≤C, the number is

    O_{ℓ,r}(J^(5/3) C^(4/3) (log(2J))²)                 (1)

uniformly for 1≤C≤J^(2/5). In particular the genuine weight 1/log²(2N) is summable on the sector 1≤c≤max(T,b)^(1/4−ε), for any fixed 0<ε<1/4. The earlier small-prefix estimate cost C^(5/3) and covered only exponents below 1/5. This is an improvement on that restricted sector, not unrestricted three-coordinate convergence or the derivative problem. The proof is paper work, self-reviewed; independent review is still needed.

## Prefix mass and packing

As in small-prefix-order-incidence.md, m is squarefree and each p|m satisfies p−1|φ(m), p|N−1. For Y=o(J) with Y/log(2J)→∞ the product D of its factors with log p≤Y has log D≥Y−O(log J): 4φ(D)−3D≥1 and 1/(4D)≤1/(4m)+(log m/log 2)e^(−Y). Here log m≍_{ℓ,r}J uniformly for C≤J. Deleting the fixed bases costs O_{ℓ,r}(1), so total eligible prefix mass is ≥Y/3 for large J. All p|m exceed 3.

For dyadic K≤log p<2K, remove the fixed primes 2,ℓ,r. Each p−1 is of the form 2^a ℓ^e r^f with f≤C, so the total log p of candidate primes is O(K⁴) when K≤C and O(C K³) when K>C. These are upper bounds by counting exponent vectors; no prime distribution assumption.

In (F_p)^× let H2=|<2,ℓ>| and H=|<2,ℓ,r>|, and t=H/H2. The element r modulo <2,ℓ> generates the quotient of <2,ℓ,r> by <2,ℓ>, and has order t. An eligible triple satisfies r^c in <2,ℓ>, hence t|c. There are at most floor(C/t) possible positive c. For each such c, the possible (T,b) lie in a coset of the kernel of the two-base map of Z², of index H2. The two-dimensional incidence bound from the previous paper is O(J²/H2+J/K), including collinear intersections. Thus the total incidence count per p is at most

    O(CJ²/H + CJ/(tK)) ≤ O(CJ²/H+CJ/K).               (2)

Independently, for any two distinct triples satisfying the same congruence, their difference cannot have infinity norm below K/(2(log 2+log ℓ+log r)): clearing negative exponents would give equal positive integers <p, contradicting unique factorization. Covering the rectangular box of lengths O(J),O(J),C with small cubes yields

    O((J/K)² (1+C/K)),                                (3)

for 1≤K≤Y≤J. Unlike summing the two-dimensional packing estimate over c, this does not cost C when K>C.

## Order split

All possible H are {2,ℓ,r}-smooth since H|p−1. Primes of any fixed H divide 2^H−1, so total log p for H≤H0 is O_{ℓ,r}(H0(log(2H0))²). This is the smooth geometric sum established in the prior note; no lower order estimates.

For K≤C use H0=K^(7/2). Small-order weighted incidences are bounded by (3) times the total log p, hence O(C J² K^(1/2)(log(2J))²). For H>H0 use (2) times O(K⁴) total candidate log p, yielding O(C J² K^(1/2)+C J K³).

For K>C use H0=C K^(5/2). The thin-box packing bound (3) is O(J²/K²). Small-order weighted incidences are O(C J² K^(1/2)(log(2J))²). For H>H0 use (2) times O(C K³), obtaining O(C J² K^(1/2)+C² J K²).

Take Y=(J/C)^(2/3), so C≤Y≤J^(2/3) and Y≥J^(2/5) for C≤J^(2/5). Sum over dyadic shells K≤Y. The low-K error term totals O(C J C³)≤O(C² J Y²); other errors sum geometrically. The total weighted incidences are

    O(C J² Y^(1/2)(log(2J))² + C² J Y²).

Every true solution contributes ≥Y/3, so division gives O(C J²/Y^(1/2) (log(2J))²+C² JY). Substitution gives (1). Bounds hold for all large J, uniformly in C, and bounded initial blocks may be absorbed. For c≤max(T,b)^(1/4−ε) use C=(2J)^(1/4−ε), rounding down. The block weighted mass is O(J^(−4ε/3)(log(2J))²), summable at J=2^j. The case C=1 is consistent with the previous fixed-third-coordinate result.

## Attempts to refute / limitations

* The quotient restriction counts c divisible by t, not arbitrary residues. It depends on the right side of the congruence being 1, i.e. defect one. It is not asserted for general signed defects. The case t=1 is allowed (no quotient saving); e.g. p=17, ℓ=5, r=7. Conversely p=71, ℓ=5, r=7 gives H2=35, H=70, t=2, and the necessary even-c condition really occurs for a smooth predecessor 70. Do not assume that H2=H or that t is large.
* Packing in the whole thin box is three-dimensional and uses full multiplicative independence of the three fixed prime bases. The two-dimensional lattice count is separately applied at a fixed c; no full-rank assumption is made for a fibre. Distinct tuples may correspond to the same prime but not to the same m. All counted congruences include extraneous tuples, so they are upper bounds, not a solution enumeration.
* On K≤C the extra C/K in the packing bound is essential. The proof retains it and the K³ error. The choice Y≥C is verified only for C≤J^(2/5). At C of order J the estimate is not applicable; even extrapolating (1) would not be summable.
* Exhaustive modular spot-check: for primes 7≤p<400, six pairs of odd bases (5,7),(5,11),(7,11),(11,13),(17,19),(13,31), excluding p equal to a base, and c=1,…,40, all 17,600 checks agreed exactly with the quotient-order criterion. There were 16,027 admissible c and 2,800 tests with t>1. An exhaustive totient sieve through m=2,000,000 found only m=1,5,85,21845, all pure powers of two for N. This is a small sanity check, not evidence of completeness at arbitrary height. No numerical check proves the analytic incidence estimate.
* The full unrestricted three-variable count, varying prime supports, other defects, primitive-ancestor convergence beyond proved sectors, and the all-real derivative remain open.

The separate Lean candidate formalizes the quotient divisibility and cardinality bound only. It must not be credited until the independently stated guard and real hosted verifier pass.
