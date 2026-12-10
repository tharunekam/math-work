# Triangular prime-power peeling with unbounded exponent allowance

Generation 41, W39. Written deduction from the preceding separated-period and coupled-star packets, not an independently analytically reviewed or Lean-checked theorem. This is fixed-progression admissibility, not pointwise positivity.

## Main estimate

Let D=2d with d positive odd, and let l>=7 be prime, l not dividing D. Fix a unit u0 modulo D, choose m=6 or 2 according to the target parity as in the generation-40 proof, and consider a set of nonzero-residue coordinates p whose exact Fibonacci matrix periods divide D*l^E and contain l. Assign each p to its exact l-exponent j. Put q=l^j, v=q-q/l, and h_j equal to the number of coordinates at level j.

All these periods are even with 2-adic valuation one, so p is split, p!=5, p=1 mod 2q, and p=1 or 4 mod 5. The preceding even-index one-hit lemma gives at most one hit for each coordinate among the v conditional unit choices modulo q, even after fixing u0; m is prime to l. Reduction of units from l^E to q is uniform. Thus the expected hits in the whole group, conditional on any fixed u0, are at most T=sum_j h_j/v. A strict bound T<1 yields zero hits; T<2 yields at most one.

By the gcd identity of generation 39 and exact-period exclusion, the product of the distinct primes at level j divides Q=L_(d*q)/L_(d*q/l). The quotient is integral by divisibility of the matrix gcds. The odd-index Binet formula gives Q<2*phi^(d*v). Since phi<1619/1000 and (1619/1000)^10<2^7, Q<2^(1+7*d*v/10). The increasing eligible primes p_i=2q*k_i+1 have k_1>=1 and k_i>=2i for i>=2 (the two allowed residue classes for k modulo 5 consist of zero and one other class). Hence their product exceeds (4q)^h*h!/2 > (4q*h/3)^h/2 for h>=1, using log(h!)>=integral_1^h log x dx and e<3.

Define k=floor(log_2 l) and C=max(2,ceil((14d+20)/35)). If k>=16 and h=h_j>=C*v/(j*k), then v>=q/2 gives

    4q*h/3 >= (2C/3)*q^2/(j*k) >= q^2/(j*k)
             >= 2^(7*j*k/4).

For the last inequality, q>=2^(jk) and 2^(t/4)>=t for integer t>=16. The latter follows from equality at 16 and (17/16)^4<2, since (t+1)/t<=17/16. It follows that the product exceeds 2^(7*C*v/4-1). By 35C>=14d+20 and v>=2, this is at least 2^(1+7*d*v/10), contradicting the upper bound on Q. Therefore

    h_j/v < C/(j*k).

In particular, if k>=max(16,C) and E<=2^(floor(k/C)-1), then T<(C/k)*H_E<=1. Indeed H_(2^a)<=1+a by grouping the terms in successive dyadic intervals, and C*floor(k/C)<=k. This zero-charge rule is uniform in the fixed earlier residues and does not bound the total number of groups. For fixed D the allowable exponent tends to infinity with l. For D=30, C=7. This is not an unrestricted-exponent theorem for a fixed l.

## Sharper square rule for a small core

If D divides 30, v2(D)=1, and l>=271, level j=1 has h_j/v<33/50, level j=2 has h_j/v<17/50. To verify, set L=271, q0=L^j, v0=q0-q0/L, A=a/b equal to the proposed bound, and B=4*q0*floor(A*v0/3). If h>=A*v, the lower product bound is >B^(A*v)/2. The exact integer inequality

    B^a * 1000^(15b) * v0^(2b) > 1619^(15b) * (v0+1)^(2b)

implies B^(A*v)> (1619/1000)^(15*v)*(1+1/v0)^(2*v) >= 4*(1619/1000)^(15*v) by the binomial theorem and v>=v0. This contradicts Q<2*(1619/1000)^(d*v) with d<=15. Both inequalities hold, with B=63956 and 2435891088 respectively. Thus square groups in this range are zero-charge.

For l=7,11,13 and D dividing 30, the exact first-level factor counts 6,7,10 from generation40-coupled-star remain upper bounds. The level-two quotients for D=30 have increasing candidate product bounds h_2<=37,80,107 respectively (allowing composite candidate integers). The same bounds hold for D dividing 30 because the coordinates form a subset of the D=30 level. Exact expected-hit bounds are 79/42,157/110,79/52, all <2. These groups can each be charged at most one. Earlier generation-40 first-power bounds apply unchanged.

## Triangular admissibility proposition

Take an even positive modulus M and residue R. Suppose the nonzero-residue odd prime coordinates of M can be partitioned into a core with periods dividing 30 and finitely many ordered groups indexed by distinct primes l_i>=7. For each group choose E_i>=1 and an even D_i dividing B_(i-1), where B_0=30 and B_i=B_(i-1)*l_i^E_i. Every period in group i divides D_i*l_i^E_i and contains l_i. Require each group to meet at least one of the following:

* The general zero-charge rule above, with d=D_i/2.
* D_i|30, E_i=1, using the prior generation-40 coupled-star estimates (only l_i=7 possibly charged).
* D_i|30, E_i<=2, l_i>=271 (zero charge).
* D_i|30, E_i<=2, l_i in {7,11,13} (at most one charge).

Select rules so that at most two groups are charged. Then infinitely many positive integers in R mod M have a Hou–Zeng representation.

Proof: select the core unit modulo 30 with no hits as in generation40-coupled-star (at most two core coordinates and four choices modulo 5). Inductively hold the unit modulo B_(i-1) fixed and choose a lift modulo the new prime power minimizing that group's hits. The estimates apply to the fixed reduction modulo D_i; CRT preserves all earlier assignments. Since all earlier periods divide B_(i-1), no later choice changes their hits. At the end at most two nonzero-residue coordinates are hit. Extend the unit to the full period lcm including zero-residue coordinates; as before, their Fibonacci ranks cannot divide m*u because F_m is a power of two. Choose positive index of the parity opposite R. The existing two-coordinate Catalan support theorem supplies an even Catalan nonzero exactly at the hit coordinates among the odd primes of M. Apply Dirichlet to the resulting reduced residue class, as in generation 40. This establishes the stated progression result.

For example, square groups at l=7 and l=11 may coexist, all other groups with D_i|30 may use the earlier first-power rule (including l=13), all l>=271 can instead use squares, and sufficiently large fresh variables can use the general rule even with D_i containing previous prime powers. The new theorem has no uniform fixed exponent ceiling across all l, and can handle genuinely coupled triangular chains, but not arbitrary cycles, arbitrary periods, unbounded exponent at a fixed l, or a guarantee at every integer.

## Reproduction and limitations

Run python verify.py and python cross.py; both passed on exact integer or rational arithmetic, using separate Lucas recurrence versus fast doubling for the three small-square comparisons. The first-level counts are inherited from the exact factorization receipts at 7d20eab2. The unbounded general estimate is a symbolic deduction; the finite regressions are not its proof. An exploratory scan of candidate capacity bounds was too expensive when using thousands of high-denominator power comparisons, and was stopped; no claim based on that scan is used. The estimate uses deliberately conservative bounds, not optimal thresholds. No Lean proof or independent analytical review of this new packet has occurred; no claim of external novelty or resolution of the original universal conjecture. Earlier authorship and references are preserved in generation39-separated-periods and generation40-coupled-star/high-prime-powers.
