# Product degree capacity for factorized directions (2026-12-09)

This is an elementary expansion bound for a restricted family of independently placed progressions, including large balanced semiprimes. It is a written proof, not a Lean or stock verdict.

## Finite theorem

Let A be the union of m progressions of k distinct integer sites each, one per distinct positive direction d<=X. For i=1,...,r fix a finite prime set P_i, with a set of allowed residues C_{i,p} modulo each p in P_i. Every row has a designated ordered tuple (p_1,...,p_r), where p_i divides d and the start of the row belongs to C_{i,p_i}. Repetition of primes in the tuple is allowed. Suppose at most C distinct rows are designated any one tuple. For each i let J_i be an upper bound on the number of primes of P_i dividing any row direction. Define

B_i = J_i + sum_{p in P_i} |C_{i,p}|/p,
T_i = sum_{p in P_i} |C_{i,p}|.

For m>0 and s=|A|, one has

m/s <= 4 C (4r)^r / k * product_i (B_i + T_i/k).                 (1)

A sharper finite replacement for B_i+T_i/k is J_i + (1/k) sum_p |C_{i,p}| ceil(k/p).

Proof. At a site x set omega_i(x) equal to the number of p in P_i for which x mod p belongs to C_{i,p}. Each row containing x has a designated tuple chosen from these omega_i(x) options in each position. The degree of x is therefore <= C product_i omega_i(x), irrespective of correlations or repeated primes.

Choose a uniform incidence (row, site); this is uniform on the mk incidences, not on A. On any one row, p dividing d contributes at most k to the sum of omega_i, while p not dividing d contributes at most |C_{i,p}| ceil(k/p), since the row's index is invertible modulo p. Thus the incidence expectation of omega_i is at most E_i=B_i+T_i/k (or the sharper finite replacement). By Markov the event omega_i>4r E_i has probability <=1/(4r). A site of degree <mk/(4s) accounts in total for at most mk/4 incidences over all such sites. Consequently there exists an incidence at a site of degree >=mk/(4s) for which every omega_i<=4r E_i. Combining with the pointwise degree bound proves (1). This applies separately to every nonempty subfamily, with the same C,J_i,B_i,T_i. No assumptions on spatial localization or start size are used.

If the right side of (1) is <=1, Hall gives distinct representatives. Equivalently sufficient k satisfies

k^(r+1) >= 4 C (4r)^r product_i (B_i k + T_i).

This is a useful finite inequality even for unequal factor scales. If k>=K and the right side of (1) at K is <=1, it is <=K/k, by monotonicity of the factors. Hence different dyadic bands can be combined: choose K_X per band, and take k>=sum_X K_X. Every subfamily in band X has at most (K_X/k)|A| rows, and summation proves Hall. No separate spatial allocation is required.

## Balanced products

Fix r>=2 and constants 0<a<b. Consider all directions in (X/2,X] of the form d=p_1...p_r, with each prime in [a X^(1/r),b X^(1/r)], counted with multiplicity. Designate the sorted prime tuple, giving C=1. Use the same prime set in all r positions and suppose each prime has O(1) allowed phases, uniformly. Genuine multiples give one phase (zero). The direction has at most r distinct primes in the set, so J_i=r. The prime number theorem (or the classical elementary upper bound for the number of primes) gives T_i=O_r(X^(1/r)/log(2X)), while sum |C|/p=O_r(1/log(2X)). Thus B_i=O_r(1).

Take k=ceil(D (X^(1/r)/log(2X))^(r/(r+1))) for a sufficiently large constant D depending on r,a,b and the phase bound, with bounded X absorbed in the constant. Then k/T tends to zero at large X, and the bound in (1) is O_r(T^r/k^(r+1)) <=1. The monotone dyadic-band summation gives global sufficient length

O_r(n^(1/(r+1))/(log(2n))^(r/(r+1))).

For a common interval of multiples, width n times this length (rounded up) suffices for this restricted subclass. In particular balanced semiprimes give width O(n^(4/3)/log(2n)^(2/3)), and balanced triple-prime products give O(n^(5/4)/log(2n)^(3/4)). This is a log improvement over the all-divisors written endpoint on the balanced semiprime class and a polynomial improvement on the balanced triple class, not an unrestricted improvement. The proof does not require short-factor sieving, and handles repeated primes.

The same method permits a bounded number of possible cofactors per tuple (C>1), arbitrary allowed phase sets via their actual B_i,T_i, and large signed starts. For an arbitrary-phase cyclic problem the proof applies when phase labels are meaningful (the modulus is divisible by the label primes), with each row k distinct sites and invertible index modulo primes not dividing d. A cyclic Hall witness in a sufficiently large modulus can alternatively be lifted as in the existing empty-gap reduction. Neither variant covers unrestricted arbitrary phases.

## Limitations

Prime rows (r=1) and families with large cofactor multiplicity are not controlled at the target scale by this inequality. No claim about the cash root, unrestricted modular H2, or a smaller universal exponent is made. The accompanying checker audits finite degree and incidence inequalities, not the asymptotic prime count.
