# Exact stabilization of small signed Fibonacci-shift differences; full H2 shell obstructions

Let S={F_i+F_j^2 : i,j>=2, at least one of F_i,F_j odd}. For B>=0 let D_B=(S-S) intersect [-B,B], a priori defined by unbounded indices. The following proves a logarithmic cutoff for the ENTIRE dictionary D_B, not merely for offsets <=B.

## Stabilization theorem (elementary algebraic norm)

Set alpha=(1+sqrt(5))/2, beta=(1-sqrt(5))/2=-1/alpha. Let T(B) be the least nonnegative integer with (3/2)^T > 14(5B+11). Put G=12 and K(B)=max(T(B)+4G,15+3G).
Then D_B equals (S_K-S_K) intersect [-B,B], where S_K restricts both indices to 2..K. More precisely any signed difference has a bounded-height witness preserving each original ordinary index modulo 3 and each original squared index modulo 6.

Proof. Write d=F_s+F_t^2-F_i-F_j^2 with |d|<=B. In the quadratic integer ring Z[alpha], define
W = sqrt(5) alpha^s - sqrt(5) alpha^i + alpha^(2t) - alpha^(2j).
Its trace (sum with its conjugate) is 5d+2((-1)^t-(-1)^j), by Binet and 5F_t^2=L_(2t)-2(-1)^t. Thus |W|<=5B+11, since the absolute value of its conjugate is bounded by 2sqrt(5)+2<7.

Every subexpression U made of any subset of these four labeled monomials is an algebraic integer. If U is nonzero and its minimum exponent is M, then |conj U|<7 alpha^(-M), and its norm is a nonzero integer. Hence |U|>alpha^M/7. If its maximum exponent is L, then |U|<7 alpha^L. Both bounds are uniform even when several exponents coincide.

Sort the four exponents s,i,2t,2j with their original labels. Start cursor=T. Scan the sorted exponents e in order, updating cursor=max(cursor,e), unless e>cursor+G. At that first gap split into lower and higher parts W_L,W_H (the lower part can be empty). All lower exponents are <=T+4G. The higher minimum M is greater than cursor+G. Since alpha^G>(3/2)^12>98 and alpha^T>14(5B+11), if W_H is nonzero then |W_H|>14 alpha^cursor>=2|W_L| and |W_H|>2(5B+11). The triangle inequality contradicts |W|<=5B+11. Therefore W_H=0. If no gap occurs, all exponents are already <=T+4G.

For a zero higher part, split its sorted labeled exponents further at every gap >G. Every resulting cluster has sum zero: at any such split the upper part, if nonzero, has magnitude >alpha^M/7>7 alpha^L bounding the lower part, contradicting their sum zero. Induct over the splits. Each cluster has exponent diameter <=3G. For a cluster of minimum exponent M, translate every exponent down by the same multiple of 12, namely 12 floor((M-4)/12), to make its minimum lie in [4,15]. This keeps each zero sum zero (multiplication by an invertible power of alpha), and all translated exponents lie in [4,15+3G]. It preserves ordinary indices modulo 3, and each squared exponent stays even and its half is preserved modulo 6. Thus the shifted original indices are still >=2, and the parity of each Fibonacci term and the parity correction in the trace identity are unchanged. All indices are <=K, and d is exactly unchanged. This proves the forward inclusion; the reverse inclusion is immediate.

Consequently |D_B|<=K(B)^4=O((log(B+2))^4) even if original offsets range over arbitrarily high indices. The cutoff is intentionally conservative and does not claim optimality.

## Application 1: almost every prime root, now for the entire H2 shell

Use the uniform two-polynomial prime upper bound proved in ALMOST-ALL-ROOTS.md (fe63b5040d071b522d235a6bd4107fdf7f749a60). For fixed A>0, epsilon in (0,1), and |d|<=B=(log(2X))^A, the count of X<m<=2X with m and m^2-d prime is O_{A,epsilon}(X/(log X)^(2-epsilon/2)). A nonnegative square d contributes zero for large X. The bound is uniform in d.

If ANY eligible offset u (including arbitrarily large indices) has a representation m^2+u=p+h with |p-m^2|<=(log m)^A and eligible h, then d=h-u belongs to D_B. Union over this complete dictionary, not over a height-restricted list of original targets. The dictionary size is O_A((log log X)^4). Absorbing it into (log X)^(epsilon/2) gives O_{A,epsilon}(X/(log X)^(2-epsilon)) exceptional prime roots, as before.

Thus at relative density one among prime roots, EVERY original H2 input in the full shell m^2+u<(m+1)^2 has no eligible odd prime summand in that fixed polylogarithmic window. In fact the conclusion holds simultaneously for all u in S, without the shell restriction. This strictly extends the earlier small-u result. No distribution assumption or claim of no distant witnesses is involved.

## Application 2: full shell at subexponential radius on an unbounded sequence

Fix integer B>=4. Use the exact stabilized dictionary of EVEN d in D_B (both prime root and odd prime summand are odd). For each d other than 0 and 2 choose a divisor q_d>1 of |d-1| (always odd >=3). Set P=lcm(2(B+1), all q_d), A0=P-1, E=A0^2-2, Q=P E, b=Q-A0. Then gcd(b,Q)=1, m>=b>B+E for m in the nonnegative reduced class b mod Q, and m is odd. Moreover m^2-d has a proper divisor for every d in the dictionary: m for d=0, E for d=2, q_d otherwise. Indeed m=1 mod P, m=-A0 mod E, and m^2-d>=m^2-B>max(m,E,P). This is the same elementary progression argument as SIMULTANEOUS.md but with the complete stabilized dictionary.

Since |D_B|=O(log^4 B) and each q_d<=B+1, log Q=O(log^5 B). Apply Linnik's least-prime theorem to this reduced class, as cited in SPARSE-GAP.md, to choose a prime root m<=C Q^L. The roots are unbounded since m>=b and P>=2(B+1). There is a constant c>0 such that exp(c(log m)^(1/5))<=B along the resulting sequence. For every eligible shift u, any eligible odd prime residual within that radius would be m^2-d with d in the complete even dictionary, a contradiction. In particular EVERY original eligible input in the full prime-square shell is simultaneously obstructed within this radius, not just u<=B.

For any fixed B, the same obstruction holds for every prime in the reduced progression (infinitely many by Dirichlet). The theorem gives an explicit finite recipe for checking or producing new full-shell obstruction roots, without enumerating the full shell of offsets of a huge m.

All proofs above are mathematical research, not stock Lean verdicts or a counterexample to H2. The full-shell displacement lower bounds leave possible prime witnesses outside the window. A154258, H1, and H2 remain open.
