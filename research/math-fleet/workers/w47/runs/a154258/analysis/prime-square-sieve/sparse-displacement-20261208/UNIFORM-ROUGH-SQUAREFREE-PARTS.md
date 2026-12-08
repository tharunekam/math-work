# Uniform squarefree rough parts of prime-square residuals

Independent W47 note, 2026-12-08. This counts repeated prime factors, not prime witnesses. It uses no unproved squarefree-value or primality hypothesis. The exact estimate works for arbitrary displacement sets and complements CENTRAL-DIVISOR-EXCLUSION.md (6f8d14b9).

## Elementary large-square-divisor estimate

Let X>=8, 1<=B<X, and d be a nonzero integer with |d|<=B. Take integers 2<=Y<=Q<X. For prime roots X<=m<=2X, let E(d,Y) be the set for which there exists a prime q>Y with q^2 | m^2+d. Set K=floor((4X^2+B)/Q^2). Then

    |E(d,Y)| <= 2X/(Y-1)+2Q+K+72 B sqrt(K).

Proof. For odd prime Y<q<=Q, q cannot divide m, since m is prime and q<X. If q|d there are no roots. Otherwise the congruence m^2=-d modulo q^2 has at most two roots: the difference of squares of two unit roots implies either equality or negation modulo q^2. Each residue class has at most X/q^2+1 integers in the closed interval. Summing over all integers greater than Y bounds this part by 2X/(Y-1)+2Q. This step uses primality of m only to eliminate nonunit roots.

For q>Q we may ignore primality of q and m. Write

    m^2+d=k q^2,   1<=k<=K.

Fix k. For X<=m<=2X, we have X^2/(2k)<=q^2<=9X^2/k. Consequently

    |m/q - sqrt(k)| = |d|/[q^2(m/q+sqrt(k))]
                      <= 2 B sqrt(k)/X^2.

Distinct solutions (m,q) have distinct fractions m/q: equality makes them positive rational multiples of one another, and the same nonzero norm m^2-kq^2=-d forces that multiple to be one. Two distinct fractions have distance at least 1/(q_1 q_2)>=k/(9X^2), because their cross difference is a nonzero integer. The possible fractions lie in an interval of length 4B sqrt(k)/X^2. Hence at most 1+36B/sqrt(k) solutions occur for this k. This argument works even when k is a perfect square and requires neither Pell recurrences nor any factoring of d. Summing over k gives K+72B sqrt(K), as claimed.

For D any finite set of nonzero displacements with |d|<=B, the same bound multiplied by |D| holds for the union. Taking Q=floor(X^(2/3)) (for X sufficiently large) gives

    O(|D| (X/Y + X^(2/3) + B X^(1/3))).

## Full-shell simultaneous consequence

Let D_B be the nonzero even part of the complete eligible Fibonacci displacement dictionary. Its logarithmic stabilization at 862b1f7c and sharp count at 4e50dcd3 give |D_B|=O((1+log B)^4). This consequence uses that previous count; the exact estimate above is independent of it.

Fix 0<alpha<1 and B=floor(exp((log X)^alpha)), and fix M>0. Choose Y=ceil((log X)^(4alpha+M+2)). Then for every sufficiently large X all but O(X/(log X)^(M+2)) prime roots in [X,2X] satisfy:

    For EVERY d in D_B and EVERY prime q>Y, q^2 does not divide m^2+d.

Here the X^(2/3) and B X^(1/3) terms times |D_B| are smaller than X times any prescribed negative power of log X. In particular the conclusion has relative natural density one among prime roots in each dyadic interval, with a quantitative exceptional bound via PNT.

Thus every noncentral eligible near-square residual has squarefree part above the polylogarithmic threshold Y, simultaneously across all eligible original offsets. If two residuals m^2+d and m^2+e are distinct, their gcd divides d-e, so no prime q>2B can occur in both. Together with the squarefree-part conclusion, all factors above max(Y,2B) are simple and occur in at most one distinct residual. The central square d=0 is excluded, necessarily, because m^2 has the repeated factor m.

Combining with CENTRAL-DIVISOR-EXCLUSION.md on the same intervals (taking a union of exceptional sets), for relative-density-one prime roots every nonsymmetric composite near residual lacks all divisors in the wide central band, and any factors above Y are simple. If a residual is Y-rough in the sense that its least prime divisor exceeds Y, then it is squarefree, whether prime or composite. No claim is made that there exists such a residual in a particular inner window, or that these squarefree composites cannot exist. This is a necessary structural restriction for the near-N obstruction and is not an unconditional pointwise prime-existence result.

A154258 and the two infinite children remain OPEN; no Lean verdict is asserted.
