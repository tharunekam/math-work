# Critical-exponent growing-window obstruction via deterministic small-prime compensation

Isolated support for the same Erdős 647 claim. Root UNSOLVED; no principal generation acquired, no publication. This is a strict quantitative improvement of ../growing-window-sparsity/README.md, not a new low-range search or a universal rejection.

## Theorem

Let a = log(2)/(1+log(2)). For every fixed C>0 there exist constants b,c>0 such that, for all sufficiently large positive integers X, put L=log X, ell=log L, J=floor(b L^a). Uniformly for positive integers A with log A<=L^C and all integral B, the number of x in [1,X] with n=Ax+B>2J and

    tau(n-j)<=j+2 for every J<j<=2J

is at most X exp(-c L^a/ell). This attains the critical power a in the exponent, up to a single log log X divisor, unlike the previous result restricted to every fixed smaller power. The theorem applies to strict attaining records with gaps <=J; their earlier scores satisfy even stronger budgets. All constants are asymptotic; no effective threshold or numerical endpoint certificate is claimed.

## Proof

Write omega for the number of distinct prime factors. At every survivor, 2^omega(n-j)<=tau(n-j), so the total of omega over the J predecessors is at most J log(2J+2)/log 2. For each prime p<=J, the block [n-2J,n-J-1] of J positive consecutive integers contains at least floor(J/p) multiples of p. In fact with N=n-J-1 its exact count is floor(N/p)-floor((N-J)/p), at least floor(J/p) by the floor addition inequality. Thus the contribution of these small primes is at least

    D_J = sum_{p<=J} floor(J/p) >= J sum_{p<=J} 1/p - pi(J)
        >= J(log log J-O(1)).

This holds deterministically, including primes dividing A. It is the new compensation, absent from the earlier growing-window bound. The reciprocal estimate used here and below is classical Mertens' theorem sum_{p<=y}1/p=log log y+O(1); see https://personal.science.psu.edu/rcv4/571s25/Class571-01.pdf (Theorem 19). No prime-tuple conjecture is used.

Let h be the least even integer >=100J, z=floor(X^(1/(4h))), and P={p:2J<p<=z, p not dividing A}. Eventually z>2J. Mark p in P if n is congruent to one of J+1,...,2J modulo p. Since p>2J each mark contributes to precisely one predecessor's omega count and is disjoint from the small-prime counts. Let R(x) count marks, and put H=J log(2J+2)/log 2-D_J. For survivors R<=H. If H<0 there are none; otherwise 0<=H<=J log(2J+2)/log 2. With t=1/ell (eventually 0<t<=1/2) and s=-log(1-t), the survivor indicator is bounded by exp(sH)(1-t)^R.

For any q-subset S of P with product d, CRT gives exactly J^q residue classes of x modulo d realizing all marks because A is invertible at all p in S. Each class has X/d+error with |error|<=1 representatives in [1,X]. Even truncation at h in the expansion of (1-t)^R is an upper bound (Taylor remainder sign, or exact binomial when h>=R). Summing and extending the independent truncated product to its full product gives

    mean (1-t)^R <= exp(-t J T)
       + (h+1)(Jz)^h/X + sum_{q>h} Lambda^q/q!,
    T=sum_{p in P}1/p, Lambda=t J T.

The product bound is from 1-tJ/p<=exp(-tJ/p). The tail bound uses elementary symmetric polynomials bounded by Lambda^q/q!. These are the same finite CRT/Bonferroni estimates as the previous packet.

For the new main term, the primes dividing A with p>2J have bounded reciprocal mass, uniformly in A: those <=L^(C+1) contribute O_C(1) by Mertens' theorem, since log log(L^(C+1))-log log(2J)=O_C(1) for fixed b and a>0; the bound is asymptotically independent of b (for X sufficiently large depending on b). If the upper cutoff is less than 2J this part is empty. Those >L^(C+1) contribute at most (log A/log 2)/L^(C+1)=O(1/L). Therefore

    T >= log log z-log log(2J)-O_C(1)
      >= ell-log h-log log(2J)-O_C(1).

The floor in z changes log log z by o(1). Using D_J cancels the removed small-prime mass:

    T-H/J >= ell-log h-log(2J+2)/log 2-O_C(1)
            >= ell-(1+1/log 2)log J-O_C(1).

Since a(1+1/log 2)=1 and J=floor(b L^a), choose b>0 sufficiently small (depending only on C) that the last expression is at least 4 for all sufficiently large X. No dependence on A or B enters this choice. Also H/J<=ell eventually, since a/log 2=1/(1+log 2)<1. With s<=t+t^2 for 0<t<=1/2,

    sH-tJT <= -tJ(T-H/J)+t^2H <= -3J/ell.

For the error terms, Mertens gives T<=ell+O(1), so Lambda<=2J eventually. h>=100J implies q!>=(q/e)^q and sum_{q>h} Lambda^q/q!<=2^(-h). Meanwhile sH<=2J. Hence the multiplied tail is exponentially small in J. The multiplied CRT error is at most

    exp(-3L/4 + h log J + log(h+1) + 2J),

which is exp(-Omega(L)) because a<1. Combining all three contributions and absorbing their sum proves count <=X exp(-2J/ell) eventually, which implies the displayed theorem for some c>0 (e.g. c=b/2). The proof works for arbitrary translations B, and does not rely on an equidistribution assertion for the marked primes beyond the finite CRT count.

## Consequence and limit

The exponent L^a/ell grows faster than L^alpha ell for every fixed alpha<a. In either fixed-modulus gap-six or gap-eight prime family documented earlier, the new bound makes the fraction of prime parameters passing the critical window at most O(log X exp(-c L^a/ell)), by the prime number theorem in a fixed reduced progression. Every failure here is an actual strict earlier score excess once J exceeds the attaining gap. This does not show the exceptional set is empty: the numerical upper bound on its cardinality still tends to infinity. No complete witness or disproof, no claim that the asymptotic is optimal. The next obligation remains nonlocal control or a complete candidate among the rare exceptions, rather than additional fixed-prime sieves.

## Verification

The new finite deterministic count and disjoint-prime budget were tested with 3069 Python cases and an independently written JavaScript replay at large integer offsets; these are checks of the finite arithmetic ingredients, not a numerical proof of the analytic asymptotic. The Lean draft proves the floor and finite-sum bridge only, not Mertens or the analytic theorem. Local Lean/lake/elan unavailable and network git DNS failed; previous push had no Actions runs. No independent subagent execution tool available. No CI or ownership files outside the assigned support directory changed.
