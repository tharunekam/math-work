# Sharp host density threshold for a critical upper peak

Every H⊂ℕ of positive **upper natural density** contains an infinite B_h set with positive critical upper density, for every h≥2, extending any prescribed finite B_h prefix in H. For a sufficiently small specified c=c(h,H)>0 one can arrange limsup A(X)/X^{1/h}=c and lower logarithmic growth exponent zero. Conversely no rate of convergence to zero in the host density can guarantee any positive critical peak: for every prescribed nondecreasing ω(X)→∞ there is a host H with H(X)≫X/ω(X) for all large X for which every B_h subset has limsup A(X)/X^{1/h}=0 simultaneously for all h≥2.

## From a positive upper density to a peak

Choose δ>0 so arbitrarily large Y have |H∩[0,Y]|≥δY. Given the old nonempty B_h seed F with maximum R, use a large prime q>h and q>R, and a prime low radix L in [Kq,2Kq]. K is a fixed constant sufficiently large in terms of h,δ. For each a∈F_q encode its first h−1 moments in base hq as an integer U(a), and let v(a)=L U(a)+[a^h]_q. The parameter a is recovered from a distinguished high digit. We have 0≤v(a)≤C_hKq^h. Choose q in a fixed small constant-factor range around Y^{1/h} by Bertrand so all v(a)≤δY/8, while q≥c′_{h,δ}Y^{1/h}. The density endpoints Y are unbounded and can exceed any requirements from the old row.

Translate all these sites by one uniformly random integer D between ceil(δY/8) and floor((1−δ/8)Y). For each a the possible locations v(a)+D contain all integers in [δY/4+2,(1−δ/8)Y−2]. The host has at least (δ−δ/4−δ/8)Y−O(1) sites there. Thus every site individually survives with probability at least δ/4 for large Y, and the probability of retaining at least δq/8 vertices is at least δ/8. A prescribed finite forbidden set can be deleted from H first.

Exclude the translations D for which some nonzero k with |k|≤h has kD modulo L within cyclic distance hq of zero. Since L is prime above h and D occupies an interval of length comparable to Y≫L, each congruence has probability at most (1+o(1))/L. The bad probability is O(h²/K), so a choice with both a positive host fraction and no forbidden congruence exists. In an equality of two h-sums, reduction modulo L now forces the same number r of fresh sites: all old terms and low moment digits contribute between 0 and hq. Subtract rD; since hq<L, both high sums and the residual sums agree. For r<h the first r moments recover the common field multiset, and the old B_h set settles the rest by padding. For r=h, the low sum gives the final field moment as well. The same argument applies to every subset of the available new points.

The new host vertices have cardinality ≥δq/8 by height Y and start above δY/8. Their largest new-site ratio W=max_{X≥1} N(X)/X^{1/h} is bounded below by a positive constant c_* depending only on h,δ and above by the universal finite B_h counting bound. For any fixed 0<c≤c_* retain the increments of floor(ck/W) in increasing new rank k. Then the maximal new-site ratio tends to c, the old count divided by X^{1/h} is negligible whenever X≥δY/8, and below the block the old ratio only decreases. Iterate, choosing Y so large that at X=floor(δY/16) the old count's logarithm divided by log X tends to zero. Later blocks start above all these endpoints. This proves the claimed exact upper peak and zero lower exponent.

## Arbitrarily slowly vanishing density can preclude every peak

In each dyadic block [2^k,2^{k+1}) retain just the multiples of

    m_k=max(1,min(floor(ω(2^k)),floor(2^{k/2}))).

The block has order 2^k/m_k host sites. For 2^K≤X<2^{K+1}, the previous entire block already gives H(X)≫X/ω(X), by monotonicity of ω. Since m_k→∞ the upper density of H is zero, by summing the geometric block bounds.

For any B_h subset A, divide its portion in this block by m_k. It becomes a B_h set in an integer interval of length O(2^k/m_k). Counting h-sums gives at most O_h(1+(2^k/m_k)^{1/h}) points there, uniformly in A. Consequently A(X)/X^{1/h} is bounded by a vanishing term plus a constant multiple of Σ_{k≤K} 2^{−(K−k)/h}m_k^{−1/h}, which tends to zero by a finite-tail split of the geometric series. The host is independent of h.

Finally positive upper density alone cannot force a polynomial lower bound on A(X) for any γ>0: a host consisting of intervals [Y_n,2Y_n] with Y_{n+1} growing sufficiently fast already has lower logarithmic growth exponent zero. A positive **lower** natural density suffices instead for any strict γ<2/(h²+2), by [SubfieldLowerNaturalHosts.md](SubfieldLowerNaturalHosts.md).
