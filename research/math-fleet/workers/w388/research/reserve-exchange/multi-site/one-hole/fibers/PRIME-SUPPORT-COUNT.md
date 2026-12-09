# Prime supports near a primorial

Let \(P_m=p_1\cdots p_m\), \(x=p_m\), and let \(N_m(B)\) count the squarefree integers \(R\) with exactly \(m\) prime factors and \(R\le P_m e^B\). All logarithms are natural. This note gives the size of the product search relevant to the normalized gap \(P_m j(R)/R\).

For fixed \(A>0\), uniformly for \(1\le B\le A\log m\),
\[
 \log N_m(B)\ll_A\sqrt{mB}.
 \tag{1}
\]
Every individual support in this range omits \(O_A(\sqrt{mB})\) primes from the first \(m\). The same bounds hold for any fixed positive lower endpoint in place of 1.

For fixed \(b>0\) and \(0\le\gamma\le1\), set \(B_m=b(\log m)^\gamma\). Then
\[
 \frac{\log N_m(B_m)}{\sqrt{mB_m}}\longrightarrow
 \pi\sqrt{\frac23}\qquad\text{in natural density over }m.
 \tag{2}
\]
Convergence in density means that for every fixed positive tolerance, the proportion of ranks outside that tolerance tends to zero. The assertions here are paper deductions from the indicated analytic estimates.

## A product bound with no assumption on short prime gaps

To form a support, omit primes \(p\le x\) and insert the same number of primes \(p>x\). The exact logarithmic increase in its product is the sum of the costs \(c_p=|\log(p/x)|\) of the toggled primes. Write \(W=\sqrt{mB}\), \(t=m/W\), and \(h=x/t\). Dropping the equal-cardinality constraint gives
\[
 N_m(B)\le e^{tB}\prod_p(1+e^{-t c_p}).
\]
Near \(x\), split \([x/2,2x]\) into intervals of length \(h\) outwards from \(x\). In the \(j\)-th band, numbered from zero on each side, the weight is \(O(e^{-j/2})\). Brun–Titchmarsh bounds the count in each full or clipped band by \(O(h/\log h)=O(W)\), since \(x\sim m\log m\) and \(\log h\sim\frac12\log x\). Below \(x/2\) the total is \(O(x2^{-t})\). Above \(2x\), sum over all integers to bound it by \(O(x2^{-t})\). The logarithm of the product is \(O(W)\), which proves (1). Giving every toggle an additional factor \(e\) in the same product gives \(e^{2k}\le \exp(O(W))\) for every single feasible support with \(k\) exchanged primes.

In particular, for every fixed \(D\), the set of squarefree supports satisfying \(P_mj(R)/R\ge j(P_m)m^{-D}\) has size at most \(\exp(O_D(\sqrt{m\log m}))\). The usual polynomial upper bound for the arbitrary-support Jacobsthal function gives \(R/P_m\le m^{O_D(1)}\). This covers every exact maximizer and the stated approximate ones. The lower counts below concern feasible products and impose no lower bound on the number of gap maximizers.

## Local counts at prime centers

For \(B=B_m\), use the scale \(h=x\sqrt{B/m}\) above. At all but a density-zero proportion of indices, the prime point measure in the variable \((p-x)/h\), divided by \(W\), converges locally to Lebesgue measure. Precisely, for any fixed finite set of bounded intervals, their counts divided by \(W\) converge in density to their lengths.

Here are details of the change from Lebesgue-almost-all centers to prime centers. In the primary theorem of Zaccagnini, take its function \(\varepsilon(X)=0\). For any fixed \(\eta>0\) and \(X^{1/6}\le H\le X\), the measure of centers \(s\in[X,2X]\) for which the error in \(\pi(s)-\pi(s-H)\) exceeds \(\eta H/\log X\) is
\[
 O_\eta\left(X\left(\frac{\log\log X}{\log X}\right)^2\right)
   =o(X/\log X).
\]
Using the theorem on neighboring dyadic ranges also covers bounded translations of size \(O(H)\). For fixed bin edges and a *fixed* local scale \(h_0\), each starting prime \(p\) with a fixed positive relative error gives a whole interval of centers \([p+c h_0,p+c h_0+1)\) violating half that tolerance, using the same frozen shift \(c h_0\). The change of the count on a unit move is bounded by an absolute constant. These intervals are disjoint for distinct primes. Hence there are \(o(X/\log X)\) bad prime centers. This direct argument uses the quantitative mean-square error.

To freeze the scale, partition a dyadic range of \(x\) into finitely many pieces of endpoint ratio at most \(1+\eta\). By the prime number theorem, \(m\sim x/\log x\) uniformly there, so the scale \(h\sim \sqrt{b x(\log x)^{1+\gamma}}\) varies from its frozen value by \(O(\eta h)+o(h)\). Brun–Titchmarsh bounds the changed endpoint counts by \(O(\eta W)+o(W)\) for fixed \(\eta\). First take the range sufficiently large, then choose \(\eta\) arbitrarily small. This proves the assertion for any fixed finite family of intervals. It is enough to use these finite families throughout.

## The entropy constant

Fix \(a>0\). In the product upper bound use \(t=a m/W\), retaining the spatial scale \(h=xW/m\). On a fixed bounded scaled interval \(u=|p-x|/h\), the exponent \(t c_p=a u+o(1)\) uniformly. Apply the local counts on a fixed partition and use Riemann sums. The preceding short-interval estimate bounds the contribution at \(u>T\), after division by \(W\), by \(O_a(e^{-aT/2})+o(1)\). The upper limit in density of \(\log N_m(B)/W\) is therefore at most
\[
 a+2\int_0^\infty\log(1+e^{-au})\,du
 = a+\frac{\pi^2}{6a}.
\]
Its minimum is attained at \(a_0=\pi/\sqrt6\).

For the lower bound take \(a>a_0\), \(f(u)=(1+e^{au})^{-1}\), and bins \([j\Delta,(j+1)\Delta)\) on both sides of \(x\), up to a fixed \(T\). In each matched pair of bins containing \(n_-,n_+\) primes, select exactly \(k_j=\lfloor f(j\Delta)\min(n_-,n_+)\rfloor\) primes on each side. Handle \(p=x\) consistently in the left first bin. Every selection gives a distinct support with exactly \(m\) primes. On good ranks \(n_\pm/W\to\Delta\) for fixed bins, in density. The limiting cost divided by \(B\) is bounded by \(2\sum_j (j+1)\Delta\,f(j\Delta)\Delta\). Since \(2\int_0^\infty u f(u)\,du=\pi^2/(6a^2)<1\), sufficiently fine bins leave a fixed positive margin. Each resulting support satisfies even the strict cutoff.

Writing \(H(v)=-v\log v-(1-v)\log(1-v)\), Stirling's formula on the two binomial counts gives a lower limit \(2\sum_j H(f(j\Delta))\Delta\). Let the mesh shrink and \(T\) increase. The identity \(H(f(u))=\log(1+e^{-au})+au f(u)\) gives \(2\int H(f)=\pi^2/(3a)\). Taking \(a\downarrow a_0\) establishes (2). Both integrals follow by the alternating reciprocal-square sum. Every use of prime regularity involves only a finite family of bins for the requested tolerance.

## Uniform lower bounds and an OEIS application

There is an elementary sharp-order lower bound on a positive proportion of ranks in each dyadic band even without a mean-square theorem. For \(M\le m\le2M\) and \(1\le B\le A\log M\), put \(k=\lfloor c\sqrt{MB}\rfloor\) for sufficiently small absolute \(c\). Partition the indices into consecutive blocks of \(4k\). Their total span is \(O(M\log M)\), so at least half the full blocks have prime span \(O(k\log M)\). Every middle rank in a good block can replace its last \(k\) primes by any \(k\) of the surrounding \(2k\); the cost is \(O(k^2/M)\le B\), with at least \(\binom{2k}k\) choices.

For **every** sufficiently large rank, the final displayed inequality in Baker–Harman–Pintz supplies \(\gg x^{0.525}/\log x\) primes on each side of \(x\) within distance \(2x^{0.525}\). Choose \(k=\lfloor c B x^{0.475}\rfloor\) on each side with a small constant \(c\). Every exchange costs at most \(O(kx^{-0.475})\le B\). Each pool has at least \(x^{0.05-o(1)}k\) choices per selected prime in the inequality \(\binom nk\ge(n/k)^k\). Hence \(\log N_m(B)\gg_A B x^{0.475}\log x\), for \(1\le B\le A\log m\). This argument uses the quantitative lower count on page 562 of that paper.

OEIS A393006, defined by Amiram Eldar, counts positive integers \(n<P_{m+1}\) with \(\omega(n)=m\), including prime powers. The possible radicals belong to the preceding product window with \(B=\log p_{m+1}\sim\log m\). Each has fewer than \(p_{m+1}\) possible integer multipliers, because every radical is at least \(P_m\). This contributes \(O(\log m)=o(\sqrt{m\log m})\) to the logarithm. The squarefree lower constructions satisfy the strict product bound. Sandwich with \(B=(1\pm\eta)\log m\) and let \(\eta\downarrow0\). Thus the logarithm of Eldar's sequence has normal order \(\pi\sqrt{2m\log m/3}\) in density. No registered official target for this sequence was found in the canonical statement tree.

Analytic references: A. Zaccagnini, *Primes in almost all short intervals*, Acta Arith. 84 (1998), 225–244, main theorem, https://bibliotekanauki.pl/articles/1390756.pdf. H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), Theorem 2; the ordinary interval form is quoted in https://math.mit.edu/~drew/PrimeGapsOberwolfach3.pdf. R. C. Baker, G. Harman and J. Pintz, *The difference between consecutive primes, II*, Proc. London Math. Soc. 83 (2001), 532–562, final displayed inequality, https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf. OEIS Foundation, A393006, https://oeis.org/A393006. The accompanying normalized-gap note gives the Jacobsthal sources.
