# Independent noncontributor review of the prime-power donor block

Reviewer: `/root/coordinator_adapter`. Repository scope: `tharunekam/open-math-agents` only.

**Verdict: PASS, with no requested mathematical correction.** This is the independent noncontributor review of the entire stated theorem, including the finite positive constant and convex endpoint estimate. I did not contribute to the construction, suggest the positive-constant route or boundary argument, or edit an author source. The contributor disclosures in the source are appropriate; their checks are not substituted for this independent review.

The frozen source is `POWER_CORRECTION_DONOR_BLOCK.md`, SHA256 `b25046c9f5cc506765c4e009b90643274f5810bfd029a88858b49b11655c8a9c`; its manifest is `432fd309e2107c64cea70c4ca5823c50fa37ff6ac6a313910173bb9a83da1007`. Every listed source/result/checker and all four input bindings match their byte counts and SHA256 values. Listed Git blob hashes also match. The independent arithmetic result is `COORDINATOR_POWER_DONOR_REPLAY.json`, SHA256 `c2261e79a039145563ec1cd351e1e66850a24f7628b915a398443359a7a16a59`.

## 1. The actual semiprime formula and the designated loss

For odd primes \(p<q<2p\), the four dilations of \(pq\) give exactly
\[
e_{pq}=h_{pq}+\frac{h_q[\{p\}]}{p(p+1)}
+\frac{h_p[\{q\}]}{q(q+1)}+0.
\]
The forced-prime recurrence at degree \(q<2p\) is
\(h_q[\{p\}]=h_q+p\,t_{q-p}/(p+1)\).
The full-prime signed mean satisfies \(t_k=-W_{k+1}\), so no odd-only normalization factor may be inserted. At prime degrees \(h_p=e_p\) and \(h_q=e_q\); forcing \(q>p\) is inert in degree \(p\). These facts produce the stated formula (5), including the exact loss \(-W_{q-p+1}/(p+1)^2\).

Since \(r=q-p\) is even, the unique partition of \(r+1\) with \(r\) parts is \((2,1^{r-1})\). Its moment is \(1/3\), its one marker is \(r-1\), and its cycle denominator is \(2(r-1)!\). Thus the designated positive component is exactly \(1/[6(r-2)!]\), including \(r=2\). Paying this component is a different statement from paying the full signed marker. The source consistently preserves that distinction.

## 2. Original partition, actual negative correction, and boundary

For \(r\ge4\), the source partition \(\lambda=(p^2,2p,p^{r-2})\) has total \(pq\), even length \(r\), and cycle denominator \(2p^{r+1}(r-2)!\). The local prime-two factor is \(1/3\). The squarefree prime-\(p\) factor is
\(S/(p+1)\), \(S=p+(p-1)^r\).

In the additional \(p^2\) branch, one Ramanujan factor is \(p(p-1)\) and the other \(r-1\) factors are \(-p\). Dividing their product by \(p^2\), then by the prime-support normalizer \(1+1/p\), gives \(-(p-1)p^{r-1}/(p+1)\). The \(q^2\) branch vanishes. All remaining primes normalize to one. This independently gives both source weights (6)--(7) and the correction
\[
w_{pq}(\lambda)-s_{p,r}=-(1-p^{-2})L_{p,r}.
\]
The numerator of the actual weight is at most \(p-3(p-1)^3<0\): expand the difference of the two \((r-1)\)-st powers into its positive finite sum. Hence the source really is negative in the actual family. Moreover \(s_{p,r}<|(w-s)|<L_{p,r}\), so the unrefined squarefree source alone is insufficient in this range.

The difference \(L_{p,r}/p^2\) agrees with the contribution of \((p,2,1^{r-2})\) in \(e_q/[p(p+1)]\): its moment is \(1/[3(p+1)]\) and its cycle denominator is \(2p(r-2)!\). The construction pays the larger designated amount without borrowing that positive term.

At \(r=2\), the source is \((p^2,2p)\). The algebra \((p+1)(p^2-p+1)=p^3+1\) gives exactly
\[
s_{p,2}-L_{p,2}=\frac1{6p^3(p+1)^2}>0,
\quad w_{pq}(\lambda)=\frac1{6p^3(p+1)}>0.
\]
The latter is not asserted to exceed the loss. The source clearly distinguishes the squarefree reservoir from the actual positive-block conclusion, avoiding an invalid boundary comparison. No negative multiplicity is used: the refinement definition applies only for \(r\ge4\).

## 3. Refinement factors, all coincidences, and disjointness

For \(1\le a<p/2\), each refinement has total \(pq\) and even length \(r+2\). Since \(p\) is prime and \(a<p\), \(\gcd(a,p-a)=1\), so its overall gcd is one. Every nonsquarefree Ramanujan divisor product therefore vanishes; its actual and squarefree contributions coincide.

Exactly \(r\) parts are divisible by \(p\), giving the same factor \(S/(p+1)\). Precisely three parts are even, keeping the prime-two factor \(1/3\). Any other odd prime dividing \(a(p-a)\) divides exactly two parts, yielding \((\ell^2-\ell+1)/(\ell+1)\). This proves the complete moment factor \(S K(a(p-a))/[3(p+1)]\) with every cutoff prime accounted for.

The unmerged cycle product is \(2p^r a^2(p-a)^2(r-3)!\). If \(a=1\), the new \(pa=p\) merges with the retained copies and contributes the factor \(r-2\). If \(a=2\), it merges with the retained \(2p\) and contributes the factor two. For \(p\ge7\) and \(a<p/2\), these are the only coincidences: the two small parts are unequal and below \(p\), the two larger new parts are unequal, and the other possible merges are excluded by these inequalities. The stated ratio (11) follows exactly.

The largest part \(p(p-a)\) determines \(a\), so donors are distinct. None contains \(p^2\), and their gcd one also separates them from the source. The smaller factor of the balanced semiprime is unique at this degree. This is a valid disjoint block, not a global allocation to other negative source partitions. Any potentially prime part is at most \(p<pq/2\); larger parts are composite. Hence no donor is reused from an upper-half-prime-part block of the separately reviewed compensation theorem.

## 4. Independent validation of the finite constant

For odd primes, \((\ell^2-\ell+1)/(\ell+1)>1\), so \(K\ge1\). Coprimality gives \(K(a(p-a))=K(a)K(p-a)\). The strict denominator inequality \(p/(p-a)^2>1/p\), with the two special multiplicity factors handled separately, yields
\[
D_A(p,r)>\frac{1+(r-2)T_A}{p},
\quad T_A=\frac18+\sum_{a=3}^A\frac{K(a)}{a^2}.
\]
The \(1/8\) comes from \(a=2\), not from an unmodified general-term sum; the \(a=1\) donor supplies the separate \(1/p\). The domain \(p\ge2A+1\) ensures all chosen donors are allowed.

I independently recomputed the predetermined \(A=1024\) certificate using a smallest-prime-factor recurrence, importing no author code and using neither its trial-factorization evaluator nor its divisor-convolution implementation. Each of the 1,022 positive rational terms was divided on the exact millionth grid with an integer quotient and remainder. The independent floor total is **2,648,519**, and adding exactly \(1/8\) gives
\[
T_{1024}\ge\frac{2773519}{1000000}=2+\frac{773519}{1000000}>2.
\]
The exact unfloored rational sum also matches the author's SHA256. The replay records sixteen contiguous block sums and a digest of all floor records. It evaluates one fixed positive auxiliary sum, not a catalogue coefficient range. The author's convolution identity is also algebraically correct: the local difference is \(K(\ell)-1=\ell(\ell-2)/(\ell+1)\), with support only on odd squarefree divisors.

## 5. Exact convex endpoint inequalities

Dropping the positive \(p\) from the denominator in \(L/s\) gives the strict upper bound in (14), because
\[
\frac{p^{r+1}}{(p+1)(p-1)^r}
=\left(1+\frac1{p^2-1}\right)
\left(\frac p{p-1}\right)^{r-1}.
\]
Subtracting \(1+(2r-3)/p\) from this exponential expression gives a convex function of real \(r\). A convex function lies below its endpoint chord, so strict negativity at \(r=4\) and \(r=p-1\) suffices.

At the first endpoint, \(x=1/(p-1)\le1/6\) gives \((1+x)^3-1\le4x\) and \((1+x)^3<2\). The final comparison with \(5/p\) is exactly \(p^2-6p-5>0\), valid for \(p\ge7\).

At the second endpoint, \((1+1/(p-1))^{p-2}<e<87/32<11/4\). The remaining comparison is exactly \(1-20/p-11/(p^2-1)>0\). Its value at 23 is \(121/1104\); both subtracted terms decrease thereafter. The exponential bound follows by summing terms through \(1/3!\) and bounding the remaining factorial ratios by a geometric series: \(8/3+5/96=87/32\). Thus the displayed endpoint bounds, the direction of the convexity step, and strictness throughout \([4,p-1]\) all check.

For \(p\ge2049=2\cdot1024+1\), the finite certificate gives
\(D_{1024}>(2r-3)/p>L/s-1\).
Multiplying by \(s>0\) proves the designated payment. Adding back the exact positive gap \(L/p^2\) then proves positivity of the actual source-plus-refinements block. These are distinct balances and both are valid.

There are infinitely many qualifying pairs: consecutive odd prime gaps cannot eventually all be two, while Bertrand's theorem places each consecutive pair inside \(p<q<2p\). Thus infinitely many have even gap at least four and arbitrarily large smaller prime. No twin-prime infinitude is assumed.

## 6. Independent full-cutoff check of the four degree-77 moments

The replay independently evaluates only the four prescribed partitions. It uses the closed prime-power Ramanujan formula at **all 21 primes through 77**, with exponent two at 7 and 11, rather than the author's reduced modulus and literal divisor sums. The source and all three donor weights match exactly. The respective donor ratios are \(49/144\), \(49/200\), and \(49/288\); the sum is \(1813/2400\).

The independent results are
\[
s_{7,4}+\sum_a w_{77}(\rho_a)-L_{7,4}
=\frac{447439}{3872332800}>0,
\quad
w_{77}(\lambda)+\sum_a w_{77}(\rho_a)
=\frac{550339}{3872332800}>0.
\]
Their difference is exactly \(L_{7,4}/49\), as required by the general correction formula. No full degree-77 coefficient or fourth-order enumeration was recomputed.

## 7. Negative dilation family and precise limit of approval

The already bound value \(h_{11}[\{7\}]=-1/12\) gives, for \(n=11\cdot7^k\) and \(a=7^k\), the one actual dilation summand \(-1/(96\cdot7^k)\). The assumption \(k\ge1\) ensures that 7 is forced. This is neither the complete prime-power correction nor the full coefficient, and the report says so.

The approved theorem gives one infinite family of positive actual blocks and pays one designated positive marker component. Other components of \(W_{r+1}\), other partitions, and the remaining terms of the semiprime identity remain uncontrolled. No full sign conclusion, positive interval, native verification, or novelty assertion is justified by this review. Frozen author sources and remote state were not changed.
