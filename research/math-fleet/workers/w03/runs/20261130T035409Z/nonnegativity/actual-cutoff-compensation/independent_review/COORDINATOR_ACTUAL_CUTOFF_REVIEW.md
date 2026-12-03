# Independent review: actual-cutoff disjoint prime-block compensation

Reviewer: `/root/coordinator_adapter`. Repository scope: `tharunekam/open-math-agents` only.

**Verdict: PASS, with no requested mathematical correction.** This review binds `ACTUAL_CUTOFF_COMPENSATION.md` SHA256 `1461be3667626b6bde4ce2f35264d6e588fc73899e9f3901ead0228bac044474` and manifest `77297afd963233ed8c7529fcb8f20dba1312b6775ca2c4fa7442b12ef9620367`. It covers the full degree-dependent identity, its signed bounds, the separate odd-modulus identity, and the accumulated dyadic budget. Any later addendum has a separate review scope.

## 1. Actual normalization and complete block decomposition

The target coefficient is correctly normalized as
\[
e_n=D_n^{-1}\sum_{d\mid M_n}[x^n]H_d/d,
\quad M_n=n\prod_{p\le n}p.
\]
Multiplying by \(M_nD_n=n\prod_{p\le n}(p+1)\) recovers the stated catalogue scale. The factor is positive. The normalizer for a modulus containing powers remains the product over its prime support, not the full divisor-weight sum.

In the logarithmic expansion, only even lengths occur and their logarithmic signs cancel. For an upper-half prime \(p\), a partition has at most one part divisible by \(p\), and that part can only be \(p\). If the part is absent, the new divisor branch multiplies the even product by one, so the numerator and normalizer both gain \(1+1/p\). If the part is present, the product multiplier is \(-(p-1)\), giving
\[
\frac{1-(p-1)/p}{1+1/p}=\frac1{p+1}.
\]
This calculation applies even when an individual product is zero; no Ramanujan value is divided out. Distinct upper-half primes have sum greater than the degree, so their affected blocks are disjoint. Every other new prime leaves a specified block unchanged.

## 2. Prime powers and the marked-one comparison

For \(v\ge2\), the Ramanujan factor at \(p^v\) is zero unless \(p^{v-1}\) divides the corresponding part. An even-length partition has at least two positive parts. If every part were divisible by an upper-half prime \(p\), their sum would be at least \(2p>n\). Thus the high-prime-power contribution vanishes separately on every partition. This justifies the restricted-block decomposition, rather than only cancellation in the total coefficient. It includes the \(p=n\) prime-target square and the small prime-two cases. All contributing small-prime powers are retained in \(K_n\), and removing only the vanishing high exponents does not change the prime-support normalizer.

Replacing the unique part \(p\) by a one is a genuine bijection with even-length marked-one partitions of \(N=n-p+1\). If the image has \(t\) ones, its cycle denominator satisfies \(z_\lambda=(p/t)z_\nu\). This accounts exactly for the marker \(m_1\); there is no extra multiplicity or missing factorial.

Since \(p\) is coprime to every divisor of \(K_n\), \(c_d(p)=\mu(d)=c_d(1)\), so the products agree. The one removes every nonsquarefree divisor in the comparison with the degree-\(N\) moment. All other parts have size at most \(n-p\le\lfloor n/2\rfloor\); consequently every prime that could divide a part is present in \(K_n\). Primes above every part cancel against their normalizers at even length. This proves equality with the full \(W_N\), including prime two. In the \(N=p>\lfloor n/2\rfloor\) endpoint, the parts are still smaller than \(p\), so the same reasoning applies. At \(N=1\), both partition sets are empty.

The old block is therefore \(W_N/p\), its actual block is \(W_N/[p(p+1)]\), and its change is \(-W_N/(p+1)\). Summing the unchanged remainder and the disjoint actual blocks proves the main identity. Positive marked sums pay their own losses with a positive surviving block; negative marked sums are attenuated but not assumed to disappear.

## 3. Independent small-edge arithmetic

These hand reductions test the normalization issues without rerunning a range computation.

- At \(n=2\), \(K_n=1\), the only even partition is \((1,1)\), and the core is \(1/2\). The prime-two block has \(N=1\) and is zero, giving \(e_2=1/2\).
- At \(n=3\), the core is empty. The \(p=2\) donor \((1,2)\) has old value \(1/2\), and multiplication by \(1/3\) gives \(1/6\). The \(p=3\), \(N=1\) block is zero. Thus the prime-two normalization and the irrelevant prime-target square both agree.
- At \(n=4\), \(K_n=8\). The retained \((1,1,1,1)\) contribution is \(1/24\). For \((2,2)\), the divisor numerator is \(1+1/2+4/4=5/2\); dividing by \(D(8)=3/2\) and the cycle denominator 8 gives \(5/24\). Hence \(\mathcal R_4=1/4\). The \(d=4\) term is essential: retaining the actual small-prime powers matters. Adding the \(p=3\) surviving block \(1/12\) gives \(e_4=1/3\).
- At \(n=5,p=3\), the old \((3,2)\) block at \(K_n=2\) is \(((1-1/2)/(3/2))/6=1/18\). It becomes \(1/72\), matching \(W_3=1/6\) divided by \(3\cdot4\). This explicitly checks the odd marked degree, where silently discarding prime two would give a wrong factor.

These values agree with the author's frozen result file. The eight manifest-bound files and the stated prime-power input Git blob were verified byte-for-byte. The author's fixed six-degree checker was inspected; its existing result was not regenerated or expanded in this review.

## 4. Signed bounds and quadratic component

Writing \(x^-=\max(0,-x)\), each block is at least \(-W_N^-/[p(p+1)]\). This proves the exact negative-part lower bound without any assumption on the complete marked sums. The map \(p\mapsto N=n-p+1\) is injective, \(N\le\lceil n/2\rceil\), and \(p(p+1)\ge(h+1)(h+2)\). Therefore the coarser bound is in the correct direction and has the stated endpoint ranges. The odd/even restrictions for \(n\ge4\) and \(n\ge5\) are correct; the unified formula separately includes the prime-two boundaries.

For the quadratic marker, the only partition is \((1,N-1)\), with the doubled-one case handled by its marker. At a prime dividing \(N-1\), the normalized moment factor is \(1/(p+1)\); at every other prime it is one. This gives exactly
\[
W_{2,N}=\frac1{(N-1)\prod_{p\mid N-1}(p+1)}.
\]
The \(N=2\) value is one because the marker two cancels \(2!\). This component's positivity is not promoted to positivity of the complete marker.

## 5. Odd-modulus and accumulated dyadic identities

For the degree \(2m\), the odd exponents in \(O_{2m}\) and \(O_m\) agree because \(v_q(2m)=v_q(m)\) for odd primes. The only new factors are the indicated odd upper-half primes. The corresponding \(N=2m-p+1\) is even. A ones-containing even-length partition of even total has prime-two local factor one: the number of odd parts is even. Nonsquarefree divisors are already removed by the one. Thus the odd-modulus marked moment is precisely the full \(W_N\), with no missing \(\alpha_N\) factor. The \(m=1\) sum is correctly empty.

Independently unrolling \(f_j=a_j-a_{j-1}/3+f_{j-1}/2\), \(f_0=a_0/3\), gives
\[
f_j=a_j+\frac13\sum_{k=1}^{j-1}2^{-(j-k)}a_k-\frac{a_0}{3\cdot2^j}.
\]
Substituting \(a_k=R_k+\beta_k\) and \(\beta_k\ge-N_k\), then multiplying by \(3\cdot2^j\), yields exactly the displayed bound (16): the endpoint coefficient is \(3\cdot2^j\), each interior coefficient is \(2^k\), and the base term is \(-a_0\). The \(j=1\) empty sums are correct. Every substituted coefficient is positive, so the inequality direction is preserved. The stated budget is sufficient and does permit negative individual marked sums, remainders, and quarter defects; it is not asserted to hold universally.

## 6. Remaining obstruction and verdict limits

The retained partition \((3,3,3,1^{r-3})\), even \(r\ge4\), has local prime-three moment \(-5/4\) and cycle denominator \(162(r-3)!\), giving \(-5/[648(r-3)!]\). Its part sizes are below the upper-half prime range. It therefore correctly prevents a termwise-positivity inference for the remainder, without claiming that the complete remainder is negative.

The packet proves a universal aggregate identity and conditional sufficient bounds at the actual degree-dependent cutoff. It does not prove the remainder bound, the odd-base signs, the all-index sign, or a Lean theorem. Those limits are stated accurately. No author source, remote state, workflow, or frozen result file was modified by this review.
