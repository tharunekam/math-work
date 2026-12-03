# Independent review of the complete degree-106 stress case

Reviewer: /root/integrality_review. Date: 2026-11-30 UTC.

**Verdict: PASS within the stated scope.** The full coefficient, conditional prime-power accounting, odd-divisor quarter defect, catalogue scaling, and reconciliation with the existing negative fourth-order component use the same normalization. No mathematical or source-binding correction is requested.

This review independently checks the proof and all scalar accounting. It does not repeat the full degree-53/106 coefficient reconstruction or the fourth-order partition enumeration. The root agent supplied a separate independent integer-core replay, read and hash-bound below.

## 1. Exact reviewed artifacts

| Artifact | SHA256 |
| --- | --- |
| FULL_COEFFICIENT_106.md | c455ff586254baf36a2ca8d9b5c7f7cb2f655d5463988a76f28138d39f28310d |
| verify_full_coefficient_106.py | 14416babc759998694a6bbb99d1858feb0c041099e3226cbc1806d22e56a2fcc |
| FULL_COEFFICIENT_106_RESULT.json | 76c734a11a5bd82dfcbc4f1d2dd33a747efc207af85d7fcfee274113dcaa9814 |
| MANIFEST.json | f74a5775ceaa55f4b97fac515d323e622df9500a630684cb6f37ee84de546771 |

The accompanying independent scalar checker verifies every file hash, size, and supplied Git blob in the author manifest, plus all six input hashes. It does not import or execute the author's engine.

The existing fourth-order JSON was also fetched independently through the same-repository connector at commit 4b975a949271ed3f354c75fb25891e224b587d54. Its Git blob b9619a930f3a03da8df0fda9ae858e2fba89f699 exactly matches the locally bound input. The source's companion mathematical report, Git blob 41f40141780d13961dc7c7efc517eddb2947c327, was read to check the normalization.

## 2. Normalization and all degree-relevant primes

The source uses

\[
H_d=(C_d+C_d^{-1})/2-1,\qquad
e_n=D_n^{-1}\sum_{d\mid M_n}[x^n]H_d/d,
\]

with \(M_n=n\prod_{p\le n}p\) and \(D_n=\prod_{p\le n}(1+1/p)\). The factor \(1/2\) is already inside \(H_d\). At \(n=53,106\), the constant subtraction makes no difference. The convention \(C_1=1-x\) agrees with the checked catalogue bridge in these degrees.

Multiplication by \(M_nD_n=n\prod_{p\le n}(p+1)\) gives the catalogue value. There is no additional factor two, cyclotomic sign, or divisor normalizer to insert.

An independent sieve and integer products verify all 27 primes through 106, ending in 97, 101, 103; 107 is outside the cutoff. They also verify the 16 primes through 53, both primorials, \(M_n\), \(D_n\), the odd-prime normalizers, and both integer scales. The powers in \(M_{106}\) are exactly two at 2 and 53 and one elsewhere. In \(M_{53}\), only 53 is squared.

The scale at 106 is

\[
106\prod_{p\le106}(p+1)
=13122923726911507254689257412493941145600000.
\]

The scalar checker verifies exactly that the displayed \(e_{106}\), multiplied by this scale, gives

\[
b(106,q)=478631552188126630534789579763708067840000
\]

for every allowed prime \(q>106\). It likewise verifies
\(b(53,q)=372961927410354487296\).

## 3. The completed squarefree engine retains every prime

For squarefree \(d\), the two channels are \(R_d=C_d^{\mu(d)}\) and \(F_d=R_d^{-1}\). Their half-sum is the same as \((C_d+C_d^{-1})/2\), so changing channel orientation does not change \(H_d\).

The reviewed factorization conditions on small-prime choices. If every two distinct large primes have product greater than the target degree, the only surviving large-prime divisor factors are the individual substitutions. Averaging them gives exactly

\[
\frac{p+F_b(x^p)}{p+1}
\quad\text{and}\quad
\frac{p+R_b(x^p)}{p+1},
\]

in the two channels. Products between substitutions are retained; the truncation drops divisors involving products of large primes, not cross terms whose degrees add below the target.

I read both the frozen engine and its use here. Multiplication by \(1-x^a\) proceeds downwards in degree, and division by \(1-x^a\) proceeds upwards, so the integer arrays implement the required factors. The sparse product retains every permitted coefficient through the requested degree. Small-core weights are products of omitted primes; the common denominator is exactly \(\prod(p+1)\).

The four thresholds satisfy the stated condition:

| Degree | Threshold | Small cores | Least pair of large primes |
| ---: | ---: | ---: | --- |
| 106 | 10 | 16 | \(11\cdot13>106\) |
| 106 | 13 | 64 | \(17\cdot19>106\) |
| 53 | 7 | 16 | \(11\cdot13>53\) |
| 53 | 11 | 32 | \(13\cdot17>53\) |

Forced small primes are present in every core and removed from the random-choice denominator. A forced large prime has its substituted factor without the unselected \(p\) term or the \(p+1\) denominator. A forced prime above the lower coefficient degree is inert for that coefficient, but its probability factor remains in the outer prime-power formula. These distinctions are implemented correctly.

## 4. All conditional prime-power terms

The source's simultaneous formula follows from the bijection

\[
d=a\,r,\qquad a=d/\operatorname{rad}(d),\qquad
r=\operatorname{rad}(d).
\]

For \(d\mid n\prod_{p\le n}p\), the contributing pairs satisfy
\(a\mid n\), \(r\mid\prod_{p\le n}p\), and
\(\operatorname{rad}(a)\mid r\). Conversely these conditions give exactly one permitted \(d\). The substitution \(C_d(x)=C_r(x^a)\) and the independent prime-inclusion probabilities therefore give

\[
e_n=\sum_{a\mid n}
\frac{h_{n/a}[\operatorname{rad}(a)]}
{a\prod_{p\mid a}(p+1)}.
\]

At 106, the complete list of dilations is \(1,2,53,106\). There are no omitted mixed terms.

The conditional values can be derived without a full coefficient computation:

- At degree 53, let \(g\) be the squarefree mean excluding prime two. The exact identity \(C_{2d}(x)=C_d(-x)\), including \(d=1\), makes the forced-two mean \(-g\). Averaging the probabilities \(2/3\) and \(1/3\) gives \(h_{53}=g/3\), hence \(h_{53}[\{2\}]=-3h_{53}\).
- At degree two, forcing 53 is inert. The complete squarefree mean is \(1/2\): both \(H_1\) and \(H_2\) have coefficient \(1/2\) there. The factor \(1/[53(53+1)]\) must nevertheless be retained.
- Every \(H_d\) has zero linear coefficient, including under any forcing. Thus the degree-one terms at dilations 53 for the base index, and 106 for the target, vanish.

It follows exactly that \(e_{53}=h_{53}\) and

\[
e_{106}
=h_{106}+\frac{-3h_{53}}6+\frac{1/2}{53\cdot54}+0
=h_{106}-\frac12e_{53}+\frac1{5724}.
\]

The scalar checker independently verifies all four prefactors, contributions, and the resulting negative correction

\[
e_{106}-h_{106}=-\frac{92260518401}{3858836889600}.
\]

No positivity of conditional or prime-power terms has been assumed.

## 5. The odd-divisor averages and quarter defect

At odd degree 53, the preceding prime-two calculation gives the odd squarefree mean \(3h_{53}\). The additional 53-power contribution is a zero linear coefficient, so

\[
A_{53}=3e_{53}=\frac{1753484317}{12134707200}.
\]

At even degree 106, \(H_{2d}(x)=H_d(-x)\) has the same coefficient as \(H_d(x)\). Hence averaging prime two leaves the squarefree mean unchanged. The odd modulus still has the extra power of 53, with contribution \(1/5724\). Consequently

\[
A_{106}=h_{106}+\frac1{5724}=e_{106}+\frac12e_{53}.
\]

These are the actual degree-dependent odd moduli \(O_{53}\) and \(O_{106}\); their prime cutoffs are not interchanged. In the verifier, the separate odd-prime averaging function excludes two from both the prime list and the denominator.

The quarter defect is therefore

\[
A_{106}-\frac14A_{53}
=e_{106}-\frac14e_{53}
=\frac{96355459405732115443}{3943961226108429926400}>0.
\]

This also agrees with the existing dyadic transfer at the odd base 53. The conclusion is confined to this one step.

## 6. The negative fourth-order component has exactly the same scale

The primary w10 report defines

\[
E_{4,n}=\frac1{24}
\sum_{k_1+\cdots+k_4=n}
\frac{J_4(k_1,k_2,k_3,k_4)}{k_1k_2k_3k_4}
=\sum_{\ell(\lambda)=4}\frac{J_4(\lambda)}{z_\lambda},
\]

where \(J_4=D_n^{-1}\sum_{d\mid M_n}\prod_i c_d(k_i)/d\). This is exactly \(Q_{4,n}\) in the frozen logarithmic reduction. The \(1/24\) is absorbed by the partition denominator, and the normalizer \(D_n\) has already been applied.

The fetched primary JSON and the prior root review contain the same negative rational \(Q_{4,106}\), degree 106, and count 8,505. My scalar checker verifies those bindings and the subtraction

\[
\sum_{\substack{r\ {\rm even}\\r\ne4}}Q_{r,106}=e_{106}-Q_{4,106}.
\]

The resulting fraction matches the source exactly and is greater than \(-Q_{4,106}>0\). This establishes total compensation at this endpoint. It does not assign a sign to any individual order among the remaining components.

## 7. Separate arithmetic replay and review limits

The root agent's independent integer-core replay is stored in
[ROOT_FULL_106_REPLAY.json](ROOT_FULL_106_REPLAY.json), SHA256
93b2b4d4d4da11f21ce9db53345ddf2e346b62cffc69a8a58eb669f727e99973.
I read that receipt and verified its hash. It uses a separate integer engine, SHA256 323e4b85c6c711f1fd0babc0358a0e1fe5ec8eec6a98deeb6c8445c8fdca7341, and different core thresholds 11 at degree 106 and 5 at degree 53. It reports exact agreement on all eleven scalar claims, including the two complete means, conditional terms, odd averages, quarter defect, Q4 remainder, and integer scalings.

That replay is distinct evidence supplied by the root reviewer; this review does not claim to have executed it. My own checks are recorded in
[INTEGRALITY_106_SCALAR_ACCOUNTING_RESULT.json](INTEGRALITY_106_SCALAR_ACCOUNTING_RESULT.json). They use a separate prime sieve and rational arithmetic, verify the nine bound source/input files, and recompute all scalar reductions from the two squarefree means. They do not execute either full-coefficient engine or enumerate the fourth-order partitions.

All frozen author files and degree-77 files remain unchanged. No additional degree range, remote mutation, Lean result, or universal nonnegativity statement is claimed. The exact positive conclusion is the complete catalogue coefficient at 106, its necessary base 53, and their stated quarter defect.
