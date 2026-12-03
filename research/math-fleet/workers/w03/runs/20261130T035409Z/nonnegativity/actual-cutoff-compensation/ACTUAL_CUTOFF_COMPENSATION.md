# Disjoint compensation for the actual upper-half prime additions

Research date: 2026-11-30 UTC. This is an ordinary mathematical result for the degree-dependent catalogue cutoff. It is not a Lean verification, a claim of novelty, or a proof of the complete sign conjecture. All earlier packets remain unchanged.

## 1. Result

For \(n\ge2\), let

\[
M_n=n\prod_{p\le n}p,\qquad D_n=\prod_{p\le n}(1+1/p),\qquad
e_n=\frac1{D_n}\sum_{d\mid M_n}\frac{[x^n]H_d(x)}d,
\]

where \(C_1=1-x\), \(C_d=\Phi_d\) for \(d>1\), and

\[
H_d(x)=\frac{C_d(x)+C_d(x)^{-1}}2-1
=\cosh(\log C_d(x))-1.
\]

These are the existing normalized quantities. The catalogue expression is \(n\prod_{p\le n}(p+1)e_n\), for every allowed prime \(q>n\), so its sign is the sign of \(e_n\).

Write

\[
h=\lfloor n/2\rfloor,\qquad
\mathcal P_n=\{p\text{ prime}:n/2<p\le n\},\qquad
K_n=\prod_{p\le h}p^{v_p(n)+1}.
\]

The denominator for a general modulus \(K\) is always
\(D(K)=\prod_{p\mid K}(1+1/p)\); it is not replaced by
\(\sum_{d\mid K}1/d\) when \(K\) has prime powers.

Let \(\mathcal R_n\) be the complete logarithmic-partition contribution at modulus \(K_n\) from even-length partitions of \(n\) having no part in \(\mathcal P_n\), with precisely that normalizer \(D(K_n)\). Thus it is a specified subset of partitions, not an assumption about their signs.

Use the reviewed complete single-one marker

\[
W_N=\sum_{\substack{\nu\vdash N\\\ell(\nu)\ {\rm even}}}
\frac{m_1(\nu)\mathcal M_N(\nu)}{z_\nu}
\quad(N\ge2),\qquad W_1=0.
\]

**Actual-cutoff compensation theorem.**

\[
\boxed{
e_n=\mathcal R_n+
\sum_{p\in\mathcal P_n}
\frac{W_{n-p+1}}{p(p+1)}.}
\tag{1}
\]

For each such \(p\), before adjoining the new primes, the complete block of partitions containing a part \(p\) has value \(W_{n-p+1}/p\). Adjoining \(p\) retains exactly the fraction \(1/(p+1)\) of that block. The blocks for distinct new primes are disjoint.

Consequently every negative marked correction is paid from its own positive block: if \(W_{n-p+1}>0\), the loss \(W_{n-p+1}/(p+1)\) is smaller than the available block \(W_{n-p+1}/p\). If \(W_{n-p+1}\le0\), adjoining \(p\) gives a nonnegative correction and reduces the magnitude of that negative block. This statement requires no universal sign hypothesis on \(W_N\).

The remaining question is the sign and size of \(\mathcal R_n\), together with any negative marked blocks. Sections 5 and 6 give explicit sufficient bounds that permit negative marked sums and negative individual dyadic defects.

## 2. Exact local scaling of the disjoint blocks

Recall the Ramanujan formula

\[
c_d(k)=\sum_{a\mid(d,k)}a\mu(d/a),\qquad
\log C_d(x)=-\sum_{k\ge1}\frac{c_d(k)}k x^k.
\]

For a partition \(\lambda\) of even length \(r\ge2\), put

\[
z_\lambda=\prod_k k^{m_k(\lambda)}m_k(\lambda)!,
\qquad
\mathcal M_K(\lambda)
=\frac1{D(K)}\sum_{d\mid K}\frac1d\prod_{a\in\lambda}c_d(a).
\]

Its normalized contribution at modulus \(K\) is
\(\mathcal M_K(\lambda)/z_\lambda\). The sign from the logarithm disappears because \(r\) is even.

Suppose \(p\nmid K\), \(p\) is prime, and \(n<2p\). The Ramanujan formula, or its multiplicativity for coprime indices, gives

\[
c_{pd}(a)=
\begin{cases}
(p-1)c_d(a),&p\mid a,\\
-c_d(a),&p\nmid a
\end{cases}
\quad(d\mid K).
\tag{2}
\]

Among positive parts of a partition of \(n\), the only possible multiple of \(p\) is the part \(p\) itself. It can occur at most once.

If \(\lambda\) has no part \(p\), its \(pd\)-product in (2) is \((-1)^r=1\) times its \(d\)-product. Adding the \(pd\) divisor branch multiplies the numerator by \(1+1/p\), exactly the normalizer change. Hence

\[
\mathcal M_{pK}(\lambda)=\mathcal M_K(\lambda)
\quad(p\notin\lambda).
\tag{3}
\]

If \(\lambda\) contains the part \(p\), its \(pd\)-product is
\((p-1)(-1)^{r-1}=-(p-1)\) times its \(d\)-product. Therefore

\[
\boxed{
\mathcal M_{pK}(\lambda)
=\frac{1-(p-1)/p}{1+1/p}\mathcal M_K(\lambda)
=\frac1{p+1}\mathcal M_K(\lambda).}
\tag{4}
\]

This also covers zero products from nonsquarefree \(d\); no division by a Ramanujan value occurs.

For distinct \(p,q\in\mathcal P_n\), one has \(p+q>n\). Thus a partition belongs to at most one of the new-prime-part blocks. Adjoining any other new prime leaves that block unchanged by (3). The local rescalings therefore compose without overlap or repeated use of a donor block.

## 3. Why this uses the actual prime-power cutoff

The only high-prime exponents not yet covered by (3)--(4) are exponents \(v\ge2\). For \(p\nmid d\), the existing prime-power identity is

\[
C_{p^v d}(x)=C_{pd}(x^{p^{v-1}}),\qquad
H_{p^v d}(x)=H_{pd}(x^{p^{v-1}}).
\tag{5}
\]

Every \(H_d\) has zero constant and linear coefficients. Consequently \(H_{p^v d}\) has no nonzero term below degree \(2p^{v-1}\). If \(p\in\mathcal P_n\) and \(v\ge2\), then \(2p^{v-1}\ge2p>n\), so its degree-\(n\) contribution is zero.

This includes the exceptional-looking case \(p=n\) when \(n\) itself is prime: \(M_n\) contains \(p^2\), but that extra exponent contributes zero in degree \(n=p\). It also includes the \(p=2\) boundary at \(n=2,3\).

The same vanishing holds separately for every even-length partition, which is needed when retaining a specified block. Indeed, the Ramanujan divisor formula gives \(c_{p^v}(a)=0\) unless \(p^{v-1}\mid a\), and \(c_{p^vd}(a)=c_{p^v}(a)c_d(a)\) when \(p\nmid d\). An even-length partition here has at least two parts and total less than \(2p\), so not all of its parts can be divisible by \(p\). Its product therefore vanishes for every \(v\ge2\).

Thus, at the degree under consideration, \(M_n\) can be replaced by

\[
K_n\prod_{p\in\mathcal P_n}p
\]

without changing the coefficient numerator. Its prime support and hence its normalizer are unchanged. Formula (5) is exactly the prime-power substitution used in the w10 reduction; there is no deletion of contributing exponents among the small primes in \(K_n\).

The no-new-prime-part block is unchanged by every new-prime addition, by (3). Therefore the \(\mathcal R_n\) defined over \(K_n\) is also the same literal partition block in the actual \(M_n\) model.

## 4. Replacing the large prime by a marked one

Fix \(p\in\mathcal P_n\), and set \(N=n-p+1\). Every divisor \(d\mid K_n\) is coprime to \(p\), so

\[
c_d(p)=\mu(d)=c_d(1).
\tag{6}
\]

Replace the unique part \(p\) in \(\lambda\) by a one, obtaining a partition \(\nu\) of \(N\) with the same even length. Conversely, a partition of \(N\) of even length containing a one has no part \(p\): its other parts sum to \(N-1=n-p<p\). Replacing one of its ones by \(p\) determines the unique inverse partition.

If \(t=m_1(\nu)\ge1\), the cycle denominators satisfy

\[
z_\lambda=\frac p t z_\nu.
\tag{7}
\]

This is the reason for the multiplicity marker \(m_1\), rather than an unweighted ones-present sum.

It remains to compare the moment of \(\nu\) at \(K_n\) with its actual moment at degree \(N\). Its one gives a factor \(c_d(1)=\mu(d)\), eliminating every nonsquarefree divisor. Thus all remaining prime-power exponents may be reduced to one. Every part other than the distinguished one is at most \(n-p\le h\), so \(K_n\) contains every prime that can divide a part. Adding or deleting a prime greater than every part multiplies its even-length Ramanujan product by one and its divisor-weight sum by \(1+1/q\); the same factor appears in the normalizer. The moments are therefore identical:

\[
\mathcal M_{K_n}(\nu)=\mathcal M_N(\nu).
\tag{8}
\]

This comparison uses the full prime normalization, including prime two. There is no missing factor \(\alpha_N\). In the odd-degree endpoint \(n=2p-1\), it is possible that \(N=p>h\), but all parts of \(\nu\) are still less than \(p\); that extra prime is harmless by the same argument.

Equations (6)--(8), summed over \(\nu\), prove the exact smaller-cutoff block value

\[
\boxed{
\sum_{\substack{\lambda\vdash n,\ \ell(\lambda)\ {\rm even}\\p\in\lambda}}
\frac{\mathcal M_{K_n}(\lambda)}{z_\lambda}
=\frac{W_N}{p}.}
\tag{9}
\]

When \(N=1\), both sides are zero: no even-length partition survives. Applying the factor \(1/(p+1)\) from (4) and summing the disjoint blocks proves (1).

The loss obtained by subtracting (9) from the actual block is

\[
\frac{W_N}{p(p+1)}-\frac{W_N}{p}
=-\frac{W_N}{p+1}.
\tag{10}
\]

This agrees with the reviewed signed prime-extension identity. Equation (9) identifies the distinct donor block that was not explicit in that coefficient identity.

## 5. Unconditional negative-part bounds

For a real number \(x\), write \(x^-=\max(0,-x)\). Define

\[
\mathcal N_n=
\sum_{p\in\mathcal P_n}\frac{W_{n-p+1}^-}{p(p+1)}.
\]

Equation (1) gives the unconditional lower bound

\[
\boxed{e_n\ge\mathcal R_n-\mathcal N_n.}
\tag{11}
\]

The indices \(N=n-p+1\) are distinct and satisfy
\(1\le N\le\lceil n/2\rceil\). Also
\(p(p+1)\ge(h+1)(h+2)\), where \(h=\lfloor n/2\rfloor\). Since \(W_1=0\),

\[
\boxed{
\mathcal N_n\le
\frac{\displaystyle\sum_{2\le N\le\lceil n/2\rceil}W_N^-}
{(h+1)(h+2)}.}
\tag{12}
\]

The exact prime-indexed bound in (11) is stronger than the coarse bound (12). At even \(n\ge4\), only even \(N\le n/2\) occur; at odd \(n\ge5\), only odd \(N\le(n+1)/2\) occur. The unified formula retains the small \(p=2\) endpoints without a parity exception.

Thus either of the following is a precise sufficient inequality at the actual degree:

\[
\mathcal R_n\ge\mathcal N_n,
\quad\text{or more strongly}\quad
\mathcal R_n\ge
\frac{\sum_{2\le N\le\lceil n/2\rceil}W_N^-}{(h+1)(h+2)}.
\tag{13}
\]

Neither inequality is asserted here. They require only the negative parts of the complete smaller marked sums. Positive marked sums require no further reserve, because their prime-addition losses have already been paid by their own disjoint blocks.

The compensation also holds separately at every even cycle count \(r\): replace \(W_N\) by \(W_{r,N}\) in (9)--(10). For example, the unconditional positive quadratic component is

\[
W_{2,N}=
\frac1{(N-1)\prod_{q\mid N-1}(q+1)}>0
\quad(N\ge2),
\tag{14}
\]

with an empty product at \(N=2\). It gives an explicit positive surviving block \(W_{2,N}/[p(p+1)]\). At \(N=2\), the marker \(2\) cancels the denominator \(2!\); thus (14) still gives one. No sign of the sum of higher-cycle components is inferred.

## 6. A dyadic accumulated criterion allowing negative defects

For the odd-divisor sequence in the reviewed two-adic transfer, write

\[
O_m=\operatorname{oddpart}(m)\prod_{\substack{3\le q\le m\\q\ {\rm prime}}}q,
\qquad
A_m=\frac1{D(O_m)}\sum_{d\mid O_m}\frac{[x^m]H_d(x)}d.
\]

At the chain boundary, use the existing convention \(e_1=A_1=0\), since every \(H_d\) has zero linear coefficient.

For the target degree \(2m\), retain only odd upper-half primes \(m<p\le2m\). Define \(\mathcal R_m^{\rm odd}\) to be the no-such-prime-part block at the common modulus \(O_m\). The same proof gives

\[
\boxed{
A_{2m}=\mathcal R_m^{\rm odd}
+\sum_{\substack{m<p\le2m\\p\ {\rm odd\ prime}}}
\frac{W_{2m-p+1}}{p(p+1)}.}
\tag{15}
\]

Here \(N=2m-p+1\) is even. A ones-containing even partition of this degree has normalized local prime-two factor \(\alpha_N=1\), so the odd-modulus marked sum agrees exactly with the full \(W_N\). Also \(v_q(2m)=v_q(m)\) for every odd prime \(q\), making \(O_m\) precisely the required smaller common modulus. At \(m=1\), the prime sum is empty.

Fix an odd positive base \(u\), and set \(a_0=A_u\). For \(j\ge1\), put

\[
m_j=2^{j-1}u,\qquad
R_j=\mathcal R_{m_j}^{\rm odd},\qquad
\beta_j=\sum_{\substack{m_j<p\le2m_j\\p\ {\rm odd\ prime}}}
\frac{W_{2m_j-p+1}}{p(p+1)},\qquad
N_j=\sum_{\substack{m_j<p\le2m_j\\p\ {\rm odd\ prime}}}
\frac{W_{2m_j-p+1}^-}{p(p+1)}.
\]

Then \(A_{2^j u}=R_j+\beta_j\) and \(\beta_j\ge-N_j\). The existing exact two-adic chain identity is

\[
e_{2^j u}=A_{2^j u}
+\frac13\sum_{k=1}^{j-1}2^{-(j-k)}A_{2^k u}
-\frac{A_u}{3\cdot2^j}.
\]

Substitution yields the unconditional accumulated lower bound

\[
\boxed{
\begin{aligned}
3\cdot2^j e_{2^j u}\ \ge\;&
3\cdot2^j R_j+\sum_{k=1}^{j-1}2^kR_k-a_0\\
&-3\cdot2^jN_j-\sum_{k=1}^{j-1}2^kN_k .
\end{aligned}}
\tag{16}
\]

All sums are empty when \(j=1\). In particular, the explicitly stated sufficient budget

\[
\boxed{
3\cdot2^j R_j+\sum_{k=1}^{j-1}2^kR_k
\ge a_0+3\cdot2^jN_j+\sum_{k=1}^{j-1}2^kN_k}
\tag{17}
\]

implies nonnegativity at that endpoint. It permits negative individual \(R_k\), negative marked sums, and negative individual quarter-dilation defects \(A_{2m}-A_m/4\); only the displayed accumulated balance is required.

The odd-base condition remains \(e_u=A_u/3\ge0\). To use (17) as an all-index proof, one would still have to establish that base condition and the budget for every chain endpoint. They are specified remaining inequalities, not conclusions of the present theorem.

## 7. What was removed, and what remains difficult

The theorem resolves an accounting issue in the actual cutoff: the apparently large losses \(W_N/(p+1)\) are not demands on an unspecified reserve. They come from distinct blocks of size \(W_N/p\), and each actual surviving block is attenuated by the additional factor \(1/(p+1)\).

The remainder is structurally smaller because it excludes every upper-half prime part. It is not reduced to an already-proved positive family. It retains all partitions with parts at most \(\lfloor n/2\rfloor\), as well as larger composite parts. The original local sign difficulties remain inside it. For example, the already-known negative local factor at three occurrences of a part divisible by three gives, for every even \(r\ge4\), the partition

\[
\lambda=(3,3,3,1^{r-3}),\qquad n=r+6,
\]

which belongs to the remainder and has full contribution

\[
-\frac5{648(r-3)!}<0.
\]

This observation is used only to rule out a termwise-positivity inference; it is not presented as a new counterexample to an aggregate.

Similarly, positivity of the entire smaller-cutoff coefficient alone does not imply positivity after discounting some of its positive blocks. Abstractly, a remainder \(-1\) and a donor block \(2\) have positive total \(1\), but scaling that donor by \(1/4\) makes the total \(-1/2\). These numbers are not asserted to be cyclotomic values; they demonstrate exactly why the new disjoint accounting must still be combined with a bound on the remainder.

Equations (13) and (17) isolate that remaining task and allow aggregate compensation across scales. No arbitrary-fixed-modulus sign theorem is used: the modulus exponents, cutoff, and degree are linked throughout Sections 1--6.

## 8. Sources, reproducibility, and evidence boundaries

The source inputs are the same project's reviewed prime-extension, marked-one, and two-adic packets. Exact snapshots are stored in the inputs directory and bound by the manifest.

- The [prime-extension identity](inputs/PRIME_EXTENSION_IDENTITY.md), SHA256 c8af3001f034d4c960841123b075f5db3d3aa7b26bf5057dacc7ccca7fca8022, supplies the already-known correction and signed cutoff stabilization.
- The revised [marked-one bridge](inputs/MARKED_ONE_BRIDGE.md), SHA256 32213c4e5268f90a47df09530f72c9ee91d2c7259b0c75fc04a6f7e2b0f1ac7c, supplies the full marker normalization and its odd-prime comparison.
- The exact [two-adic transfer](https://github.com/tharunekam/open-math-agents/blob/9ce33c73cbe0b4175331ca7e02b642dc1fcd199f/research/math-fleet/workers/w10/runs/20261130T040152Z/cross-order-research/TWO_ADIC_TRANSFER.md), SHA256 da9f1869feee60abe3aa4a22857693c4e90f299932d7cbc3c6e63552f06ab624, supplies the chain identity in Section 6. The previously extracted sharp-dyadic criterion is retained as an input, not reproved as a new result.
- The [prime-power reduction](https://github.com/tharunekam/open-math-agents/blob/96c1569854090874e2fe296785bb217dbc508f45/research/math-fleet/workers/w10/runs/20261130T040152Z/prime-power-sign-reduction/PRIME_POWER_REDUCTION.md), Git blob a8488c1f7368f445ae8786fca6dc0e11b81f21ef, supplies (5), the exact prime-power normalization, and the actual modulus compatibility.

The self-contained standard-library script verify_cutoff_compensation.py checks only the fixed degrees 2, 3, 4, 5, 8, and 10. They exercise the \(p=2\) boundary, a prime target with an extra prime power, odd-degree normalization, two disjoint donor blocks, the dyadic endpoint, and a known negative partition retained in the core. It computes Ramanujan sums directly from their finite divisor definition, separately reconstructs the cyclotomic pair coefficient by truncated Möbius products, and verifies the block identities. This is not an expanding coefficient search or a proof by finite testing.

The result file records every fixture and its exact rational values. The universal result rests on the block and normalization proofs above. No Lean execution, remote write, full-target acceptance, or historical-status claim is made.
