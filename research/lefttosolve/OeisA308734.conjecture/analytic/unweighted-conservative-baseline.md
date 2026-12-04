# A uniform unweighted conservative center at growing squarefree conductor

Ordinary mathematical progress for the exact Sun conjecture. The existing weighted center controls a mean of signed binary norm multiplicities. This note proves a separate lower bound for the mean of the **number of successful physical offsets**, even on non-reduced residual classes, with the same cubic-loglog cutoff. No lower-tail concentration or full conjecture is claimed.

## 1. Statement

Use the physical multiset of K offsets s=u9^b+v25^d of the preceding squarefree and two-base coset notes: each admissible shape has 1<=b<=B and 1<=d<=D, all offsets are <=X^eta for fixed 0<eta<1/2, and r-u-v is 1,2 or 5 modulo 8 in the fixed primitive phase r. Put

\[
 H(n)=\sum_s {\bf1}_{n-s\text{ is a sum of two integer squares}},\qquad
 W=8\prod_{3\le p\le y}p,\quad F_y=(1+y/B)(1+y/D).
\]

For any fixed 1<t<=2 write
\[
 \gamma_t=\frac{2^{t-1}-1}{t-1}.
\]
For y>=3, y<=min(B,D), W<=X^{1/5}, and X sufficiently large, every progression I_alpha={X<=n<2X:n=alpha mod W} in the primitive phase satisfies the uniform bound
\[
 \boxed{\frac1{|I_\alpha|}\sum_{n\in I_\alpha}H(n)
 \gg_t K(\log X)^{-\gamma_t}\exp(-168 F_y y^{1/3}).} \tag{1}
\]
The implied positive constant is independent of y, the progression, and the grid. The fixed offset-size parameter eta may affect the sufficiently large threshold. No complete exponent periods, primewise independence of exponents, or non-Wieferich condition is needed.

In particular, for B,D comparable to log X and any fixed 0<epsilon<1, choose t>1 sufficiently close to 1 that gamma_t<=log 2+epsilon/2, and y=(epsilon log log X/1344)^3. The conductor conditions hold eventually by the elementary primorial estimate in the earlier notes. Then (1) is at least a positive constant times
\[
 K(\log X)^{-\log 2-\epsilon}\asymp(\log X)^{2-\log 2-\epsilon}. \tag{2}
\]
The statistic H is bounded above by K and has exactly the same zero set as the weighted count T. Equation (2) is a uniform positive, growing lower-bound scale for its progression means, not for its individual values. Constants are asymptotic; no practical finite bridge or explicit numerical Shiu constant is supplied.

## 2. Non-coprime classes: extracting the right powers

Let f(m)=r_2(m)/4 for positive integers m, with r_2 signed and ordered. Jacobi's formula gives the nonnegative multiplicative function with prime-power values
\[
 f(2^e)=1,\quad f(p^e)=e+1\ (p=1\bmod4),\quad
 f(p^e)={\bf1}_{2\mid e}\ (p=3\bmod4).
\]
In particular its support is the binary norms. Fix a single actual offset s. Write a=alpha-s and P=W/8. Define the squarefree products
\[
 g_i=\prod_{\substack{p\mid P,\ p\mid a\\p=3\bmod4}}p,\qquad
 g_s=\prod_{\substack{p\mid P,\ p\mid a\\p=1\bmod4}}p,\qquad
 G=g_i^2g_s,\quad Q=P/(g_i g_s).
\]
The subscript s in g_s means split primes, not an exponent. Empty products equal 1. For any m=n-s on the progression with f(m)>0, necessarily G divides m: an inert prime dividing a forces even positive valuation at that prime. Put v=m/G. Then (G,Q)=1 and v is in the single reduced residue class beta=a G^{-1} mod Q. If Q=1 this means all integers. At split primes removed from the modulus, f(p^{e+1})<=2 f(p^e); at inert primes removal of p^2 leaves f unchanged. Consequently
\[
 f(m)\le 2^{\omega(g_s)} f(v).
\]
It is important to remove p^2 rather than p at inert primes. We may drop the remaining restrictions at the removed primes and modulo 8 for an upper bound on positive moments. The map m to v is injective; all such v are positive and at most Z=2X/G. Here G<=W^2<=X^{2/5}, Q<=X^{1/5}<=Z^{1/2}, and log Z is comparable to log X.

## 3. Fractional positive moment bound

Apply Shiu's Brun-Titchmarsh theorem for multiplicative functions in a reduced progression in its long-sum form:
\[
 \sum_{\substack{v\le Z\\v=\beta\bmod Q}} h(v)
 \ll \frac{Z}{\varphi(Q)\log Z}
       \exp\left(\sum_{\substack{p\le Z\\p\nmid Q}}\frac{h(p)}p\right).
\]
It applies for fixed beta_0 in (0,1), Q<=Z^{beta_0}, (beta,Q)=1, nonnegative multiplicative h, h(p^k)<=A^k, and h(v)<<_epsilon v^epsilon for every epsilon>0. Here h=f^t is multiplicative, h(p^k)<=(k+1)^t<=2^{tk}, and the usual divisor bound gives its subpower growth. Take beta_0=1/2; no unproved uniformity is invoked. Reference: P. Shiu, J. Reine Angew. Math. 313 (1980), 161-170, [DOI](https://doi.org/10.1515/crll.1980.313.161). The exact long-sum form and hypotheses were checked on printed page 591, Lemma 9, of Elliott and Kish, Harmonic Analysis on the Positive Rationals I (2016), [PDF](https://www.ms.u-tokyo.ac.jp/journal/jms230301.pdf#page=23).

For h=f^t, h(p)=2^t at split primes, 0 at inert primes, and 1 at 2. The fixed-modulus Mertens estimate sum_{p<=Z,p=1 mod 4} 1/p = (1/2)log log Z + O(1) follows from the classical prime number theorem in the two odd residue classes by partial summation. All prime factors of Q are <=y<=W<=Z. Preserve the excluded split primes rather than discarding their saving. Writing E for the uniform average over I_alpha and kappa=2^{t-1}-1>=0, the extraction and Shiu estimate give
\[
 \begin{aligned}
 E f(n-s)^t
 &\ll_t 2^{t\omega(g_s)}\frac{W}{G\varphi(Q)}
       (\log X)^\kappa
       \exp\left(-2^t\sum_{\substack{p\mid Q\\p=1\bmod4}}\frac1p\right)\\
 &\ll_t \frac{2^{t\omega(g_s)}}{g_i}(\log X)^\kappa
       \prod_{p\mid Q}(1-1/p)^{-1}
       \exp\left(-2^t\sum_{\substack{p\mid Q\\p=1\bmod4}}\frac1p\right).
 \end{aligned} \tag{3}
\]
Here |I_alpha|=X/W+O(1), so its normalization costs only an absolute factor. The identity W/(G phi(Q))=8 Q/(g_i phi(Q)) accounts for the inert-prime extraction cost; it is not g_i^{-2} after normalization. The constants in (3) are uniform in the changing modulus and in all residue classes under the stated restrictions.

## 4. Cancel the local split-prime multiplicity

The first-moment annulus calculation from exceptional-set-route.md gives, uniformly for this offset,
\[
 E f(n-s)=\frac{\pi}{4}\frac{N_W(a)}{W}(1+O(W/\sqrt X)).
\]
Indeed the area of the translated annulus is pi X and the relative lattice counting error is O(W/sqrt X), independently of the number of modular root pairs. The exact local count is
\[
 \frac{N_W(a)}W=
 \frac{2\,2^{\omega(g_s)}}{g_i}
 \prod_{p\mid g_s}(1-1/(2p))
 \prod_{\substack{p\mid Q\\p=1\bmod4}}(1-1/p)
 \prod_{\substack{p\mid Q\\p=3\bmod4}}(1+1/p). \tag{4}
\]
All factors are positive. At 8 the norm count is 16; at a zero split residue the count is 2p-1; at a zero inert residue the count is 1. The other odd-prime counts are p-1 and p+1 respectively.

For large X the relative error is less than 1/2, so E f>0. Hölder on the support of f yields
\[
 \Pr(f(n-s)>0)\ge
 \left(\frac{(E f(n-s))^t}{E f(n-s)^t}\right)^{1/(t-1)}. \tag{5}
\]
In the ratio, the split-prime factor 2^{t omega(g_s)} cancels exactly. The contribution of the unit primes of Q is bounded below by a positive constant depending only on t: for split p it is
\[
 (1-1/p)^{t+1}\exp(2^t/p),
\]
whose logarithm is at least (2^t-t-1)/p-O_t(1/p^2); for inert p it is
\[
 (1+1/p)^t(1-1/p),
\]
whose logarithm is at least (t-1)/p-O_t(1/p^2). Both first-order coefficients are nonnegative, since 2^t>=t+1 for t>=1. The sum of 1/p^2 is finite. Thus (3)-(5) prove the single-offset estimate
\[
 \Pr(f(n-s)>0)\gg_t
 \frac{(\log X)^{-\gamma_t}}{g_i}
 \prod_{p\mid g_s}(1-1/(2p))^{t/(t-1)}
 \gg_t (\log X)^{-\gamma_t}
 \exp\left(-\sum_{p\mid g_i}\log p
      -\frac{t}{t-1}\sum_{p\mid g_s}1/p\right). \tag{6}
\]
The second inequality uses -log(1-1/(2p))<=1/p for p>=2. This step is why a large number of split-prime factors of the original residual does not introduce a large power-of-log y loss in the aggregate. All averages in this argument are over n on a specified progression, not independent prime-local choices for the exponents.

## 5. Aggregate over the same physical grid

For one shape let H_p count its BD cells with p dividing alpha-u9^b-v25^d. The geometric mean of the positive exponential factors in (6) gives a lower bound for their arithmetic mean with exponent
\[
 -\sum_{\substack{p\le y\\p=3\bmod4}}\frac{H_p}{BD}\log p
 -\frac{t}{t-1}\sum_{\substack{p\le y\\p=1\bmod4}}\frac{H_p}{BDp}. \tag{7}
\]
The first sum is at most log 3 +168 F_y y^{1/3} by the two-base coset estimate (5) of order-coset-conservative-baseline.md; its log(p+1) weights dominate log p. This is an invocation of the earlier reviewed theorem, not a new run of that test.

The second sum is uniformly bounded before multiplication by t/(t-1). For every split p (including 5), fixing d leaves at most one b class modulo h_p=ord_p(9), so H_p/(BD)<=1/h_p+1/B. The divisibility p | 9^{h_p}-1 implies h_p>=log(p+1)/log 9. The series sum_p 1/(p log(p+1)) converges by the Chebyshev prime bound (dyadic intervals contribute O(1/k^2)). Also B>=y gives B^{-1} sum_{p<=y}1/p<=1. Thus the entire split-prime sum is absorbed into the constant depending on t. This does not use a coset bound at p=5, where the second base is nonunit.

Apply (7) to each actual shape separately and add, retaining multiplicities. Equations (6)-(7) prove (1). With the displayed cubic-loglog y we have F_y<=4 eventually, so 168 F_y y^{1/3}<=(epsilon/2)log log X. The limit gamma_t -> log 2 as t decreases to 1 proves (2).

## 6. What would close this route

The result is an unconditional progression-mean lower bound for **actual norm support**, not merely modular positivity of a residual, although it is still an average over target inputs. In particular it is legitimate to use a sufficiently small fixed positive multiple of the right side of (1) as a conservative center B_H(X), for which H is a bounded count and whose zero set is exactly the zero set of T. A sufficient next theorem would be, for an effective threshold and k of suitable size,
\[
 \sum_{\substack{X\le n<2X\\n=r\bmod8}}
       (1-H(n)/B_H(X))_+^{2k}<1.
\]
A single missing representation would contribute exactly 1 on the restricted grid. No such inequality has been proved. The fixed-mean omitted-prime obstruction remains relevant; the new smaller center avoids assuming concentration around the actual progression mean but does not establish it. The pointwise central-box route is unchanged. The exponent log 2 here is the limit of this fractional-moment method, not the expected optimal support-density exponent 1/2.

The adjacent script and output verify the non-coprime extraction, local factorization and finite support interpolation on ordinary binary norms; they are not a test of Shiu's theorem, of a new range of Sun inputs, or of the missing lower-deviation bound. A separate same-execution mathematical audit is archived. There was no independently staffed research-agent interface. No Lean declarations were changed or newly checked, no complete proof/disproof is claimed, and the full exact target remains IN_PROGRESS.
