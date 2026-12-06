# A logarithmic Euler-prefix cutoff strictly beyond two

There is an absolute \(\epsilon_0>0\) such that, for each fixed \(C>0\), the number of squarefree \(m\) with \(P^+(m)\le P\) and \(R_m=\varphi(m)/m\) in *any* interval of length \(C/H\) is bounded independently of the interval, \(H\), and \(P\), provided
\[
                     P\le(2+\epsilon_0)\log H .
\]
One possible asymptotic constant is \(\epsilon_0=10^{-12}\). This improves the pairwise weighted-distance argument by retaining an actual common divisor of the totient numerators. The implied bounds and the point at which they apply can be very large.

## A sieve for shifted prime factors

Fix \(\beta=1/100,\ \alpha=10^{-10}\), and a set \(F\) of primes in \([P^\alpha,P^\beta]\). Uniformly in \(F\),
\[
 \#\{p\le P:p\ {\rm prime},\ r\nmid p-1\ {\rm for\ all}\ r\in F\}
 \ \le\ (4/\beta)\frac P{\log P}\exp\!\left(-\sum_{r\in F}1/r\right)
           +o(P/\log P).                                                  \tag{1}
\]
Here is the Selberg upper bound in the required form. Sieve the integers \(1,\ldots,\lfloor P\rfloor\) by forbidding residue 0 at every prime \(r\le Y=P^\beta\) and also residue 1 when \(r\in F\). Let \(\rho_r\in\{1,2\}\) count forbidden classes and \(h(r)=\rho_r/r<1\), extending \(h\) multiplicatively to squarefree numbers. All counted primes above \(Y\) survive. For \(z=P^{1/10}\), let \(\mathcal D\) consist of squarefree \(d\le z\) supported on the sieving primes. The indicator that an integer falls into a forbidden class for every \(r\mid d\) has sum \(Ph(d)+O(\prod_{r\mid d}\rho_r)\), by CRT.

For real weights \(\lambda_d\) with \(\lambda_1=1\), majorize the survivor indicator by the square of the corresponding weighted sum of those indicators. Its main quadratic form divided by \(P\) is
\[
 \sum_{d,e\in\mathcal D}\lambda_d\lambda_e h([d,e])
 = \sum_{r\in\mathcal D}g(r)^{-1}
          \left(\sum_{r\mid d,\ d\in\mathcal D}\lambda_d h(d)\right)^2,
 \qquad g(p)=h(p)/(1-h(p)),
\]
with \(g\) multiplicative. The identity follows from \(1/h((d,e))=\sum_{r\mid(d,e)}1/g(r)\). Choose the inner sums to be \(\mu(r)g(r)/G\) with \(G=\sum_{r\in\mathcal D}g(r)\). Inversion gives \(\lambda_1=1,\ |\lambda_d|\le1/h(d)\le d\), and main term \(P/G\). The total error is \(O(z^6)\), even using \(\prod_{r\mid[d,e]}\rho_r\le [d,e]\).

In the unrestricted product \(\prod_{r\le Y}(1+g(r))\), the independent inclusion probabilities for individual prime factors are \(h(r)\). The expected logarithm of the product chosen is at most \(2\sum_{r\le Y}(\log r)/r=(2+o(1))\log Y\). By Markov more than half the weight has product at most \(z\). Thus \(G\ge\frac12\prod_{r\le Y}(1-h(r))^{-1}\). Mertens' product formula, \(1-(r-1)^{-1}\le\exp(-1/r)\) on \(F\), and the negligible \(Y+z^6\) error give (1). This is the classical Selberg quadratic majorant; compare [K. Kedlaya, Notes on analytic number theory, §13](https://kskedlaya.org/ant/chap-selberg.html).

## Common divisor for two dense prime sets

Let \(A,B\) be disjoint prime subsets of \([2,P]\), each of cardinality at least \(\tfrac18P/\log P\), and put \(T(A)=\prod_{p\in A}(p-1)\). For all sufficiently large \(P\),
\[
                         \log\gcd(T(A),T(B))>10^{-12}P.                  \tag{2}
\]
For each prime \(r\) in \([P^\alpha,P^\beta]\) count, on each side, its multiples among the \(p-1\). Assign \(r\) to the side with the bigger count, breaking ties arbitrarily. Delete any prime \(p\) with \(p-1\) divisible by an \(r\) assigned to the opposite side. Across both sides the number of deletions is at most the sum over \(r\) of the two counts' minimum, hence at most \(\log\gcd(T(A),T(B))/(\alpha\log P)\). If (2) failed, each side would retain at least \((1/8-0.01)P/\log P\) primes.

One of the sides avoids a forbidden set \(F\) of reciprocal-prime sum at least \(\tfrac12\log(\beta/\alpha)+o(1)\), by Mertens. Its retained count by (1) is at most \((400\sqrt{\alpha/\beta}+o(1))P/\log P=(0.04+o(1))P/\log P\), a contradiction. No unproved distribution hypothesis for divisors of shifted primes is used.

## Separation and the weighted Plotkin bound

For two distinct squarefree supports \(m,m'\), write \(m=ga,\ m'=gb\), where \(g=\gcd(m,m')\). Their ratio difference is
\[
 |R_m-R_{m'}|=R_g\frac{|b\varphi(a)-a\varphi(b)|}{ab}
 \ \ge\ R_g\,\frac{\gcd(\varphi(a),\varphi(b))}{ab}.
\]
The numerator is nonzero: the largest prime in the symmetric difference divides exactly one of the two cross products, since all the other relevant primes are smaller and none of their decremented factors contains it. Also \(R_g\ge\prod_{p\le P}(1-1/p)\gg1/\log P\), uniformly in the centre. Any pair in an interval of length \(C/H\) therefore has
\[
 \log a+\log b\ \ge\log H+\log\gcd(\varphi(a),\varphi(b))-O_C(\log\log P).
\]

Partition all hits into bins of width \(P/16\) according to \(\log m\). Since \(\log m\le\vartheta(P)=(1+o(1))P\), there are boundedly many bins. In a bin, \(|\log a-\log b|\le P/16\); the preceding separation with trivial gcd and \(P\le2.01\log H\) implies both \(\log a,\log b\ge P/8\) for large \(P\). Thus their disjoint prime sets each have at least \(P/(8\log P)\) members. By (2) every distinct pair in that bin has weighted symmetric difference at least
\[
             d_P=\log H+10^{-12}P-O_C(\log\log P).
\]

For a bin of \(M\) hits, let \(k_p\) count the number containing \(p\). Pairwise summation gives
\[
 \binom M2 d_P\le\sum_{p\le P} k_p(M-k_p)\log p
                    \le \tfrac14 M^2\vartheta(P).
\]
Under \(P\le(2+10^{-12})\log H\) the difference \(d_P-\vartheta(P)/2\) is at least \(10^{-12}P/2\) for large \(P\). Thus \(M\le d_P/(d_P-\vartheta(P)/2)=O(1)\). Bounded \(P\) allows only finitely many supports. This proves the claimed interval result including moving centres.

In particular a locally rescaled prefix law with this cutoff cannot converge vaguely to an everywhere positive-density measure: choose more disjoint bounded subintervals than the uniform cardinality bound for the containing compact interval. Each would have to contain a support point eventually. Fixed positive power cutoffs \(H^t\) exceed the range proved here; the finite positive derivative question remains open.
