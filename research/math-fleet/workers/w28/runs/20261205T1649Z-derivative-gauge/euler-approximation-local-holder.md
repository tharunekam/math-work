# A local Hölder bound from rational separation of Euler ratios

Write \(R_d=\varphi(d)/d\) for squarefree positive integers, \(\mu\) for the distribution of \(X=\prod_p(1-1/p)^{B_p}\), and \(\Pr(B_p=1)=1/p\) independently. Suppose \(x\in(0,1)\) and for some \(c>0,\ \tau\ge1\),
\[
 |R_d-x|\ge c d^{-\tau}\qquad(d\text{ squarefree}). \tag{1}
\]
For \(h\downarrow0\) put \(H=1/h\), \(K=6\log H/\log\log H\). Then
\[
 \mu([x-h,x+h])\ll_{x,c,\tau}(hK)^{1/(\tau+1)}. \tag{2}
\]
The estimate also holds for every finite Euler prefix restricted to primes at most \(H^A\), uniformly for any cutoff in that range, for each fixed \(A>0\).

In particular every nonattained rational \(a/b\), including \(3/4\) and \(5/8\), has lower local dimension at least \(1/2\). Its symmetric mass is \(O_x(\sqrt{h\log(1/h)/\log\log(1/h)})\). A quadratic irrational with its usual uniform exponent two has lower local dimension at least \(1/3\). The constants are uniform on a compact set of interior centres with common separation constants in (1). For a **right** window the same estimate requires (1) only for Euler ratios strictly above \(x\), since all prefixes of a positive hit are themselves strictly above \(x\). In particular the right estimate holds at every rational \(x\in(0,1)\), even attained centres such as \(1/2\).

### A divisor in a prescribed range

Consider a hit \(|R_m-x|\le h\) with at most \(K\) prime divisors. Take \(E=(H/K)^{1/(\tau+1)}\) and \(D=C K E^\tau\), with \(C=\max(2/c,1)\). For all large \(H\), \(h\le c E^{-\tau}/2\). In particular \(m\ge E\). Order the prime factors of \(m\) increasingly. Until the first prefix product at least \(E\), let \(v<E\) denote the prefix product just before a prime \(q\). Since \(R_v\ge R_m\), condition (1) forces \(R_v\ge x+c v^{-\tau}\): a value below \(x-c v^{-\tau}\) would already be below \(x-h\). Therefore
\[
 c v^{-\tau}\le h+(R_v-R_m)\le h+K/q,\qquad
 q\le C K v^\tau\le (C K E^{\tau-1})v .
\]
The divisors of that first prefix have successive ratios at most \(T=C K E^{\tau-1}\). In fact starting with \(v=1\), if the intervals \([d,Td]\) for \(d\mid v\) cover \([1,Tv]\), their union with the dilates by \(q\le Tv\) covers \([1,Tqv]\). Hence the first divisor at or above \(E\) lies in \([E,TE]=[E,D]\). Select one such divisor \(d\mid m\) deterministically.

### Counting the possible removed divisors

Fix the retained factor \(u=m/d\). In a hit \(R_u\ge x-h\ge x/2\), so \(R_d\) must lie in an interval of length at most \(4h/x\). Distinct squarefree \(d\)'s give distinct Euler ratios: cancel common primes and use the valuation at the largest remaining prime. For \(Y\le d\le2Y\), distinct reduced ratios are separated by at least \(1/(4Y^2)\), since their denominators divide their respective \(d\)'s. Thus the possible divisors in this range have total reciprocal weight \(O_x(Y^{-1}+hY)\). Upon summing geometrically,
\[
 \sum_{\substack{d\text{ possible}\\ E\le d\le D}}\frac1d
 \ll_x E^{-1}+hD\ll_c (hK)^{1/(\tau+1)}. \tag{3}
\]

For a cutoff \(Z\le H^A\) the prefix label \(m\) has probability \(V(Z)/\varphi(m)\), where \(V(Z)=\prod_{p\le Z}(1-1/p)\). On the hit \(1/\varphi(m)\le 2/(xm)\). After summing (3) over \(u\), use \(V(Z)\sum_{u\mid\prod_{p\le Z}p}1/u=\prod_{p\le Z}(1-1/p^2)\le1\). The prefix rank has mean \(O_A(\log\log H)\); the elementary Poisson-binomial bound \(\Pr(\omega(m)>K)\le(e\,{\mathbb E}\omega(m)/K)^K\) is \(O_A(H^{-3})\). This proves the prefix claim. For the full law take \(Z=H^3\): the mean remaining ratio loss is at most \(\sum_{p>Z}1/p^2\ll H^{-3}\). Markov's inequality and the prefix bound for width \(2h\) prove (2). No differentiability assumption enters.

### The zero lower local dimension set

For nonattained \(x\) let \(\omega_E(x)=\limsup_{m\to\infty}-\log|R_m-x|/\log m\), over squarefree \(m\). At every such point with \(0<\omega_E(x)<\infty\),
\[
 \frac1{1+\max(1,\omega_E(x))}
 \ \le\ \underline{\dim}_{\rm loc}(\mu,x)
 \ \le\ \frac1{\omega_E(x)} .
\]
For the lower bound take any \(\tau>\max(1,\omega_E(x))\), absorbing finitely many denominators into \(c\). At a nonattained rational use \(|R_m-a/b|\ge1/(bm)\), so the endpoint \(\tau=1\) works. For the upper bound fix \(0<t<\omega_E(x)\) and take hits with \(g=|R_m-x|\le m^{-t}\). Prescribe this exact squarefree label through \(Z=\max(m,g^{-2})\). Its cylinder weight is at least a constant times \(1/[m\log Z]\). Independently the tail loses at most \(g\) with probability tending to one; and \(\log Z\ll_t\log(1/g)\). The full \(2g\)-ball has at least this mass times \(1-o(1)\). Divide logarithms by \(\log(1/g)\) and then take \(t\uparrow\omega_E(x)\). The same argument for arbitrarily large \(t\) handles an infinite exponent. Thus, away from attained centres, lower local dimension zero is equivalent to approximation by finite Euler ratios to arbitrarily large denominator powers. At an attained centre exact-cylinders through \(h^{-2}\) give lower local dimension zero directly.


There is a directional version. For the right lower local dimension (defined with \((x,x+h]\)), use only the upper-side approximation exponent \(\omega_E^+(x)\), restricted to \(R_m>x\). Indeed \(R_v\ge R_m>x\) throughout a positive finite hit, so no lower-side separation or exclusion of exact equality at other ratios is needed. For the full right window truncate as above: a right full hit with tail loss at most \(h\) gives a strictly positive prefix hit of width \(2h\). An upper-side approximation with gap \(g\) has right mass at least a constant times \(1/[m\log Z]\) within distance \(2g\), by requiring the later loss below \(g/2\). Thus the right lower local dimension is zero exactly when the upper-side exponent is infinite, including at attained \(x\).

At a nonattained centre the left lower local dimension is zero exactly when the unrestricted exponent is infinite. A lower-side approximation directly supplies left mass by its cylinder. Given instead \(R_m=x+g\) with \(g\le m^{-t}\), select one additional prime in \([x/(4g),x/(3g)]\) outside \(m\). At most \(O_t(1)\) of the primes in this band divide \(m\). The sum of the insertion odds over the band is \(\gg_x1/\log(1/g)\) by the prime number theorem. The disjoint cylinders for \(mp\) through \(Z=\max(m,g^{-2})\) then lie at a prefix distance between \(g\) and \(4g\) on the left, for small \(g\); the independent later loss stays below \(g\) with probability tending to one. Thus the left \(5g\)-window has mass \(\gg_{x,t}1/[m\log^2(1/g)]\), preserving the upper dimension bound \(1/t\). Together with (2) this proves the assertion. At an attained centre its exact cylinder already gives zero left lower local dimension.

### Effective tails for the primitive crossings

Let \({\cal A}_x\) be the squarefree labels with \(R_m<x<R_{m/P^+(m)}\). For the reciprocal tails sorted by largest prime and by overshoot one has
\[
 \sum_{\substack{m\in{\cal A}_x\\P^+(m)>P}}\frac1m
 \ll_{x,c,\tau}\left(\frac{\log P}{P\log\log P}\right)^{1/(\tau+1)},\qquad
 \sum_{\substack{m\in{\cal A}_x\\x-R_m\le h}}\frac1m
 \ll_{x,c,\tau}\log H\,(hK)^{1/(\tau+1)}. \tag{4}
\]
Indeed, for \(p=P^+(m)\in[Y,2Y]\), the overshoot is at most \(x/p\). Apply (3) with \(h=1/Y\). Here \(D=o(Y)\), so the retained \(u\) still contains \(p\); its harmonic sum over the full dyadic band is \(O(1)\), since \(\sum_{Y\le p\le2Y}1/p=O(1/\log Y)\) and \(\prod_{q\le2Y}(1+1/q)=O(\log Y)\). For high rank condition on this largest prime and bound the normalized harmonic tail of its remaining factors; under the harmonic weights those bits have probabilities \(1/(q+1)\le1/q\), and requiring more than \(K-1\) of them costs \(O(Y^{-3})\). Summing the dyadic bounds proves the first inequality. For the second, bound \(P^+(m)>H\) by the first inequality, and undo \(V(H)\asymp1/\log H\) in the finite-prefix estimate for the rest. These inequalities guarantee convergence of both nonnegative sums and, at rational centres, permit effective truncation by the largest prime. Their exponent permits either sign of the comparison of fine mass with \(h\); it does not determine a derivative at the two named rationals.

The divisor-removal method is related to Michael R. Avidon's proof for primitive abundant numbers defined with the different function \(\sigma(n)/n\), especially Lemmas 4, 9 and 10 of “On the distribution of primitive abundant numbers,” *Acta Arithmetica* 77 (1996), 195–205, [doi:10.4064/aa-77-2-195-205](https://doi.org/10.4064/aa-77-2-195-205). The weighted fibre estimate above treats the Euler law itself.