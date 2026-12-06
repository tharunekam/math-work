# A logarithmic gain below the square-root bound at rational points

Let \(X=\prod_p(1-1/p)^{B_p}\) with independent \(\Pr(B_p=1)=1/p\), and \(\mu=\mathcal L(X)\). Fix a nonattained rational \(x=a/b\in(0,1)\) in lowest terms. Write \(H=1/h\), \(L=\log H\), \(\lambda=\log L\), and
\[
 c_*=\tfrac12\max_{0<\theta<1}(1+\theta-2^\theta)>0.0428.
\]
For every \(c<c_*\) one has
\[
 \mu([x-h,x+h])\ll_{x,c}\frac{\sqrt h}{(\log(1/h))^c}.
 \tag{1}
\]
The same holds for any finite prefix with cutoff \(Z\le H^A\), uniformly for fixed \(A>0\). These estimates hold also on the right at an arbitrary rational \(x\in(0,1)\), with the right interval excluding \(x\). In particular they hold at \(3/4\) and \(5/8\); no squarefree label can produce a reduced denominator divisible by four. A single usable exponent in (1) is \(1/25\).

For the primitive antichain \(\mathcal A_x=\{n:\ n\ {\rm squarefree},\ R_n<x<R_{n/P^+(n)}\}\), \(R_n=\varphi(n)/n\), this gives the unconditional tail estimate
\[
 \sum_{n\in\mathcal A_x,\ P^+(n)>P}\frac1n
 \ll_{x,c}\frac{1}{\sqrt P(\log P)^c}.
 \tag{2}
\]
These are logarithmic improvements. They do not establish the \(o(1/P)\) needed for a zero right derivative.

## Rank needed for a hit

For a prefix hit \(n\) of rank \(k=\omega(n)\), \(|R_n-x|\le h\). Every squarefree \(v\) with \(R_v\ne x\) satisfies \(|R_v-x|\ge1/(bv)\). In the one-sided statement all ordered prefixes of a right hit exceed \(x\), so the same separation applies. Thus \(n\ge1/(b h)\). Fix \(E_0=1/(4b h)\) and order the primes of \(n\) increasingly. For an initial product \(v<E_0\), monotonicity and \(R_n\ge x-h\) force \(R_v\ge x+1/(bv)\). If \(q\) is the next prime, then
\[
 1/(bv)\le R_v-x\le h+(R_v-R_n)\le h+k/q,
 \qquad q\le 2bkv .
\]
Until the first crossing of \(E_0\), the product therefore changes from \(v\) to at most \(2bk v^2\). After at most \(k\) steps this yields
\[
 2^k\log(2bk)\ge \log E_0. \tag{3}
\]
In particular, when \(k\le8\lambda\), \(2^k\gg_b L/\log(2+16b\lambda)\).

For any \(1<E<E_0\) and a rank upper bound \(k\le K\), the same argument through the first prefix product at least \(E\) gives a divisor \(d\mid n\) with
\[
 E\le d\le D=2bKE.
 \tag{4}
\]
Indeed the successive divisors of that prefix have ratios at most \(T=2bK\): if the intervals \([d,Td]\) for divisors of \(v\) cover \([1,Tv]\), adjoining \(q\le Tv\) extends the cover through \(Tqv\). Select one divisor satisfying (4) deterministically and set \(u=n/d\).

## A common divisor of the Farey numerators

Restrict to hits with \(k_-\le k\le K\), where \(k_-\) is a rank lower bound valid throughout the class. For each fixed \(u\), every selected \(d\) has at least \(k_- -\omega(u)-1\) odd prime factors. Hence all corresponding integers \(\varphi(d)\) are divisible by
\(2^j\), \(j=\max(0,\lceil k_- -\omega(u)-1\rceil)\). For \(Y\le d_1,d_2\le2Y\), distinct squarefree labels give distinct ratios, by the valuation at the largest prime left after cancelling common primes. Consequently the raw difference
\[
 |\varphi(d_1)d_2-\varphi(d_2)d_1|\ \ge 2^j
\]
gives separation at least \(2^j/(4Y^2)\). No coprimality of each numerator with its original denominator is required.

Since the interval for \(R_d=R_n/R_u\) has length \(O_x(h)\) and \(R_d\gg_x1\), the possible divisors in such a dyad have total reciprocal weight \(O_x(1/Y+hY\,2^{-j})\). Summing geometrically over (4) gives \(O_x(E^{-1}+hD\,2^{-j})\). The prefix atom for \(n\) has probability \(V(Z)/\varphi(n)\), \(V(Z)=\prod_{p\le Z}(1-1/p)\). On the hit \(1/\varphi(n)\ll_x1/n\). Since \(n=ud\), summing our bound over \(u\) with weight \(V(Z)/u\) (and dropping restrictions) is valid.

For any \(0<\theta\le1\), \(2^{-j}\le2^\theta\,2^{-\theta k_-}2^{\theta\omega(u)}\). Moreover
\[
 V(Z)\sum_{u\mid \prod_{p\le Z}p}\frac{2^{\theta\omega(u)}}u
  =\prod_{p\le Z}(1-1/p)(1+2^\theta/p)
  \ll_{A,\theta} L^{\,2^\theta-1},
\]
while the same expression at \(\theta=0\) is at most one. We have proved for the chosen class
\[
 \Pr({\rm hit},\ k_-\le\omega(n)\le K)
 \ll_{x,A,\theta} E^{-1}
   +h K E\, 2^{-\theta k_-} L^{\,2^\theta-1}.
 \tag{5}
\]

## Balancing the two rank ranges

First let \(k\le8\lambda\). Use (3) for \(k_-\) in (5) and take \(K=8\lambda\). Put \(G=L^{1+\theta-2^\theta}/[\log(2+16b\lambda)]^\theta\), and take \(E=\sqrt{HG/K}\). This lies strictly between 1 and \(E_0\) for large \(H\). The probability is
\[
 \ll_{x,A,\theta}\sqrt h\,\sqrt{\lambda}\,
  [\log(2+16b\lambda)]^{\theta/2}
  L^{-(1+\theta-2^\theta)/2}. \tag{6}
\]

For \(8\lambda<k\le K=6L/\lambda\), use \(k_-=8\lambda\) and \(\theta=1/2\) in (5). Now one can take
\(G=L^{4\log2-(\sqrt2-1)}\) and \(E=\sqrt{HG/K}\). This gives \(O_{x,A}(\sqrt{hK/G})\). Since \(4\log2-(\sqrt2-1)>2.35\), it is smaller than (6). Finally the prefix rank has mean at most \(\lambda+O_A(1)\), and the elementary Chernoff estimate \((e\mathbb E\omega(n)/K)^K\) makes the omitted probability \(O_A(H^{-3})\). The maximizing \(\theta=\log(1/\log2)/\log2\) is interior; already \(\theta=1/2\) gives \((3/2-\sqrt2)/2>0.0428\). Absorbing the iterated logarithms proves (1) for all the prefixes stated.

For the full law use \(Z=H^3\). The expected relative loss from larger primes is at most \(\sum_{p>Z}p^{-2}\ll H^{-3}\), so with probability \(1-O(H^{-2})\) the full hit is a prefix hit in the corresponding window enlarged by an absolute constant factor. On the right, the prefix is strictly above \(x\), as required. For (2), the cylinder for each first crossing with largest prime \(p\) has weight \(V(p)/\varphi(n)\) and \(R_n<x\). The crossing probability at \(p\) is \(p^{-1}\Pr(0<R_{<p}-x\le x/(p-1))\). Hence
\[
 \sum_{n\in\mathcal A_x,\,P^+(n)=p}\frac1n
 \le\frac{x}{p V(p)}
       \Pr(0<R_{<p}-x\le x/(p-1))
 \ll_{x,c}p^{-3/2}(\log p)^{1-c}.
\]
Summing over primes by partial summation and the ordinary prime-count upper bound proves (2).
