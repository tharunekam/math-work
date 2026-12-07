# Smooth penultimate labels and a totient equation at \(3/4\)

For a fixed nonattained rational \(x=a/b\in(0,1)\) put \(S_x(P)=\sum 1/m\) over squarefree \(m\) such that \(R_m<x<R_{m/P^+(m)}\) and \(P^+(m)>P\), where \(R_n=\varphi(n)/n\). The established right-slope criterion is \(F'_+(x)=0\) if and only if \(P S_x(P)\to0\). The following calculations concern the actual ordinary prime law.

**Smooth penultimate labels.** For each fixed \(A>1\), let \(S_{x,A}^{\rm sm}(P)\) be the same sum restricted by \(P^+(m/P^+(m))\le(\log P^+(m))^A\), with \(P^+(1)=1\). Then
\[
 S_{x,A}^{\rm sm}(P)\le P^{-(1+1/A)/2+o(1)}. \tag{1}
\]
More generally for a finite Euler prefix with cutoff \(Z\le(\log H)^A,\ H=1/h\),
\[
 \Pr(|R_n-x|\le h)\le H^{-(1+1/A)/2+o(1)}. \tag{2}
\]

Indeed a prefix hit has \(n\ge H/b\) by rational separation. Except on an \(O(H^{-3})\) event its rank is at most \(K=6\log H/\log\log H\), by the elementary Bernoulli rank bound. Put \(E=\sqrt H\). As in the rational Farey estimate, an ordered prefix \(v<E\) forces the next prime \(q\le2bKv\), so that the first ordered product reaching \(E\) has gaps between consecutive divisors at most \(2bK\). Choose \(d\mid n\) with \(E\le d\le D=2bKE\) and retain \(u=n/d\). Here every retained label satisfies \(u\ge H/(bD)=H^{1/2-o(1)}\).

For each fixed \(u\), the possible \(R_d\) lie in a window of length \(O_x(h)\); distinct squarefree ratios with \(Y\le d\le2Y\) are separated by \(1/(4Y^2)\). Summing the dyadic reciprocal weights over \([E,D]\) gives \(O_x(E^{-1}+hD)=H^{-1/2+o(1)}\). The original atom has weight \(V(Z)/\varphi(n)\ll_x V(Z)/n\). Sum the bound for \(d\) with the remaining weight \(V(Z)/u\). For each fixed \(0<s<1/A\) the large-\(u\) restriction saves
\[
 V(Z)\sum_{\substack{u\mid\prod_{p\le Z}p\\ u\ge H/(bD)}}\frac1u
 \le (H/(bD))^{-s}\prod_{p\le Z}(1-1/p)(1+p^{s-1})
 \le H^{-s/2+o(1)} .
\]
Here \(\sum_{p\le Z}p^{s-1}\ll_s Z^s=o(\log H)\). Letting fixed \(s\) increase to \(1/A\) proves (2). The proof also holds for right windows at any rational interior centre when all ordered prefixes are strictly above the centre.

A first crossing at \(p\) requires \(R_{<p}\in(x,x+x/(p-1)]\) and has probability \(p^{-1}\) times the prefix probability. It is the sum of disjoint cylinders of weight \(V(p)/\varphi(m)\), each with \(R_m<x\). For the restriction in (1), the prefix must have no selected primes between \((\log p)^A\) and \(p\), and its remaining bits have the indicated smooth cutoff. Applying (2) with \(H=(p-1)/x\), and allowing an arbitrarily small increase of \(A\) to accommodate the constant in \(\log H\), bounds the sum of \(1/m\) for this \(p\) by
\(p^{-1-(1+1/A)/2+o(1)}\), after absorbing \(V(p)^{-1}\ll\log p\). Summation gives (1).

**The equation \(2\varphi(N)=N+1\).** Let \(B(T)\) count its odd solutions \(N\) divisible by 3 in \(3T<N\le6T\). Then for all large \(T\),
\[
 (2T) S_{3/4}(2T)\ \gg\ B(T)/\log T. \tag{3}
\]
Indeed such \(N\) are squarefree: a prime dividing \(N\) twice divides \(\varphi(N)\) and cannot divide \(N+1\). Put \(n=N/3\); then \(3\nmid n\) and \(4\varphi(n)=3n+1\). For every prime \(2T<p<5T/2\), the new prime exceeds all factors of \(n\), and
\[
 4\varphi(np)-3np=p(4\varphi(n)-3n)-4\varphi(n)=p-(3n+1)<0.
\]
Thus \(np\) is a primitive crossing at \(p\). Its largest prime recovers \(p\), so all labels here are distinct. Summing first over this interval of primes gives (3) by the usual prime number theorem. In particular the zero right derivative would imply \(B(T)=o(\log T)\), and finite upper right Dini slope would imply \(B(T)=O(\log T)\). A sequence of dyads with \(B(T)/\log T\) bounded below would exclude a zero right derivative. None of these alternatives for \(B(T)\) is established here.

For comparison, Florian Luca and Carl Pomerance, *On composite integers \(n\) for which \(\varphi(n)\mid n-1\)*, Theorem 1 and its immediately stated extension to \(n-a\) with fixed \(a\ne0\), give a bound of order \(Y^{1/2}/(\log Y)^{1/2+o(1)}\) for the larger sporadic congruence family, including \(a=-1\). This result does not supply the dyadic logarithmic count in (3). The exact equation \(2\varphi(N)=N+1\) is catalogued as [OEIS A050474](https://oeis.org/A050474). [Luca and Pomerance, primary text](https://math.dartmouth.edu/~carlp/Lehmer0.5.pdf).
