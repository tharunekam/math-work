# A stronger displacement count on intervals of Rankin scale

François Brunel previously obtained stronger anchor-displacement results with the same prime-mark method. This note records an independent derivation. See [the precise prior-art comparison](PRIOR-ART-AND-SCOPE.md).

Suppose that a contiguous interval \(I\) of \(N\ge x(\log x)^{1-o(1)}\) integers is covered by one residue \(a_q\bmod q\) at each prime \(q\le x\). Fix \(u\ge1\), \(v\ge0\) such that
\[
 u(1+v)<\sqrt e .
\]
For all sufficiently large \(x\), **every** contained point \(c\in I\) has
\[
 \#\{q\le x/(\log x)^v:\ q\text{ prime},\ a_q\not\equiv c\pmod q\}
 >(\log\log x)^u.
\]
Uniformity in \(I,c\) holds for any specified common lower growth bound on \(N\). The original published lower bound for \(Y(x)\) supplies this uniformity for all maximizing assignments. One concrete choice is \(u=3/2,\ v=1/16\). This is a restriction on the shape of a cover attaining a known large length. The asymptotic order of \(Y(x)\) is still undetermined.

## Choice of the marks

Write \(h=\log\log x\), \(z=x/(\log x)^v\). We argue against \(k\le h^u\) displaced primes through \(z\) at a point \(c\). Choose constants \(0<b,s<1\) sufficiently close to 1 and \(\epsilon>0\) sufficiently small that
\[
 2\log((u+\epsilon)/b)+2\log(1+v/s)<1.
\]
Put \(B=h^b,\ U=h^{u+\epsilon},\ H=\lfloor x(\log x)^s\rfloor\). Let \(d\) be the product of the displaced primes through \(B\). By the prime number theorem \(\log d\le\vartheta(B)=O(h^b)=o(h)\). Thus \(dH\le x(\log x)^{s+o(1)}\), smaller than \((N-1)/2\) for large \(x\). Mark \(c+\sigma dp\) in the longer direction, for every prime \(x<p\le H\). There are \((1+o(1))H/\log x\) distinct marks by PNT. Centered primes and primes dividing \(d\) have no incidence with them. A remaining prime \(q\) covers only marks with \(p\) in one nonzero residue class modulo \(q\).

## Covering capacity through \(z\)

For \(B<q\le U\), we have \(\log((H-x)/q)=(1+o(1))\log x\) uniformly. By Brun–Titchmarsh the fraction of the mark scale \(H/\log x\) covered by all these primes is at most
\[
 (2+o(1))\sum_{B<q\le U}\frac1{q-1}
   =2\log((u+\epsilon)/b)+o(1).
\]
The equality follows by partial summation from PNT. Specifically, the difference between \(1/(q-1)\) and \(1/q\) sums to \(O(1/B)\); the endpoint terms \(\pi(t)/t\) are \(o(1)\); and the integral is \((1+o(1))\int_B^U dt/(t\log t)=\log((u+\epsilon)/b)+o(1)\).

For \(U<q\le\sqrt x\), only the at most \(k\) displaced primes through \(z\) contribute. Since \(\log((H-x)/q)\ge(\log x)/2\), the joint contribution divided by \(H/\log x\) is at most \(4k/(U-1)=o(1)\). For \(\sqrt x<q\le z\), the elementary class count gives at most \(k(H/\sqrt x+1)=o(H/\log x)\) marks.

## Covering capacity above \(z\)

For these primes write \(t_q=\log(x/q)/h\in[0,v]\). Uniformly on this range,
\[
 \log((H-x)/q)=(s+t_q)h+o(1).
\]
For fixed \(0\le A<D\le v\), partial summation with PNT gives
\[
 \sum_{x/(\log x)^D<q\le x/(\log x)^A}\frac1{q-1}
       = [D-A+o(1)]\,\frac h{\log x}.
\]
Indeed, both endpoint terms \(\pi(y)/y\) are \(O(1/\log x)\), negligible since \(h\to\infty\). The integral of \(\pi(y)/y^2\) is uniformly \((1+o(1))\int dy/(y\log x)\) on this window, and replacing \(1/q\) by \(1/(q-1)\) costs \(O((\log x)^v/x)\). Finite partitions of \([0,v]\) now sandwich the continuous test function \(1/(s+t)\) between its lower and upper Riemann sums. Boundary primes have negligible weight. Hence
\[
 \log x\sum_{z<q\le x}
 \frac1{(q-1)\log((H-x)/q)}\longrightarrow
 \int_0^v\frac{dt}{s+t}=\log(1+v/s).
\]
For \(v=0\) the sum is empty. Brun–Titchmarsh on \((x,H]\), applied separately at every modulus, bounds the corresponding contribution divided by \(H/\log x\) by \(2\log(1+v/s)+o(1)\). All moduli are at most \(x<H-x\). Combining the three ranges gives a total strictly less than the number of marks for large \(x\). This is a contradiction.

This proof uses the prime number theorem and the two printed inputs linked in [the preceding note](CENTERED-DISPLACEMENT.md): Montgomery–Vaughan, *The large sieve*, Theorem 2, (1.10), and Ford–Green–Konyagin–Maynard–Tao, *Long gaps between primes*, (1.2). It is a written theorem awaiting Lean formalization. The numerical boundary \(\sqrt e\) comes from this covering-capacity argument and carries no optimality claim.
