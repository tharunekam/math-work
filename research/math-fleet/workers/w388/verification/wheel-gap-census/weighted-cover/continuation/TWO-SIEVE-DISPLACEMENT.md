# Two sieve bounds on displaced covering primes

François Brunel previously obtained stronger anchor-displacement results with the same prime-mark method. This note records an independent derivation. See [the precise prior-art comparison](PRIOR-ART-AND-SCOPE.md).

Let \(I\) consist of \(N\) consecutive integers, all covered by one assigned residue \(a_q\bmod q\) for each prime \(q\le x\). For \(c\in I\) let \(D(z,c)=\{q\le z:a_q\not\equiv c\bmod q\}\), where \(q\) ranges over primes. All statements below quantify over every assignment and every contained integer \(c\). A positive constant in a subscript may depend on that subscript. The assertions are unconditional written mathematical results using the cited classical sieve theorems.

1. For every fixed \(0<\gamma<1/4\) and all sufficiently large \(x\), if \(N\ge8x+1\), then \(|D(x,c)|>x^\gamma\).
2. For every fixed \(0<\beta\le1\), there is a constant \(c_\beta>0\) such that if \(N\ge 4x\sqrt{\log x}+1\), then
\[
 |D(\beta x,c)|>\exp\!\big(c_\beta(\log\log x)^2\big)
\]
for all sufficiently large \(x\).

In particular both conclusions apply to the canonical maximum \(Y(x)\), by the all-large-\(x\) lower bound of Ford–Green–Konyagin–Maynard–Tao, equation (1.2). The first result counts across all primes through \(x\); the second localizes many displacements below a fixed fraction, even when larger primes are unrestricted.

## Prime marks and the lower sieve

Use the longer direction \(\sigma=\pm1\) from \(c\). Set \(d=2\) if 2 is displaced and \(d=1\) otherwise. For primes \(x<p\le H\), mark \(c+\sigma dp\), choosing \(H\) so \(2H\le(N-1)/2\). No centered prime hits a mark. The prime 2 never hits one, including when it is displaced. Every odd displaced prime \(r\le x\) can hit only indices \(p\) in the single *nonzero* class
\[
 b_r=(a_r-c)(\sigma d)^{-1}\pmod r.
\]
Define for \(3\le y\le x\)
\[
 \rho(y)=\prod_{\substack{3\le r\le y\\r\ \mathrm{displaced}}}
            (1-1/(r-1)).
\]
Uniformly in the displaced set, \(\rho(y)\gg1/\log y\) and \(\rho(w)/\rho(B)\ll\log B/\log w\) if \(3\le w\le B\). These follow by comparison with the full odd-prime product. Indeed \(1-1/(r-1)=(1-1/r)(1-1/(r-1)^2)\) and the second factors have a positive product. The usual dimension-one sieve product upper bound
\[
 \prod_{\substack{w\le r<z\\r\ \mathrm{displaced},\ r>2}}(1-1/(r-1))^{-1}
 \le \frac{\log z}{\log w}\left(1+\frac{C}{\log w}\right)
\]
follows uniformly from the full-prime Mertens estimate with its \(O(1/\log w)\) relative error and the convergent correction (enlarge \(C\) for bounded \(w\)).

Let \(X_H=\operatorname{li}(H)-\operatorname{li}(x)\). For any squarefree \(e\) composed of odd displaced primes \(r\le B\), CRT gives a *single reduced* residue class \(b_e\bmod e\) specifying all the hits \(p\equiv b_r\bmod r\). The number of primes in \((x,H]\) in this class is \(X_H/\phi(e)+R_e\). The maximal, prime-counting form of Bombieri–Vinogradov gives, for every \(A>0\),
\[
 \sum_{e\le H^{1/2}/(\log H)^{C_A}} |R_e|\ll_A H/(\log H)^A
\]
over these moduli, uniformly in all chosen residues; the two endpoint errors are covered by the maximum over \(t\le H\). Thus the lower linear sieve on these prime indices has multiplicative local density \(1/(r-1)\), size \(X_H\), and the stated uniform level. The usual divisibility formulation applies because the CRT intersections are precisely the divisibility events for the product of the hit primes attached to each index; the proof uses only these intersection counts. In the equivalent combinatorial-weights formulation the weights are bounded by one, so the displayed absolute remainder suffices.

Whenever the ratio \(s=\log D/\log B\) at the chosen level \(D\) exceeds 2 by a fixed amount, the lower linear sieve leaves
\[
   \gg_s X_H\,\rho(B)
\]
marked indices avoiding **all** displaced classes through \(B\). For \(s\to\infty\) a fixed positive absolute constant suffices by the fundamental lemma. Real cutoffs and strict or non-strict sieve products are interchangeable by taking the cutoff between consecutive integers.

## Counting all displaced primes

Take \(H=2x\), so \(X_H\asymp x/\log x\) and the hypothesis on \(N\) gives the required room for either \(d\). Choose \(\gamma<\theta<1/4\), and \(B=x^\theta\). Take a fixed \(0<\delta<1/2-2\theta\), \(D=x^{1/2-\delta}\). Bombieri–Vinogradov covers this level and \(s=(1/2-\delta)/\theta>2\). The lower bound above leaves \(\gg_\theta x/(\log x)^2\) marked primes. If \(|D(x,c)|\le x^\gamma\), every remaining possible hit has modulus \(q>B\); one class covers at most \(2x/B+1\) indices, by counting integers alone. All remaining hits together are at most
\[
 x^\gamma(2x^{1-\theta}+1)=o_\theta(x/(\log x)^2),
\]
contradicting coverage. This proves assertion 1.

## Restricting displacements to \(q\le\beta x\)

Let \(h=\log\log x\), \(H=x\sqrt{\log x}\), \(K=\exp(\epsilon h^2)\) and \(B=K^2\). Assume \(|D(\beta x,c)|\le K\); in particular \(B<\sqrt x<\beta x\) eventually. The lower sieve just established, with \(D=x^{1/3}\), \(s\to\infty\), and for example \(A=10\) in Bombieri–Vinogradov, gives at least
\[
 C_0\, H\rho(B)/\log x
\]
prime marks avoiding every displaced odd \(r\le B\), for an absolute \(C_0>0\). The possible hits at \(B<q\le\beta x\) total at most \(K(H/B+1)\) by integer counting. Relative to the last display this is \(O((\log x)\log B/K + K(\log x)\log B/H)=o(1)\) for every fixed \(\epsilon>0\). Here \(\log K=\epsilon h^2\) dominates \(\log\log x=h\).

It remains to estimate all \(q>\beta x\), regardless of their number. Let \(M=H/x=\sqrt{\log x}\), \(D_0=M^{1/2}\) and \(w=D_0^{1/U}\) for a sufficiently large fixed absolute \(U\). The surviving marks hit by one displaced \(q>\beta x\) have prime index in an arithmetic progression \(p=b_q+qn\), with \(n\) in an interval of length at most \(H/q+O(1)\) and comparable to \(M\) (with constants allowed to depend on \(\beta\)). For each prime \(r\le w\), \(q\) is invertible modulo \(r\), and \(p>x>w\). The variable \(n\) must avoid one class to ensure \(p\not\equiv0\bmod r\); for odd displaced \(r\le w\) it also must avoid a second *distinct* class to ensure \(p\not\equiv b_r\bmod r\). For \(r=2\) there is only the primality exclusion. All these conditions are among those used in the lower sieve, because \(w\le B\) eventually.

Write \(\nu(r)=1+\mathbf{1}_{r>2,\ r\ \mathrm{displaced}}\). By CRT, the number of indices simultaneously in forbidden classes for all \(r\mid e\) is the interval length times \(\nu(e)/e\) with error at most \(\nu(e)\), where \(\nu\) is multiplicative on squarefree \(e\). The dimension-two upper sieve at level \(D_0\), sieving primes through \(w\), has uniformly bounded main-term factor relative to
\[
 V(w)=\prod_{r\le w}(1-\nu(r)/r)
     =\rho(w)\prod_{r\le w}(1-1/r)
     \ll \rho(w)/\log w .
\]
The dimension bound is uniform by domination by the full pair of forbidden odd classes, with a single forbidden class at 2. The summed absolute remainder is \(O(D_0\log(2D_0))\): use \(\nu(e)\le2^{\omega(e)}\le\tau(e)\) and sum the divisor function. This is \(o(M/(\log w)^2)\) and hence absorbed in the main-term upper bound \(O((H/q)\rho(w)/\log w)\). This argument uses only counting of integers on each short progression and a fixed-dimensional upper sieve.

Summing over all possible large prime moduli costs at most
\[
 C_\beta \frac{H\rho(w)}{\log x\log w},
\]
using \(\sum_{\beta x<q\le x}1/q\le\pi(x)/(\beta x)\ll_\beta1/\log x\). Relative to \(H\rho(B)/\log x\), this is at most \(C'_\beta\log B/(\log w)^2\). Since \(\log B=2\epsilon h^2\) and \(\log w=h/(4U)\), this ratio is at most \(32C'_\beta U^2\epsilon\), with constants independent of \(\epsilon\). Choose fixed \(\epsilon>0\) small enough in terms of \(\beta\) that the latter bound is less than \(C_0/2\). The other possible hits contribute \(o(1)\) on the same scale, contradicting the lower count. This proves assertion 2 with \(c_\beta=\epsilon\).

## Inputs and scope

- Montgomery and Vaughan, *Primes in arithmetic progressions — III*, Theorem 20.2 and the prime-counting version (20.23), with the maximum over reduced classes and endpoints. [Author's text](https://websites.umich.edu/hlm/math775/ch20.pdf#page=6).
- The lower linear sieve and positivity above level ratio 2 are given by Lemma 2.5 and formula (2.5) in *Weighted sieves with switching*. The combinatorial weights depend only on the underlying divisibility intersections. [Published text](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C).
- For the uniform upper estimate in dimension two and lower estimate at unbounded level ratio, see Tao, *254A, Notes 4: Some sieve theory*, Lemma 17 and its dimension-product hypothesis (22). Our local densities are dominated by the full-prime dimension-one or dimension-two products with absolute constants. [Sieve notes](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/).
- The length of maximizing covers follows from Ford–Green–Konyagin–Maynard–Tao, *Long gaps between primes*, equation (1.2). [Paper](https://arxiv.org/pdf/1412.5029#page=3).

The analytic lower/upper sieve applications in this file are paper-level deductions; the separate finite prime-mark module concerns the elementary progression incidence statement. Both quantitative bounds leave room for many displaced classes. They do not yield a matching upper and lower order for \(Y(x)\).
