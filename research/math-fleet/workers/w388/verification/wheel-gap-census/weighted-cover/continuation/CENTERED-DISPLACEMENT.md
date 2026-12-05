# Prime marks and displaced covering residues

François Brunel previously obtained stronger anchor-displacement results with the same prime-mark method. This note records an independent derivation. See [the precise prior-art comparison](PRIOR-ART-AND-SCOPE.md).

Let every prime \(q\le x\) carry one residue \(a_q\bmod q\), and suppose their union covers all integers of a nonempty interval \(I\) of length \(N\). Fix **any** integer \(c\in I\). Put \(L=\max(c-\min I,\max I-c)\), \(T=\min(L,\lfloor x^2\rfloor)\), and
\[
 D(z,c)=\{q\le z:q\text{ prime},\quad a_q\not\equiv c\pmod q\},\qquad k=|D(z,c)|.
\]
The covering residues and \(c\) may both depend on \(x\). The cutoff \(z\) may vary in \([\sqrt x,x]\). All logarithms are natural.

## A uniform necessary condition

There are absolute constants \(x_0,A,C\) such that for \(x\ge x_0\)
\[
 T\le A x (x/z)^{512}\exp(Ck).
\]
For \(k\le\log x\) the last factor may be replaced (up to an absolute constant) by the smaller, explicit product
\[
 d=\prod_{\substack{q\in D(z,c)\\q\le B}}q,\qquad B=\max(2,128k).
\]
In particular, with fixed \(0<\beta\le1\), a width \(N/x\to\infty\) forces \(k(\beta x,c)\to\infty\) uniformly in \(c\). No assumption of symmetry or maximality enters this assertion.

**Prime marks.** For \(k>\log x\) the exponential estimate follows from \(T\le x^2\). Otherwise \(B<\sqrt x\) for sufficiently large \(x\). The prime number theorem gives \(\log d\le\vartheta(B)\le C(k+1)\), including bounded \(B\) after enlarging \(C\). Set \(H=\lfloor T/d\rfloor\). We show \(H<x[1+e^{512}(x/z)^{512}]\); suppose the contrary. Then \(16x\le H\le x^2\). Choose a sign \(\sigma\) pointing from \(c\) into the longer side of \(I\), and mark \(c+\sigma dp\) for every prime \(x<p\le H\). These are distinct points of \(I\). For all sufficiently large \(x\), \(\pi(u)\ge u/(2\log u)\) and \(\pi(u)\le2u/\log u\) for all \(u\ge x\). Consequently there are at least
\[
 \pi(H)-\pi(x)\ge H/(4\log x)-2x/\log x\ge H/(8\log x)
\]
marks.

For a centered prime \(a_q\equiv c\bmod q\), we have \(q\nmid d\) and \(q<p\), so it covers no mark. For \(q\mid d\), all marks equal \(c\bmod q\), different from \(a_q\). Each remaining prime capable of covering a mark restricts \(p\) to one *nonzero* residue modulo \(q\), after multiplying \(a_q-c\) by the inverse of \(\sigma d\) modulo \(q\).

**Primes through \(z\).** For \(B<q\le\sqrt x\), the Brun–Titchmarsh inequality on \((x,H]\) bounds the number of marked primes in that residue by
\[
 \frac{2(H-x)}{(q-1)\log((H-x)/q)}
 \le \frac{4H}{(q-1)\log x}.
\]
Here \(H-x\ge x\), and \((H-x)/q\ge\sqrt x>1\). At most \(k\) of these primes need consideration and \(q-1\ge B\), so they cover at most \(H/(32\log x)\) marks. The displaced primes with \(\sqrt{x}<q\le z\) cover at most \(k(H/\sqrt{x}+1)\le H/(32\log x)\) further marks, uniformly for all sufficiently large \(x\), because \(k\le\log x\) and \(H\ge16x\).

**Primes beyond \(z\).** Partial summation and the upper bound on \(\pi\) on \([z,x]\), uniformly for \(z\ge\sqrt{x}\) as \(x\to\infty\), give
\[
 \sum_{z<q\le x}\frac1{q-1}\le 2\sum_{z<q\le x}\frac1q
 \le 2\left(\frac{\pi(x)}x+\int_z^x\frac{\pi(t)}{t^2}\,dt\right)
 \le \frac{4+8\log(x/z)}{\log x}.
\]
The sums here are over primes. Since every \(q\le x\), a second application of Brun–Titchmarsh gives a joint upper bound for all primes \(z<q\le x\) of
\[
 \frac{16H[1+\log(x/z)]}{\log x\,\log((H-x)/x)}
 \le \frac{H}{32\log x}.
\]
The last inequality follows from the assumed lower bound on \(H\). Even adding all three bounds gives only \(3H/(32\log x)\), below the number of marks. This contradicts coverage. Now \(T<d(H+1)\) implies the product bound and hence the exponential estimate.

## Consequence for the actual Erdős 687(i) quantity

Ford, Green, Konyagin, Maynard and Tao prove (1.2) for the maximal covered interval \(Y(x)\):
\[
 Y(x)\gg x\log x\,\frac{\log_3 x}{\log_2 x}.
\]
Choose \(z=x/(\log x)^{1/1024}\). For every maximizing cover and every contained integer \(c\), the longer side has \(L\ge(Y(x)-1)/2\). The lower bound above is \(o(x^2)\), so
\[
 \log(T/x)\ge (1-o(1))\log\log x,\qquad
 512\log(x/z)=\tfrac12\log\log x.
\]
It follows that \(|D(z,c)|\gg\log\log x\), uniformly in the cover and in \(c\). The same conclusion holds for any fixed exponent strictly less than \(1/512\) in place of \(1/1024\), with a dependent lower-bound constant. More generally, the explicit product bound shows where a small displacement budget must be spent. The proof concerns points **inside** the covered interval; CRT always gives an integer somewhere on the full line agreeing with every assignment.

This condition permits arbitrarily many displaced primes and does not yield an upper bound matching the known lower bound for \(Y(x)\). The registered full asymptotic remains open. The proof in this file is an analytic derivation; no Lean acceptance is claimed for it.

## Sources

- H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), 119–134, Theorem 2, equation (1.10). The hypotheses are a coprime class and interval length larger than the modulus. Both uses above have positive \(x\), \(H-x>q\), and a nonzero class at the prime modulus. [Author PDF](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=1), [DOI](https://doi.org/10.1112/S0025579300004708).
- K. Ford, B. Green, S. Konyagin, J. Maynard and T. Tao, *Long gaps between primes*, J. Amer. Math. Soc. 31 (2018), 65–105. The covering definition and bound (1.2) are on printed pp. 3–4 of the preprint. [Author preprint](https://arxiv.org/pdf/1412.5029#page=3).
