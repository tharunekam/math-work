# Residue constraints on a logarithmic representation function

Suppose a set \(A\subseteq\mathbb N\) has ordered representation count \(r(n)=\#\{(a,b)\in A^2:a+b=n\}\) with \(r(n)/\log n\to c\ne0\). Nonnegativity gives \(c>0\). For every fixed integer \(q\ge1\) and every residue \(0\le j<q\), one must have

\[
\#\{a\in A:a\le x,\,a\equiv j\pmod q\}
\sim \frac{2\sqrt c}{q\sqrt\pi}\sqrt{x\log x}.
\]

In particular, an eventual restriction to a proper set of residues or a persistent asymptotic bias among any fixed residue classes rules out a proposed construction. This restriction is compatible with the usual decreasing fractional model. The argument below gives a necessary condition and leaves the existence question open.

## Abel masses

Put \(F(t,\theta)=\sum_{a\in A}e^{-ta}e^{i\theta a}\) for \(t>0\). Absolute convergence gives \(F(t,\theta)^2=\sum_{n\ge0}r(n)e^{-tn}e^{i\theta n}\). Write \(r(n)=c\log(n+1)+d(n)\), where \(d(n)=o(\log(n+1))\) as \(n\to\infty\). The finite initial terms, including \(d(0)\), contribute bounded mass.

Write \(L(t)=\sum_{n\ge0}e^{-tn}\log(n+1)\). Then \(L(t)\sim t^{-1}\log(1/t)\) as \(t\downarrow0\). Indeed, subtracting the constant \(\log(1/t)\) from \(\log(n+1)\) leaves an error with absolute sum \(O(t^{-1})\). For \(t(n+1)\le1\), bound the right-endpoint sums of \(-\log u\) by its integral on \((0,1]\). For \(t(n+1)>1\), use \(\log u\le u\) and sum the exponentially weighted arithmetic progression. Also \(\sum_n |d(n)|e^{-tn}=o(L(t))\), by bounding the tail by \(\varepsilon L(t)\) and taking the limit on the finite prefix. Consequently \(F(t,0)\sim\sqrt{c\,L(t)}\).

For a fixed nonzero frequency \(\theta\bmod 2\pi\), the partial sums of \(e^{in\theta}\) have modulus at most \(2/|1-e^{i\theta}|\). The weights \(\log(n+1)e^{-tn}\) are unimodal since the derivative changes sign at most once, and their maximum is \(O(\log(1/t))\). Summation by parts therefore bounds their Fourier sum by \(O(\log(1/t)/|1-e^{i\theta}|)\). Adding the uniform error bound on \(d\) shows \(|F(t,\theta)|^2=o(L(t))\). In fact the same conclusion holds along frequencies \(\theta(t)\) with \(|1-e^{i\theta(t)}|/t\to\infty\).

Applying the finite Fourier inversion formula to the \(q\)th roots of unity now gives

\[
\sum_{a\in A,\,a\equiv j\pmod q}e^{-ta}
=\frac1q\sum_{h=0}^{q-1} e^{-2\pi i hj/q} F(t,2\pi h/q)
\sim \frac{\sqrt c}{q}\,t^{-1/2}\sqrt{\log(1/t)}.
\]

Each residue counting function is nondecreasing. The Laplace–Stieltjes form of Karamata's Tauberian theorem at index \(1/2\), with slowly varying factor \(\sqrt{\log x}\), gives the cumulative count in the first display because \(\Gamma(3/2)=\sqrt\pi/2\). See D. Applebaum, *Lévy Processes and Stochastic Calculus*, second edition, Theorem 1.5.6.

## Finite identities

For modulus 3, write \(a,b,c'\) for the three nonnegative Abel masses of the input. The self-convolution masses are \(u=a^2+2bc', v=2ab+(c')^2, w=2ac'+b^2\). Define \(V(x,y,z)=x^2+y^2+z^2-xy-yz-zx\). Then

\[
V(u,v,w)=V(a,b,c')^2,\qquad (2a-b-c')^4\le16V(u,v,w).
\]

The remainder in the inequality equals \(3(b-c')^2[4V(a,b,c')+(2a-b-c')^2]\). These polynomial identities apply to any finite measure on the residue group, including a truncation of the weighted input when the output includes all sums of the truncated elements. `ResidueMass.lean` encodes the finite identities, the exact uniformity consequence, and the parity analogue. The analytic implication from the original limit and the Tauberian step above are mathematical arguments outside that Lean file.
