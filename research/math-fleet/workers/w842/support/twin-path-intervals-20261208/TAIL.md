# A uniform upper tail for the twin-path proof

Every order \(k\ge895\) and target \(T(k-1)\le m<T(k)\) admits the Erickson avoiding construction for every \(c>m\), where \(T(k)=k(k-1)/2\). This gives an independent verification for all \(m\ge400,000\). Combined with the [finite twin-path proof](README.md), it proves every target \(m\ge64,880\) using the near-ratio theorem, the older triangular offsets and the two balanced-support interval lemmas.

The [original intervals](../balanced-low-targets/TRIANGULAR-INTERVALS.md) include every even order and every multiple of three. For the remaining odd \(k\), write \(D=T(k)-m\). The [mixed intervals](../ratio100-mixed-intervals-20261208/README.md) and the eight earlier negative offsets leave only
\[
9\le D\le2\lfloor14k/25\rfloor-k-2\le3k/25-2 .
\]
Apply the [twin-path reduction](README.md) to the first part of every triangular gap of totals. Here \(c>100m\), \(s=\lfloor(k-2)/(D+1)\rfloor\), and \(r=\lfloor(k+D+h+1)/2\rfloor\) for \(h=2\) or \(3\). Since \(k-D-3\ge7k/8\),
\[
s\ge(k-D-3)/(D+1),\qquad 1/s\le8(D+1)/(7k),\qquad s\ge7.
\]
Also \(s(D+1)\le k-2\). The paths have the required component bound, and every smaller attachment shift stays between \(T(k-1)\) and \(T(k)\).

## Estimating the mixed-slot occupancy

Put \(t=249/100,\ N=4t=249/25\). We may take \(q_0=tk\) as a real lower bound on the number \(q\) of labels in a role. If \(q<tk\), the anchor order \(n\) would be less than \(Nk+3\). But \(T(n)\ge100m-2\ge100(T(k)-3k/25)-2>T(Nk+3)\). The last difference is \((50-N^2/2)k^2-(62+5N/2)k-5>0\) for \(k\ge895\).

Use \(x=17/20,\ y=q_0/(101q),\ z_i=1+((1+x)^i-1)/101\) and \(\rho=z_5/z_4\). The [continuous occupancy bound](README.md) decreases for \(q\ge q_0\). Indeed \(S=k+1,\ r\ge k/2,\ A=4+2/s\ge4\), and
\[
2t(z_5-1)^2+896/895 < \tfrac32 (895N)/(895N+38).
\]
Multiplying by \(k\) proves the derivative condition. The five-slot label count \(b=\lceil2q/s\rceil+38\) is at most \(q\) since \(s\ge7\) and \(q\ge895t\). The strict bound on conflicts therefore applies.

At \(q_0\) the numerator of the dense-set expectation is at most
\[
z_4^{\lceil Nk\rceil}\rho^{23(D+1)+156}\,101^{k+1}x^{-4r},
\]
because \(8q_0/s\le(64t/7)(D+1)\le23(D+1)\). The denominator is at least \(\binom{M_0}{r}^3\), with \(M_0=\lfloor Nk\rfloor+38\).

Write \(\ell=(k-1)/2\). We have \(r\le57k/100\) and \(r-\ell\ge(D+3)/2\). The ratio of each successive binomial coefficient from \(\ell\) through \(r\) is at least \((N-57/100)/(57/100)>16\). Set \(\nu=1/(64x^2)\). This gives
\[
 \frac{x^{-4r}}{\binom{M_0}r^3}
 \le \frac{x^{-4\ell}}{\binom{M_0}{\ell}^3}\,\nu^{D+3}.
\]
The [integer verifier](tail.py) proves \(\rho^{23}\nu<31/200\). It now suffices to show for every odd \(k\ge895\) that
\[
 W(k)=\frac{z_4^{\lceil Nk\rceil}\rho^{179}\nu^3(\rho^{23}\nu)^9
       101^{k+1}x^{-4\ell}}{\binom{\lfloor Nk\rfloor+38}{\ell}^3}<1.
\]

## Finite orders and a rational tail

Let \(K=\rho^{179}\nu^3(\rho^{23}\nu)^9\). The verifier compares the two sides with an upward-rounded numerator and an exact denominator at all 2,803 odd orders \(895\le k<6500\).

For larger orders put \(v=1/(2N)\). The binomial distribution with \(\lfloor Nk\rfloor\) trials and probability \(v\) has mode \(\ell\), since \(k\) is odd and \(0<v<1/2\). Its modal probability is at least \(1/(Nk+1)\). Hence
\[
 \binom{\lfloor Nk\rfloor+38}{\ell}
 \ge (1-v)^{-(Nk-1)}((1-v)/v)^{(k-1)/2}/(Nk+1).
\]
With \(x^{-4\ell}\le x^{-2k}\) this yields \(W(k)\le C(Nk+1)^3R^k\), where
\[
 C=z_4K\,101(1-v)^{-3}((1-v)/v)^{3/2},
 \qquad R=z_4^N\,101x^{-2}(1-v)^{3N}(v/(1-v))^{3/2}.
\]
Exact integer comparisons give \(C^2<(1/40)^2\) and \(R^{50}<(9951/10000)^{50}\). The resulting envelope is below one at 6500 and its successive ratio remains below one. This proves the occupancy bound at every remaining order and completes the coloring by the conflict deletions in the twin-path proof.
