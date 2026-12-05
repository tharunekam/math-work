# A logarithmic-cutoff arithmetic obstruction for signed Euler windows

For a squarefree integer \(m\) put \(R(m)=\varphi(m)/m\), and write \(D_P=\prod_{p\le P}p^{B_p}\) with independent probabilities \(1/p\). Write \(h=1/H,\ L=\log H,\ \vartheta(P)=\sum_{p\le P}\log p\). Fix \(x\in(0,1]\), a bounded interval \(I\subset\mathbb R\), and \(0<\epsilon<2\). For every sufficiently large \(H\), uniformly for \(P\le(2-\epsilon)L\),
\[
 \#\{m:\ m\text{ squarefree},\ P^+(m)\le P,\ R(m)\in x+hI\}
 \ll_\epsilon 1. \tag{1}
\]
The threshold for sufficiently large \(H\) may depend on \(x,I,\epsilon\). The same proof is uniform with \(x\) in a compact subset of \((0,1]\) and \(I\) in a fixed bounded interval. The convention \(P^+(1)=1\) includes the empty pattern.

If \(x=a/b\) is a fixed rational in lowest terms and the exact centre is excluded, each hit has \(m\gg_{b,I}H\). Consequently
\[
 \Pr\{R(D_P)\in x+hI,\ R(D_P)\ne x\}
 \ll_{\epsilon,x,I}\frac{h}{\log(2P)}. \tag{2}
\]
For any sequence \(P\le(2-\epsilon)\log H\) this is \(o(h)\): if there is a hit, its denominator condition and \(m\le\exp(\vartheta(P))\) force \(P\gg\log H\). In particular (2) applies to both signs at the nonattained rationals \(3/4\) and \(5/8\). For \(x=0\) and \(P\) in this range there are eventually no hits in a bounded normalized window, by \(R(D_P)\ge\prod_{p\le P}(1-1/p)\gg1/\log(2P)\).

**Proof.** Identify each squarefree \(m\) with its binary vector \((1_{p\mid m})_{p\le P}\). For distinct hits \(m,n\), cancel the common Euler factors. The ratio \(R(m)/R(n)\) is a fraction with positive denominator at most
\[
 D(m,n)=\prod_{p\mid m,\ p\nmid n}p
          \prod_{p\mid n,\ p\nmid m}p.
\]
It differs from 1: the largest prime in the symmetric difference divides one of the two products in the cross-multiplied equality and cannot divide the other product's smaller primes or predecessor factors. Since both original ratios lie within \(O_I(h)\) of \(x>0\),
\[
 d(m,n):=\log D(m,n)\ \ge\ L-O_{x,I}(1). \tag{3}
\]
This is binary Hamming distance with weight \(\log p\) on coordinate \(p\).

Let \(N\) be the number of hits. Summing (3) over ordered pairs, a prime coordinate used in exactly \(j\) words contributes \(2j(N-j)\log p\le N^2\log p/2\). Thus, with \(d=L-O_{x,I}(1)\),
\[
 N(N-1)d\ \le\ \tfrac12 N^2\vartheta(P).
\]
When \(\vartheta(P)<2d\), this gives the explicit weighted Plotkin bound \(N\le 2d/(2d-\vartheta(P))\). The prime number theorem yields (1). At an unattained hit near \(a/b\), \(1\le|b\varphi(m)-am|\ll_{b,I}m/H\), proving the denominator assertion also for strictly signed hits at attained rationals. Each hit's cylinder probability is
\[
 \prod_{p\le P}(1-1/p)\,\varphi(m)^{-1}
 \ll_{x,I}1/(m\log(2P)).
\]
Using (1) proves (2).

**All centres and rescalings.** For every fixed bounded interval, (1) eventually bounds the number of atoms of the rescaled law of \(H(R(D_P)-x)\) there by a common constant depending on \(\epsilon\) alone. Hence every locally finite vague limit after arbitrary positive multiplicative normalizations is supported on at most that many points: otherwise disjoint compactly supported nonnegative tests around more support points would eventually require more distinct atoms in a single bounded interval. In particular such a limit cannot dominate a positive multiple of Lebesgue measure on any interval. The proof also applies to fixed bounded signed windows translated by a fixed multiple of \(h\).

The all-positive-power necessary tangent theorem concerns \(P=H^t\) with fixed \(t>0\). Since \((2-\epsilon)\log H<H^t\) eventually for every such \(t\), (2) identifies a distinct logarithmic regime. A contradiction to a finite positive full derivative would require quantitative control between these cutoffs.
