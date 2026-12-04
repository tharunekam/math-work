# How quickly single-arc slope neighborhoods can shrink

Let $Q_n=2^{2^n}$, $A=\{1/Q_n:n\ge0\}$, and let $\lambda>0$ be any real frequency. On the normalized circle $\mathbb R/\mathbb Z$ take one arc $H$ of length $\varepsilon$, with any center and any choices of endpoints. Call a slope $t\in[1,2]$ good if every translation of $tA$ intersects the periodic inverse image of $H$ under $x\mapsto\lambda x\bmod1$. The following estimates hold for the full infinite pattern, and hence also bound any good-slope interval certified using only a finite sample.

## A mesh of forbidden slope neighborhoods

Fix an integer $h\ge1$ with $(h+1)\varepsilon<1$. Write $\gamma=1-(h+1)\varepsilon$. Assume $4\lambda/\gamma>Q_h$, which holds for every sufficiently large frequency at fixed $h,\varepsilon$. Let $K$ be the smallest index such that $Q_K\ge4\lambda/\gamma$, and let $q=Q_{K-1-h}$. Then

$$
\{t\in[1,2]:\operatorname{dist}(\lambda t,q\mathbb Z)<\gamma\}
\quad\text{consists entirely of bad slopes.}
$$

In particular, every interval of good slopes inside the octave has length at most

$$
\frac{q-2\gamma}{\lambda}
\;\le\;\frac q\lambda
\;<\;\left(\frac4\gamma\right)^{2^{-h}}\lambda^{-1+2^{-h}}.
$$

**Proof.** For a slope in the displayed forbidden set write $\lambda t=kq+u$, with $k\in\mathbb Z$, $|u|<\gamma$. For $n\le K-1-h$ the integer $Q_n$ divides $q$. The normalized prefix coordinates therefore coincide modulo one with $u/Q_n$, all in the real interval between zero and $u/2$. For $n\ge K$, the actual normalized coordinates belong to $[0,2\lambda/Q_K]\subseteq[0,\gamma/2]$. Consequently the prefix and tail together lie in one circular arc of length at most $\gamma/2+|u|/2<\gamma$. The remaining coordinates have indices $K-h,\ldots,K-1$, precisely $h$ points.

When normalized translations range over the circle, each exceptional point hits $H$ on a set of translations of length $\varepsilon$. For the prefix and tail, the translations producing a hit belong to the difference of $H$ and their containing arc, of length at most $\varepsilon+\gamma/2+|u|/2$. The total measure of successful translations is at most

$$
(h+1)\varepsilon+\frac{\gamma+|u|}{2}
=1-\frac{\gamma-|u|}{2}<1 .
$$

This gives a positive measure of avoiding translations, including at the octave endpoints if they obey the distance condition. The complementary components of the forbidden mesh on the full real slope line have length $(q-2\gamma)/\lambda$, which also bounds intervals after restriction to $[1,2]$. Here $q\ge2\ge2\gamma$ for $\varepsilon\ge0$. Finally $K\ge h+1$, $Q_{K-1}<4\lambda/\gamma$, and $q=(Q_{K-1})^{2^{-h}}$. These facts give the last inequality.

For every fixed $0<\varepsilon<1/2$, $h=1$ forces the largest good interval to have length $O_\varepsilon(\lambda^{-1/2})$. For $0<\varepsilon<1/3$, $h=2$ improves the exponent to $3/4$. Each further admissible $h$ gives the exponent $1-2^{-h}$. No optimality of these exponents is claimed.

## Finite rational phase demands do not have a common frequency

Fix $0<\varepsilon<1/2$. For each rational slope $s\in[1,2]$, let $C_s\subseteq\mathbb N_{>0}$ be the positive integer frequencies for which the periodic arc $(0,\varepsilon)$ blocks every translation at $s$. The finite signed-slope interpolation theorem gives an unbounded intersection for every finite subfamily of the $C_s$. Yet

$$
\bigcap_{s\in\mathbb Q\cap[1,2]} C_s=\varnothing .
$$

Indeed, at any positive integer frequency $f$, choose $k$ least with $2^k\ge f$. Then $s=2^k/f\in[1,2]$ is rational, with reduced denominator at most $f$. Each coordinate normalizes to $2^{k-2^n}$, either an integer or a number at most $1/2$. Their residues lie in one semicircle, so the arc of length $\varepsilon<1/2$ misses some translate. In particular, requiring success simultaneously at all rational octave slopes of reduced denominator at most $D$ forces $f>D$.

Thus the integer-frequency family directly realizes the finite-intersection property with empty total intersection. For an exhausting nested sequence of these denominator test sets the frequencies must tend to infinity. The mesh estimate then forces the maximum length of every good-slope interval to tend to zero. The finite-union cost in the octave criterion permits many distinct arcs within a period.

## The cost of taking a high frequency with several arcs

Suppose the hole is a union of $m$ arcs of summed lengths $\varepsilon$ per normalized period, and it blocks every translation at every slope in $[1,2]$. For any $\lambda\ge2$ and any integer $h\ge1$ with $(h+1)\varepsilon<1$, its interval count obeys

$$
 m>\tfrac12\bigl(1-(h+1)\varepsilon\bigr)\lambda^{2^h-1}.
$$

Take $q=Q_j$ largest among the denominators at most $\lambda$. Then $q\le\lambda<q^2$. The first multiple $kq$ at least $\lambda$ is less than $\lambda+q\le2\lambda$, so $s=kq/\lambda$ is an octave slope. At this slope, all indices through $j$ have residue zero. The next $h$ indices contribute at most $h$ point residues. All remaining indices lie in the arc from zero to

$$
 d=\frac{2\lambda}{Q_{j+h+1}}
 =\frac{2\lambda}{q^{2^{h+1}}}
 <2\lambda^{1-2^h}.
$$

Each exceptional point hits the holes on a translation set of measure at most $\varepsilon$. For the remaining arc, enlarging each hole arc on one side by $d$ gives translation measure at most $\varepsilon+md$. Hence $1\le(h+1)\varepsilon+md$, proving the bound. It applies to the stated period even when the mask also admits a smaller fundamental period. Its dependence on $\lambda$ supplements the period-independent obstruction in PeriodicObstruction.md.

The Lean declaration `Erdos120.SharpSemicircle.rational_slope_escapes` now proves a stronger rational-slope obstruction for every positive real period. A sufficiently close rational approximation from above to the resonant slope preserves failure after using the slack between the proposed width and one half. Quantitative denominator and component bounds above are separate written arguments.
