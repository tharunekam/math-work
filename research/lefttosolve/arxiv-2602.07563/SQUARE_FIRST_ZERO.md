# The first positive square numerator zero lies at distance of order k⁻² from the first pole

For square size \(k=m=n\ge3\), normalize \(u=z/k\), and let \(r_k\) denote the least positive real zero of the matching recurrence numerator. Then
\[
 1+\frac1{3k(k-1)}<r_k<1+\frac1{k(k-2)}.
\]
The latter endpoint is a genuine simple second pole and is the smallest denominator pole above 1. In particular \(r_k\to1\) and \(r_k-1=\Theta(k^{-2})\). Every proposed common numerator disk of constant radius strictly above 1 fails for sufficiently large square boards. This controls positive real zeros; it leaves the all-rank zero-free **open unit disk** conjecture unresolved.

## Between the first two poles

Use the W08 square queue and the W24 terminal normalization. Put \(v=u-1\), \(w=(1-u)^{-1}=-1/v\), \(p_0=(k-1)!/k^{k-1}\). The continued rational matching transform equals
\[
 \Phi(u)=p_0 w^{2k-1}S_k(v),\qquad S_k(v)=\sum_{d=0}^{k-1}P_{k-1,d},
\]
where \(P_{i,0}=1\), entries outside \(0\le d\le i\) vanish, and for \(1\le d\le i<k\)
\[
 x_{i,d}P_{i,d}=P_{i-1,d}+\frac{i-d+1}{k}P_{i,d-1},\qquad
 x_{i,d}=1-\frac di-\frac{d(k-i)}{ikv}.
\]
Multiplication by \(v\) makes every \(P_{i,d}\) analytic at zero, with \(P_{i,d}(0)=0\) when \(d>0\). Thus \(S_k(0)=1\). In the standard matching denominator the pole candidates on this scale are \(1+ab/[k(k-a-b)]\) for \(a,b\ge0,\ a+b<k\). Its first pole has multiplicity \(2k-1\), and the next candidate is \(1+v_2\) with \(v_2=1/[k(k-2)]\), from \((a,b)=(1,1)\) alone. In queue coordinates this is \(i=k-1,d=1\). All other entries are finite at \(v_2\) up to that node. Each positive real \(v\) strictly between 0 and \(v_2\) gives a real continuous \(S_k(v)\).

At \(v=v_2\), the first-death predecessor coefficients obey \(x_{i,1}=-(k-1)(k-1-i)/i\) for \(1\le i\le k-2\). Consequently \(y_i=P_{i,1}(v_2)\) satisfies
\[
 y_0=0,\qquad
 y_i=-\frac{i}{(k-1)(k-1-i)}(y_{i-1}+i/k).
\]
The factor multiplying the parentheses lies strictly between \(-1\) and zero, so \(-i/k<y_i<0\). In particular the incoming numerator \(b=y_{k-2}+(k-1)/k>1/k\). Its exact value follows by backward substitution:
\[
 b=\frac1k\sum_{j=0}^{k-2}(k-1-j)\binom{k-2}{j}
             \left(-\frac1{k-1}\right)^j
   =\left(\frac{k-2}{k-1}\right)^{k-2}.
\]
In the final row \(x_{k-1,d}(v_2)=1-d\). For \(d\ge2\), the coefficient transmitting the singular part of \(P_{k-1,d-1}\) into \(P_{k-1,d}\) is \(-(k-d)/[k(d-1)]\). The coefficient transmitting the singular part of \(P_{k-1,1}\) into the terminal sum is therefore
\[
 \sum_{j=0}^{k-2}\binom{k-2}{j}(-1/k)^j=(1-1/k)^{k-2}.
\]
Finally \(x_{k-1,1}=(k-2)(v-v_2)/[(k-1)v]\). The exact residue is
\[
 \lim_{v\to v_2}(v-v_2)S_k(v)
   =v_2\,\frac{k-1}{k-2}\left(\frac{k-2}{k}\right)^{k-2}>0.
\]
In particular \(k^2\) times this residue tends to \(e^{-2}\). The one-sided limit of \(S_k\) from the left is \(-\infty\). Since \(S_k(0)=1\), the intermediate value theorem gives a genuine rational-transform zero before \(v_2\); the denominator is nonzero there. For real \(0\le u<1\) the matching MGF is positive, and at \(u=1\) the normalized leading coefficient \(p_0>0\) shows that the ordinary numerator has no zero. Hence \(r_k\) exists and satisfies the strict upper bound.

## A two-sided complex cap at the first pole

The preceding W24 SquareCap theorem treated the part of a disk near the first pole lying inside the conjectured disk. The following sharpening, supplied independently by the root reviewer, covers all complex directions. Suppose \(0<|v|\le1/[3k(k-1)]\) and put \(s=k-i\). Then
\[
 |x_{i,d}|\ge 3ds-1 .
\]
We claim \(|P_{i,d}|\le q_{s,d}=(2/(3s))^d/d!\) by induction first on increasing \(i\), then on increasing \(d\). At \(d=0\) this is equality. Out-of-range terms vanish. The two predecessor ratios, including the terminal coefficient bound \((i-d+1)/k\le1\), sum to at most
\[
 (s/(s+1))^d+\tfrac32 ds\le3ds-1 .
\]
For \(ds\ge2\), use \((s/(s+1))^d\le1\); at \(d=s=1\) the left side is \(1/2+3/2=2\). This proves the claim. Thus \(|S_k-1|\le\sum_{d\ge1}(2/3)^d/d!\le 2/3+(2/9)/(1-2/9)=20/21\), since the tail ratios after degree two are at most \(2/9\). In particular \(|S_k|\ge1/21\). With analyticity at the center, this proves the lower bound on the first real zero as well as a zero-free numerator cap in every complex direction.

The prior W08 queue derivation and endpoint evaluation and W24 square terminal formula already give the first-pole coefficient. The second-pole value, intervening zero and two-sided distance estimate use their recurrence. The transformed values beyond \(u=1\) refer to rational continuation.
