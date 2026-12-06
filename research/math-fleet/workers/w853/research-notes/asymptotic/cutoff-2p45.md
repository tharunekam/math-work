# Shifted Toeplitz columns improve the cutoff to \(2^{45}\)

The conclusion of cutoff-2p48.md, with lower log gap \(L/(256n^2)\), holds for every \(n\ge2^{45}\). The finite deletion-ratio lemma assumes only \(n\ge2^{40}\). The scale continuation in the preceding note still closes since \(495\sqrt{30}/\sqrt n<0.001\). Its overlap and drift estimates hold at the smaller dimension as well. Its regimes \(L\ge30n^2\) and \(\tau\ge10^6\) need no change.

Write \(a=\max_j|u_{j+1}-u_j|\), \(V=\sum_d|\delta_d|\le n\tau\). The natural part of the difference of \(1/u_j=\sum_i (A_t)_{ij}u_i\) between adjacent columns is at most \(\sum_i u_i\le2.7\). In the changed part shift the row index by one: the common kernel \(\delta_{|i-j|}\) multiplies \(u_{i+1}-u_i\) for \(0\le i\le n-2\). The two unmatched boundary terms have total absolute value at most \(2(2.7/n)\|\delta\|_\infty\le5.4z\). Thus the changed part is bounded by \(5.4z+2Va\). Multiplying by \(u_j u_{j+1}\) and using \(\tau/n=z/\sqrt n\) proves
\[
 a\le \frac{(2.7)^2(2.7+5.4\sqrt{30})}{1-14.58\sqrt{30}/\sqrt n}\,n^{-2}
     <236/n^2 .
\]
This estimate holds throughout \(L<30n^2\) independently of \(\tau\).

Use \(H=1+4\tau\) as before. Adjacent scaled columns have 1-norm difference at most \((7.3H+638)/n\), by the raw term with multiplier \(2.7^2/n^2\) and the scale term with total multiplier at most \(2.7n\). The centered column expansion of the preceding note now gives
\[
 |\Delta r^*|\le[2.7\cdot236\cdot2610+
               (2.7)^2\cdot5520(7.3H+638)]n^{-4}
       \le(294000H+27500000)n^{-4}.
\]
The natural-gradient term has adjacent difference \(|\Delta(dW)|\le[108+2(2.7)^3\cdot236]/n^3<9410/n^3\). Use the same positive quadratic term and primitive cancellation as before. The negative derivative error divided by \(L/n^2\) is at most
\[
 \frac{19100+9410+27500000+294000\cdot4000001}{2^{45}}
 < 11/256.
\]
The capacity comparison finishes the proof. This sharpens the all-large range; orders above the verified finite range and below \(2^{45}\) still require proof.
