# Effective index bounds for two rank-five Chebyshev fibers

On each triple $(a,b,c)=(4,21,1398037),(8,517,79712049029)$, write $A=abc$, $X=Ax$, $Y=Ay$. The integral model is $E:Y^2=(X+ab)(X+ac)(X+bc)$. We use the exact five rational points in rows 2 and 5 of the [rank input](https://github.com/tharunekam/math-work/blob/23b9af2323b737eab054b988c3265ef93e64f81e/research/math-fleet/workers/w122/mo-511399/harmonic-three-inputs/cheby-small-rank.jsonl), with ranks $[5,5]$ and the independent Kummer checks in the companion work.

Let $D$ be the index of these five points in the free Mordell–Weil lattice. With $DP=\sum m_iP_i+T$ for any rational point $P$ with positive integral $X$,
$$D<10^{51},\qquad 2T=O,\qquad \max_i|m_i|<10^{50}\sqrt{\log X+40},\qquad \log X<10^{173}.$$

For the model discriminant $\Delta$ and $e_p=v_p(\Delta)$, put $F=\prod p^{e_p\bmod12}$ and $R=\prod_{e_p\not\equiv0\bmod12}p$. Then $F\le|\Delta_{\min}|\le\Delta$ and $R\mid N$ by reduction of discriminant valuations modulo 12. Trial division proves all primes in the attached complete factorization. Exact arithmetic gives $R^{30}>\Delta^{11}$ and $F>10^{37}$ on both curves. Thus $\sigma<30/11$ and $\log|\Delta_{\min}|>37(11/5)$. For the latter inequality, the exponential series has $e<11/4$ (bound the tail from $1/4!$ by a geometric series of ratio $1/5$) and $(11/4)^{11}<10^5$. Reusing $\log(10)<7/3$ from [the rank-five bound](./Bounds.md), one has $0<\log(104613\sigma^2)<14$. Petsche's Theorem 2 gives $\hat h>10^{-18}$ for every nontorsion point. [Petsche, Theorem 2](https://nyjm.albany.edu/j/2006/12-16p.pdf)

In the same height normalization, the duplication coefficient bound is $C<10^{51}$, hence $\log C/3<40$. The five abscissa numerators and denominators are all less than $10^{18}$ in magnitude, giving $\sqrt{\hat h(P_i)}<8$. The identical five-dimensional packing, Hadamard and Cramer estimates of [the earlier proof](./Bounds.md) give the claimed index and coefficients. Torsion is exactly $E[2]$ by the three visible roots and the reduction orders $(8,36)$ at $(5,29)$ on the first curve, $(8,12)$ at $(5,7)$ on the second.

For the short variables $z=9X+3a_2$, $w=27Y$, the two short cubic discriminants satisfy $0<\delta<10^{84}$, $|a'|<10^{30}$. Thus $\sqrt{\delta}<10^{42}$, $\log\delta<196$ and the Hajdu–Herendi constants of [the earlier proof](./Bounds.md) satisfy $c_1<10^{52}$, $c_2<10^{66}$. The initial bound follows from $\log z\le5\cdot10^{64}c_1\log c_1(c_1+\log c_2)<10^{173}$. [Hajdu and Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf)

Run **node verify-chebyshev.mjs** to reproduce **chebyshev-result.json**. The calculation checks every input point on its monic curve and all of the finite arithmetic used above.
