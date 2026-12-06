# Regenerating at the largest macroscopic prime

Let \(Y=\sum_p B_pw(p)\), \(w(p)=\log(p/(p-1))\), for independent bits of means \(1/p\). Assume its CDF has finite derivative \(L>0\) at \(y\), equivalently the ordinary totient-ratio CDF has finite positive derivative at \(x=e^{-y}\). Put \(\alpha=30/43\), \(H=1/h\). Use the linear prefix \(m=\prod_{p\le H}p^{B_p}\), \(Y_H=\sum_{p\le H}B_pw(p)\), and condition on \(Y_H\in y+hI\) for a fixed bounded interval \(I\) of positive length.

Write the selected primes of \(m\) in descending order \(p_1>p_2>\cdots\). Set \(p_0=H\), \(t_i=(\log p_i)/\log H\), \(t_0=1\), and \(u_i=t_i/t_{i-1}\). If a required prime is missing the corresponding test product is zero. For each fixed \(j\ge1\) and continuous functions \(g_i\) compactly supported in \((\alpha,1)\),
\[
 \mathbb E\left[\prod_{i=1}^j g_i(u_i)\ \middle|\ Y_H\in y+hI\right]
 \longrightarrow\prod_{i=1}^j\int_\alpha^1g_i(u)\,du.                 \tag{1}
\]
Thus the joint law on the sector where every successive log-prime ratio exceeds a fixed \(\rho>\alpha\) is the ordinary restriction of \(j\) independent uniforms, in the interior of the stated range. No assertion of a full Poisson law below the stopping barrier is needed.

## Removing the late tail in a smooth coarse window

For a scale \(Q\to\infty\) let \(K\) be a fixed smooth compactly supported function on \(\mathbb R\), and take a cutoff \(P\) within fixed positive multiples of \(Q\). Write \(S=\sum_{p>P}B_pw(p)\) and \(Z=Y-S\). Then
\[
 \mathbb E|K(Q(y-Y))-K(Q(y-Z))|=O_K(1/(Q\log Q)).                      \tag{2}
\]
Indeed \(\Pr(|Z-y|\le r)\ll_y r+1/Q\) uniformly in \(r\ge0\): independently suppress \(P<p\le Q^2\), which has probability bounded below, and restrict the post-\(Q^2\) tail to at most \(1/Q\), an event of probability tending to one. Use the local upper derivative bound for the full law, and enlarge its constant for large \(r\). The support and Lipschitz bound give the left side of (2) at most \(C_K\mathbb E[\min(QS,1)(S+1/Q)]\). By the elementary prime tail estimates \(\mathbb ES\ll1/(Q\log Q)\) and \(\mathbb ES^2\ll1/(Q^2\log Q)\); this proves (2). Hence an upper void on any subset of \(p>P\) factors from a smooth coarse window and an arbitrary bounded lower-bit test, with absolute error \(O_K(1/(Q\log Q))\). A dyad of such upper primes is occupied in that window with the same error bound: its unconditional occupancy is \(O(1/\log Q)\).

## Induction on the number of ratios

It suffices first to use a smooth compactly supported nonnegative weight \(f(H(Y-y))\) instead of the sharp window, and smooth \(g_i\). The unnormalized assertion has leading value \(Lh(\int f)\prod_i\int g_i\). It holds at \(j=0\) by the derivative hypothesis. Formula (2) allows the full or the linear-prefix version for each such bounded statistic.

Take a smooth nonnegative dyadic partition \(\sum_d\beta(p/Q_d)=1\), \(Q_d=2^d\), where \(\beta\) is supported in a fixed compact subset of \((0,\infty)\); then \(\int\beta(v)\,dv/v=\log 2\). Only \(Q_d\) with \(\log Q_d/\log H\) in a fixed compact subset of \((\alpha,1)\), up to \(O(1/\log H)\), can contribute. Denote this coordinate by \(u\). The [whole-configuration Palm kernel](cross-accuracy-palm-reset-model.md) extends by integration or approximation to the smooth test \(f\). Its reweighted fine dyad contributes \(h(\int f)/\log Q_d\) times the coarse functional \(Q_d\mathbb E[A\,K(Q_d(y-Y))]\), with \(K(s)=\beta(1/s)/s\), and uniform \(o(h/\log Q_d)\) error. Uniformity follows from the fixed strict exponent margins, the same fixed partition shape, and boundedness of the residual test \(A\).

Here \(p\) is to be the largest prime up to \(H\). Choose fixed \(0<c_1<c_2\) so the dyad support and \(Q_d\) all lie in \([c_1Q_d,c_2Q_d]\). Excluding a second residual mark in this enlarged dyad costs \(O(h/\log^2Q_d)+o(h/\log Q_d)\) by the Palm kernel and (2), with cutoff \(c_1Q_d\) (move that constant slightly down at endpoints if necessary). For this error the larger-prime void and remaining bounded tests may be dropped. On the complement the order constraint is just a void on \((c_2Q_d,H]\). The remaining \(j-1\) descending primes up to \(p\) are exactly the descending primes up to \(Q_d\). Replacing \(p\) by \(Q_d\) in the two adjacent log-ratio tests costs \(o(1)\) uniformly by continuity; the other ratios do not change. After these replacements the remaining test depends only on primes at most \(Q_d\). By (2), the larger-prime void factors with probability
\[
 \prod_{c_2Q_d<p'\le H}(1-1/p')=(1+o(1)){\log Q_d\over\log H}.
\]
Now apply the induction hypothesis for \(j-1\) at accuracy \(Q_d^{-1}\) with the fixed smooth coarse window \(K\) reflected in the origin. Its integral is \(\log2\). The dyad contributes
\[
 {Lh(\int f)\over\log H}\ g_1(u)\,(\log2)\prod_{i=2}^j\int g_i
 +o(h/\log H)
\]
uniformly over these dyads. Summing is a Riemann sum for \(\int g_1\). This proves (1) for smooth tests. Sandwich the initial interval by smooth functions and use the ordinary derivative to pass to a sharp window and its conditional normalization. The same applies after replacing \(Y\) with \(Y_H\) by (2).

## Entropy gain

For a fixed depth \(J\) consider successive successful steps \(u_i>\rho\), \(\alpha<\rho<1\), stopping at the first failure. Deleting any such prefix of \(j\le J\) largest primes leaves an Euler ratio within \(O_{I,J,x}(H^{-t_j})\) of \(x\), with \(t_j>\rho^J\). At a nonattained rational \(x=A/D\), rational separation gives remaining denominator \(\gg H^{t_j}\). At an arbitrary finite positive derivative centre the [moving-cylinder argument](conditional-prefix-entropy.md) gives \(\gg H^{t_j}/\log H\): specify that remaining pattern through \(H^2\), which costs \(\gg 1/(m_{\rm rem}\log H)\), independently control the later tail, and use the local \(O(H^{-t_j})\) mass. This also gives the baseline \(j=0\). Consequently each successful step increases the resulting lower floor on \(\log m/\log H\) by \(2t_i-t_{i-1}>0\), up to one \(o_J(1)\) final error. Taking smooth minorants of the indicator of \((\rho,1)\) in (1) gives
\[
 \liminf\mathbb E\!\left[\frac{\log m}{\log H}\,\middle|\,Y_H\in y+hI\right]
 \ \ge\ 1+\sum_{i=1}^J
       \left(\int_\rho^1u\,du\right)^{i-1}
       \int_\rho^1(2u-1)\,du.
\]
Let \(J\to\infty\) and \(\rho\downarrow\alpha\). The lower bound is
\(1+2\alpha(1-\alpha)/(1+\alpha^2)=1+780/2749\). By the exact identity \(-\log\Pr(m\mid E_H)=\log m-\log H+\log\log H+O(1)\) along this window, the conditional Shannon entropy divided by \(\log H\) has lower limit at least \(780/2749=0.28373954\ldots\). 

## A two-prime reward at the first stop

Take \(1/2<c_1<c_2<\rho<1\), with \(c_2>15/28,\ \rho>\alpha,\ c_1>\alpha\rho\).
At the stopping scale write \(N_1,N_2\) for the counts in \((c_1,c_2],(c_2,\rho]\) respectively. Put \(\lambda=\log(\rho/c_2)\). The [two-prime transfer](two-prime-directional-transfer.md) gives, in any fixed bounded interval or smooth coarse test, limiting conditional probabilities
\[
 A=\rho-c_2(1+\lambda),\qquad B=(c_2-c_1)\lambda
\]
for the two disjoint events
\[
 \{\text{no mark above }\rho,\ N_2\ge2\},\qquad
 \{\text{no mark above }\rho,\ N_2=1,\ N_1\ge1\}.
\]
Here the cutoff is linear, and 'above' ends at exponent \(1\). To pass from the sector formula with upper endpoint \(b<1\), the omitted conditional probability of an occupied dyad \(Q<p\le2Q\), \(H^b/2<Q\le H\), is \(O(1/\log Q)\), uniformly for \(b\) near \(1\). For a bounded fine hit, clear the designated bit. For each fixed residual, the required primes lie in an interval of length \(O(1+hQ^2)\), hence their summed odds are \(O(hQ/\log Q)\) by the uniform short-interval prime upper bound (or Brun--Titchmarsh, as \(b\) is near \(1\)). The residual lies within \(O(1/Q)\) of \(y\), of probability \(O(1/Q)\) by the derivative bound; restoring a zero bit costs at most a fixed factor. This gives \(O(h/\log Q)\) before conditioning. Summing dyads above \(H^b\) costs \(O(\log(1/b)+1/\log H)\). Equation (2) gives the transfer between the full and linear prefix for smooth windows. Endpoint minorants and majorants handle a sharp fine interval.

If the successful high-prime chain has reached scale \(P\), the remaining ratio is within \(O_J(1/P)\) of \(x\). On the first event delete two primes with exponents at least \(c_2\) relative to \(P\); the remaining ratio is within \(O_J(P^{-c_2})\), so its moving-cylinder denominator is \(\gg_J P^{c_2}/\log H\). The total remaining denominator before these two deletions is therefore at least \(P^{3c_2-o_J(1)}\). On the second event the same reasoning gives \(P^{c_2+2c_1-o_J(1)}\). Consequently the mean reward beyond the previous stopping floor, in units of \(\log P\), is at least
\[
 \Delta=A(3c_2-1)+B(c_2+2c_1-1).
\]

The same reward is available after any fixed number \(j\) of preceding successful steps. In the induction proving (1), use the terminal sector estimate as the depth-zero input for an arbitrary smooth coarse window. There is a detail for the replacement of the actual last prime \(p\) by its dyadic scale \(Q_d\). Write the rewarding test on the upper void as
\[
  2(c_2-c_1){\bf1}_{N_2\ge2}
 +(c_2+2c_1-1){\bf1}_{N_2\ge1,\ N_1+N_2\ge2}.
\]
Both indicators increase when the respective count ranges are enlarged. For a lower bound use thresholds \(c_1+\xi,c_2+\xi,\rho-\xi\) at \(Q_d\), including the void above \(\rho-\xi\). As \(p/Q_d\) stays between fixed constants, these counts give qualifying marks at \(p\) with exponents above the original \(c_1,c_2\), and the void gives the original stop. The occupancy exclusion for \([cQ_d,CQ_d]\) already handles the mismatch in the upper endpoint of the void. For fixed depth the strict transfer margins survive all small \(\xi>0\). Apply the sector formula for the shifted thresholds, send \(H\) to infinity, then send \(\xi\) to zero. Continuous success tests with compact support in \((\rho,1)\) keep successful and stopped events disjoint. This proves the needed lower bound even without control of individual count-boundary atoms below \(\alpha\).

Let \(v=(1-\rho^2)/2\). The success gains at depths \(1,\ldots,J\) have total lower limit \(\rho(1-\rho)\sum_{i=0}^{J-1}v^i\). The extra rewards at the first stop at depths \(0,\ldots,J-1\) have total lower limit \(\Delta\sum_{i=0}^{J-1}v^i\), since the reward there is multiplied by the product \(t_i\) of all preceding ratios. Along any path all earlier gains and the single stopping reward telescope from the baseline; if there is no reward the baseline at the last successful step still holds. Send \(J\to\infty\), then \((\rho,c_2,c_1)\to(30/43,15/28,1/2)\) through strict margins. The resulting conditional Shannon entropy satisfies
\[
 \liminf_{H\to\infty}\frac{\operatorname{Ent}(m\mid Y_H\in y+H^{-1}I)}{\log H}
 \ \ge\
 \left.\frac{\rho(1-\rho)+(\rho-c_2(1+\lambda))(3c_2-1)
       +(c_2-c_1)\lambda(c_2+2c_1-1)}
 {1-(1-\rho^2)/2}\right|_{(30/43,15/28,1/2)}
 =0.3072407564\ldots .
\]
The argument applies at every interior finite positive derivative centre and supplies no arithmetic upper bound on this conditional entropy.
