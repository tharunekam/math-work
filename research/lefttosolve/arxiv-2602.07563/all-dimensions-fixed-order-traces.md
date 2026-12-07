# Uniform fixed-order cumulant and numerator trace bounds in all dimensions

Let \(1\le k\le m,n\), let \(C\) be the minimum cost of a size-\(k\) matching of the independent unit-rate exponential board, and set \(R=mn/k\). For each positive integer \(r\) there exists \(B_r<\infty\), independent of the three dimensions, such that
$$
                 |\kappa_r(RC)|\le B_r k .
$$
Consequently the order-\(r\) power trace of the numerator matrix is strictly positive for all \(m,n\ge k\) once \(k>K_r\). The threshold depends on \(r\). The proof uses the original death queue from Wästlund's Theorem 8 and the trace identity. It does not use the saturated residual representation.

## The queue and its polynomial sources

Number the stages by \(s=m-i\), with \(i=1,\ldots,k\), so \(s\) decreases from \(m-1\) through \(m-k\). There is one particle initially, an original stage clock of rate \(s\), and a rate-one clock for each live particle. A particle death decreases the population \(q\) by one. A stage departure adds one particle in the next stage, or absorbs the chain if the completed stage is the last one. The reward rate in stage \(s\) is \(w_s q\), with
$$
 w_s=\frac{mn}{k(n-k+m-s)}.
$$
When the last stage has \(s=0\), it runs to extinction with no further births. In that case \(w_0=1\). All positive stage horizons and particle lifetimes are independent. One can use the same argument for any real deterministic stage profile satisfying \(|w_s|\le v_s=m/(m-s)\), including \(|w_0|\le1\) at the infinite endpoint. The matching weights satisfy this bound because \(ni\le k(n-k+i)\). The trace conclusion below refers to the matching weights.

Suppose \(s\ge1\) is an actual stage. Allow any initial population \(q\ge0\) at this stage, even outside the physical starting trajectory. Denote the cumulant of order \(j\) of its remaining reward by \(c_j(s,q)\). It is polynomial in \(q\) of degree at most \(j\). Indeed the \(q\) initial contributions are independent and identically distributed conditional on all future stage horizons, and are then independent of future birth contributions. Group equal initial labels in the raw moments, then apply the moment-cumulant polynomial. The finite number of events for fixed initial \(q\) and finite exponential holding scales ensure all moments and a transform germ at zero. At a final stage \(s=0\) one has \(c_j(0,q)=q(j-1)!w_0^j\) exactly.

For the generator \(L\), write \(-L c_j=T_j\), \(P_j=T_j/s\) at positive stages. Then \(T_1=w_s q\). For \(j\ge2\),
$$
 T_j(x)=\sum_{x'}\operatorname{rate}(x,x')
 \sum_{\substack{\pi\in\mathcal P([j])\\|\pi|\ge2}}\;
 \prod_{B\in\pi}\big[c_{|B|}(x')-c_{|B|}(x)\big].
 \tag{1}
$$
This follows from the first-event equation \(0=u w_s q+\sum_{x'}\operatorname{rate}(x,x')[\exp(K(x';u)-K(x;u))-1]\), where \(K\) is the conditional log-transform. For each positive stage \(P_j(s,q)\) is a polynomial of degree at most \(j\), directly from \(-L c_j\) and the degree bound for \(c_j\). Absorption has all cumulants zero. Up to absorption or entry into the last stage \(s=0\), the occupation identity is
$$
 c_j(x)=E_x\left[\int T_j(S,Q)\,dt+c_j(\text{boundary})\right].
 \tag{2}
$$
The second term equals zero upon ordinary absorption. Finite jump count and integrability justify this identity for signed sources.

Set \(\theta_s=v_s/s=m/[s(m-s)]\le2\), \(y_s(q)=\theta_s q\), and \(H_s=1+\sum_{a=m-s}^k1/a\). On positive stages \(v_s\ge1\) and both \(v_s,H_s\) increase with \(s\). We will show, with finite constants and nonnegative integer exponents depending only on \(j\),
$$
 |P_j(s,q)|\le A_j H_s^{a_j}(1+y_s(q))^{b_j},\qquad
 |\nabla_q^+c_j(s,q)|\le G_j H_s^{a_j+1}(1+y_s(q))^{j-1}.
 \tag{3}
$$

## Conditional factorial moments given tagged survival

Add one tagged initial particle to the queue starting at \((s,q)\), coupling all other particles and every stage horizon identically. It reaches the start of positive row \(t\le s\) with probability \(p_{s,t}=(t+1)/(s+1)\). Conditional on that survival the intervening independent \(\operatorname{Exp}(a)\) horizons, \(a=t+1,\ldots,s\), are independently tilted to \(\operatorname{Exp}(a+1)\). This follows by multiplication by the tag's conditional survival probability \(\exp(-\sum_a L_a)\). The next row's horizon \(L_t\) stays independent of the tag event and all entry populations.

The following bounds cover conditioning on tag survival (\(c=1\)) and no conditioning (\(c=0\)). If a particular other particle started in row \(d\), its conditional probability of reaching \(t\) is \((t+c+1)/(d+c+1)\). For any collection of \(p\) distinct such particles, let \(e_a\le p\) be the number requiring survival through row \(a\). Averaging their independent personal clocks gives a joint survival probability divided by the product of individual survival probabilities equal to
$$
 \prod_{a=t+1}^s \frac{(1+1/(a+c))^{e_a}}{1+e_a/(a+c)}
 \le \exp\left(\frac{p^2}{2}\sum_{a=1}^\infty a^{-2}\right)\le e^{p^2}.
$$
Use \(\log(1+x)\le x\), \(\log(1+x)\ge x-x^2/2\) for \(x\ge0\), and \(\sum_{a\ge1}a^{-2}<2\). No independence of the surviving *other* particles conditional on tag survival is assumed.

With \(Q_t\) the other population at row entry,
$$
 \lambda_c=q\frac{t+c+1}{s+c+1}
        +(t+c+1)\sum_{d=t}^{s-1}\frac1{d+c+1},\qquad
 E[(Q_t)_{\underline p}\mid c]\le e^{p^2}\lambda_c^p .
$$
The second expression follows by summing joint survival probabilities over ordered distinct particle tuples. The \(s-t\) new births enter rows \(s-1,\ldots,t\), including the birth on entry into \(t\). For \(s=t\), that sum is empty. For \(t\ge1\),
$$
 \theta_t\lambda_c\le 3y_s(q)+3v_t\log(s/t)
       \le3y_s(q)+6(1+\log(s/t)).
$$
For the second inequality, \(v_t\le2\) at \(t<m/2\), whereas \(v_t\log(s/t)\le[m/(m-t)](s-t)/t\le2\) at \(t\ge m/2\). The first inequality uses \(v_t\le v_s\) and the harmonic integral bound.

Define \(D_p=\sum_{i=0}^p\binom pi\sum_{a=0}^i S(i,a)\,2^{i-a}\), with \(S(i,a)\) the Stirling numbers of the second kind. Since \(\theta_t\le2\), the falling-factorial expansion gives the following useful uniform estimate:
$$
 E[(1+\theta_t Q_t)^p\mid c]\le
 J_p(1+y_s(q))^p(1+\log(s/t))^p,\qquad J_p=e^{p^2}D_p7^p .
 \tag{4}
$$

## Propagating a one-particle difference

If a degree-\(r\) polynomial \(P(q)\) obeys \(|P(q)|\le A(1+\theta q)^b\) at all \(q\in\mathbb N_0\), \(0<\theta\le2\), Lagrange interpolation at \(0,L,\ldots,rL\) with \(L=\lceil1/\theta\rceil\) gives
$$
 |P(q+1)-P(q)|\le A E_{r,b}\theta(1+\theta q)^{r-1},
 \qquad E_{r,b}=(1+3r)^b r(r+2)^{r-1}2^r/r!.
 \tag{5}
$$
Indeed \(\theta L\le3\), \(1/L\le\theta\); each differentiated nodal numerator on \([q/L,(q+1)/L]\) is bounded by \(r[(r+2)(1+\theta q)]^{r-1}\), and the inverse nodal denominators sum to \(2^r/r!\).

Apply (2) to the tag coupling. While the extra particle lives, the integrand difference equals \(\nabla_q^+ T_r(t,Q)\), and otherwise it vanishes. The other population can only decline during a stage. Thus (4), (5), the independent row duration of mean \(1/t\), and \(H_t\le H_s\) show that the gradient is bounded by
$$
 (r-1)!+
 A_r E_{r,b_r}J_{r-1}H_s^{a_r}(1+y_s(q))^{r-1}
 \sum_{t=\max(1,m-k)}^s p_{s,t}\theta_t(1+\log(s/t))^{r-1}.
$$
The first term covers the boundary gradient if \(s=0\) is reached; for \(m>k\) it can be omitted. To bound the sum for exponent \(p\), use \(p_{s,t}\theta_t\le2v_t/s\). Terms \(t<s/2\) have \(v_t\le2\) and total at most \(4\int_0^1(1+\log(1/x))^p dx\), by the declining right-endpoint sum. For \(t\ge s/2\), the logarithmic factor is bounded by \((1+\log2)^p\). If \(s\le m/2\), the sum of \(2v_t/s\) there is at most 4. Otherwise it is at most \(4\sum_{a=m-s}^k 1/a\). Hence the sum is at most \(U_p H_s\), where
$$
 U_p=4\int_0^1(1+\log(1/x))^p dx+4(1+\log2)^p .
$$
This proves the second part of (3) from the first part, for instance with \(G_r=(r-1)!+A_r E_{r,b_r}J_{r-1}U_{r-1}\).

## Closing the Bell induction

For \(r=1\), \(|P_1|\le y_s\). Given (3) below order \(r\), take \(A=\max_{j<r}(1,A_j,G_j)\), \(a=\max_{j<r}(a_j+1)\) and \(b=\max_{j<r}(1,b_j,j)\). The pending-death change of \(c_j\) is bounded by \(A H_s^a(1+y)^b\) whenever \(q>0\). The stage departure has a deterministic destination given the current state, so its change \(\Delta_j\) satisfies exactly
$$
 \Delta_j=-P_j(s,q)+(q/s)\,[c_j(s,q)-c_j(s,q-1)].
$$
The second term is zero at \(q=0\). This identity also holds when the destination is ordinary absorption or a terminal infinite-horizon stage. Since \(q/s\le y\), the stage change is bounded by \(2A H_s^a(1+y)^{b+1}\). In (1) the normalized rates are \(q/s\) and one. Thus the first part of (3) follows, for example with \(a_r=ra\), \(b_r=r(b+1)+1\) and \(A_r=2\operatorname{Bell}(r)(2A)^r\). The tag argument then supplies \(G_r\), completing the induction.

## Uniform starting-state bound and pole budget

For \(m\ge2\), start at \((m-1,1)\), with \(y_{m-1}(1)\le2\). Use (4) without a tag, with \(s=m-1\), to average the absolute sources in (2). For \(t=m-i\ge1\), \(H_t\le2+\log(k/i)\) and \((m-1)/t\le2k/(k+1-i)\). The latter follows by monotonicity in \(m\): if \(m=k\) use \(k+1-i\le2(k-i)\), and if \(m>k\) use \(m\ge k+1\). The sum over positive stages is at most
$$
 A_r J_{b_r}3^{b_r}
 \sum_{i=1}^k(2+\log(k/i))^{a_r}
         (1+\log(2k/(k+1-i)))^{b_r}=O_r(k).
$$
Indeed Cauchy–Schwarz separates the two endpoint powers, and each sum of squares is at most \(k\int_0^1(c+\log(1/x))^{2j}\,dx<\infty\) times the corresponding constant independent of all dimensions. A square-side boundary at \(s=0\) contributes at most \((r-1)!k\), since its entry population is at most \(k\). At \(m=1\), \(k=1\) and the initial state itself is that boundary. This proves the announced bound, also for all signed stage profiles specified above.

For the matching profile the denominator scales of the original queue are
$$
 \alpha_{i,h}=\frac{mn h}{k(n-k+i)(m-i+h)}\ge h/k,
 \qquad 1\le h\le i\le k .
$$
Retain \(h\ge\lceil k/2\rceil\). There are at least \(k^2/8\) such pairs (sum \(k-h+1\)), each with \(\alpha_{i,h}^r\ge2^{-r}\). The determinant ratio gives
$$
 \operatorname{Tr}C_{\rm num}^r
 =\sum_{i,h}\alpha_{i,h}^r-\kappa_r(RC)/(r-1)!
 \ \ge\ 2^{-r-3}k^2-B_r k/(r-1)! .
$$
In particular \(k>2^{r+3}B_r/(r-1)!\) suffices. The constants obtained by this elementary interpolation argument grow rapidly with \(r\); all-order positivity for an individual matrix remains open.
