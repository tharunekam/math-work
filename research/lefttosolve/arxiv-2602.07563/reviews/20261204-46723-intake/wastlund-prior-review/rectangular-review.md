# Audit of Wästlund rectangular cumulants and the grouped prefix example

**Verdict.** The two sufficient thresholds in the recovered note hold as ordinary mathematical statements, using Wästlund’s Theorem 8 to identify the queue transform with the matching MGF. The recovered note cites an absent path-counting argument. Its constants follow from the event probabilities in the recovered queue derivation, as shown below. The negative grouped example also checks exactly. Both conclusions concern earlier work. Neither settles the all-size statement, and this review provides no Lean compilation or formal proof.

The input files are [the rectangular argument](../arxiv2602-source/recovered/analytic/rectangular-positive-cumulants.md), [the queue derivation](../arxiv2602-source/recovered/queue/derivation.md), [the prefix calculation](../arxiv2602-source/recovered/analytic/prefix-coefficients.md), [the prior audit of Theorem 8](../arxiv2602-source/recurrence-and-literature.md), and [the registered Lean statement](../arxiv2602-source/recovered/statement.lean). The recovered set has no rectangular-disk companion note or original prefix-check programs. This review reconstructs the estimates and checks the two specified examples directly, without a grid calculation.

## Transform, normalization, and domain

Take integer dimensions \(1\le k\le n\le m\) after transposing if necessary. Write \(M=m-k,\ h_i=n-k+i,\ s=mn/k\), and \(\Phi(u)=\mathbb E\exp(suC_{k,m,n})\). Thus \(u=t/s\) for the original MGF argument \(t\). For \(k\ge2\) both claimed regimes give \(m\ge2k\), so \(M>0\) and every stage horizon has positive rate.

In the Theorem 8 recurrence, \(L_{ij}=F^{(i-j)}_{i,m,h_i}\) has the indices of the first displayed equation in the queue note, including the separate \(j=i\) equation. Multiplication by \(m-j\) is valid throughout this region. Substituting \(P_i(X)=\sum_j L_{ij}X^j/c_j\), where \(c_j=(m-1)\cdots(m-j)\), reversing, and translating as in that note yields
\[
(\nu_i+j-jt/h_i)b_{ij}=\nu_i b_{i-1,j-1}+(j+1)b_{i,j+1},\qquad \nu_i=m-i.
\]
The top-down row solution is unique near \(t=0\). This is exactly the restricted transform of the queue which adds one particle at each stage, loses particles at total rate \(j\), and advances stage at rate \(\nu_i\), while accruing cost \(j/h_i\). Summing the terminal row recovers the matching MGF. The identification uses the published recurrence as quoted in the local audit.

Let \(d=i-j\) count **all** deaths up to the current holding, including any earlier in the same stage. At that holding the total event rate is \(m-d\). Conditional on the event type, the waiting time retains this exponential rate. Its normalized MGF factor is \((1-b_{i,d}u)^{-1}\), with
\[
b_{i,d}=\frac{mn(i-d)}{k h_i(m-d)},\qquad a_i=b_{i,0}=\frac{ni}{kh_i}.
\]
Here \(b_{i,d}\) denotes a scale, distinct from the restricted transform \(b_{ij}\) in the preceding equation. We have \(0\le b_{i,d}\le a_i\le1\) and \(a_k=1\). The no-death path contributes
\[
H_0(u)=P_0\prod_{i=1}^k(1-a_i u)^{-1},\qquad
P_0=\prod_{i=1}^k\frac{m-i}{m}>0.
\]
For \(Q=\Phi/H_0\), the no-death summand is identically 1, while \(Q(0)=1/P_0\). That distinction matters when choosing the logarithm, though the constant has no effect on positive-order coefficients.

## Uniform bound on path ratios

For \(1\le d\le i\) put \(g=d(m-i)/(i(m-d))\). Then \(b_{i,d}=a_i(1-g)\) and \(dM/(im)\le g\le d/i\). Consequently
\[
1-b_{i,d}\ge g\ge \frac{1}{2k},\qquad 0\le a_i-b_{i,d}=a_i g\le d/i .
\]
Set \(R=1+1/(8k)\). The inequality \((1-1/(2k))R^2<1\) gives \(b_{i,d}R^2<1\). Also \(b_{i,d}(R-1)\le1/(8k)\le(1-b_{i,d})/4\), giving \(1-b_{i,d}R\ge3(1-b_{i,d})/4\).

Pair the first holding at stage \(i\) with the corresponding factor of \(H_0\). If \(d=0\), cancel it before evaluating on the larger disk. Otherwise the squared modulus of \((1-a_i u)/(1-b_{i,d}u)\) on \(|u|=R\) has derivative in \(\cos(\arg u)\) with the sign of \(-(a_i-b_{i,d})(1-a_i b_{i,d}R^2)\). The maximum-modulus principle and the boundary value at \(-R\) therefore bound the paired factor by
\[
\frac{1+Ra_i}{1+Rb_{i,d}}\le \exp(R(a_i-b_{i,d}))\le\exp(Rd/i).
\]
One death at stage \(r\) contributes to the first holding only at stages \(i>r\). Its share of all paired factors is at most \(\exp(R\sum_{i=r+1}^k1/i)\le(k/r)^R\le2k/r\), because \(k^{1/(8k)}\le2\).

Here are the remaining factors in the path sum referenced by the recovered note. Index deaths globally by \(q=1,\ldots,D\), and write \(r_q\) for the stage of death \(q\).

| Path factor | Bound and justification |
| --- | --- |
| Death jump \(q\) at \(r=r_q\) | Its probability \((r-q+1)/(m-q+1)\) is at most \(r/M\). |
| Holding immediately after that jump | Its modulus is at most \(1/(1-Rb_{r,q})\le4rm/(3qM)\le2rm/(qM)\). This includes the case of zero survivors. |
| Horizon jump at \(i\) | Write \(D_i=\#\{q:r_q\le i\}\). Its probability divided by the no-death horizon probability is \(m/(m-D_i)\). The product over \(i\) is at most \(\exp(\sum_i D_i/M)\le\exp(kD/M)\), using \(-\log(1-x)\le x/(1-x)\). |

The list of death stages is nondecreasing and uniquely specifies an aggregated event path. The death jump probability already sums over the possible particle identities. Multiplying the bounds, including the paired factors, gives the following bound on the modulus of a path divided by \(H_0\).
\[
\frac{1}{D!}\left(\frac{4e^{k/M}mk}{M^2}\right)^D\prod_{q=1}^D r_q .
\]
The \(D!\) comes from the post-death holdings numbered globally. Enlarging the sum over feasible stage lists to *all ordered* \(D\)-tuples bounds the sum of the products by \((\sum_{r=1}^k r)^D\). The triangle inequality, followed by extending the bounded death count to an exponential series, gives
\[
\sup_{|u|\le R}|Q(u)-1|\le e^X-1,\qquad
X=\frac{4e^{k/M}m k^2(k+1)}{2M^2}\le\frac{48k^3}{m}.
\]
The last inequality uses \(M\ge m/2,\ e^{k/M}\le e<3,\ k+1\le2k\). After cancellation, each remaining denominator has a strictly larger pole radius than \(R\), so \(Q\) is analytic on a neighborhood of this closed disk. The original separate transforms can have a pole at \(u=1\).

## Cauchy estimate, strictness, and endpoints

In both regimes \(X\le48/1024<1/8\). Thus \(e^X-1\le2X\), and the power series for \(\log(1+(Q-1))\) has norm at most \(2X/(1-2X)\le4X\) on the closed disk. For positive integer \(p\),
\[
|p[u^p]\log Q|\le 4XpR^{-p}
\le\frac{4X}{e\log R}
\le18kX\le\frac{864k^4}{m}.
\]
The middle inequalities use \(\sup_{x>0}xR^{-x}=1/(e\log R)\) and \(1/\log R\le8k+1\le9k\). The chosen branch takes the real logarithm at the positive number \(Q(0)\). Near zero, \(\log\Phi=\log H_0+\log Q\) with the real-at-zero choices. Consequently
\[
\frac{s^p\kappa_p(C_{k,m,n})}{(p-1)!}
=p[u^p]\log\Phi
=\sum_{i=1}^k a_i^p+p[u^p]\log Q.
\]
For \(m\ge1024k^4\) this is at least \(1-864/1024=5/32>0\), using \(a_k=1\). For \(n=k\), all \(a_i=1\), so \(m\ge1024k^3\) gives a lower bound \(k(1-864/1024)=5k/32>0\). Equality in either dimensional cutoff is covered. For \(k=1\) the minimum of \(mn\) independent rate-one exponentials has rate \(mn\), so \(\kappa_p=(p-1)!/(mn)^p>0\) for all dimensions. With \(k\ge2\) the endpoint \(m=k\) never occurs in the oriented rectangular hypotheses, and \(n=k\) caused no singular division. Transposition gives the claimed versions with \(m\) the larger original dimension. In these regimes \(H_0\) is finite and nonzero on \(|u|<1\) and \(|Q-1|<1\) there, which also directly establishes the requested disk on this restricted parameter set. None of these estimates controls all remaining dimensions.

## Exact scope of the negative prefix example

In the queue, \(Z_i\) is the total particle time accumulated through stage \(i\). With \(Z_0=0\) the scalar cost in the representation is
\[
\sum_{i=1}^k\frac{Z_i-Z_{i-1}}{h_i}
=\sum_{i=1}^k\delta_i Z_i,\qquad
\delta_i=h_i^{-1}-h_{i+1}^{-1}\ (i<k),\quad \delta_k=h_k^{-1}.
\]
All these coefficients are strictly positive. A negative mixed coefficient in the unrestricted joint log MGF rules out the route through nonnegativity of *every* prefix cumulant. The cumulant of a scalar specialization sums all mixed terms of the given total degree with their multinomial factors and weights. The sign of one term therefore leaves the sign of that sum and the scalar zero-free disk undecided. The example is compatible with positive marginals, nonnegative covariances, and the special family with repeated terminal \(Z_m\). Its repeated variable is \(Z_6\) with \(m=7\).

For an independent exact check of the particular grouped obstruction, let \(G_{ij}\) be the future transform at \(m=7\), starting stage \(i\) with \(j\) live, marked by \(xZ_3+yZ_6\) up to and including stage 6. Its backward equation is
\[
(7-i+j-jy-jx\mathbf 1_{i\le3})G_{ij}
=(7-i)G_{i+1,j+1}+jG_{i,j-1},\qquad G_{7,*}=1 .
\]
The term involving \(G_{i,-1}\) is omitted at \(j=0\). Evaluate \(G\) and its first \(x\)-derivative at \(x=0\) by solving this triangular recurrence over \(\mathbb Q(y)\). In the derivative equation the source added to the right-hand side is \(j\mathbf 1_{i\le3}G_{ij}(0,y)\). At the actual initial state \((1,1)\), exact rational arithmetic gave
\[
\frac{\partial_xG_{11}(0,y)}{G_{11}(0,y)}
=\frac{3}{32(3y-7)}+\frac{6}{5(2y-7)}-\frac{11}{8(y-3)}
-\frac{437}{32(y-5)}+\frac{87}{5(y-6)}-\frac{6}{y-7}.
\]
Its \(y^{14}\) coefficient is \(-160262761971231322912755737/68122318582951682301000000000000000\). Multiplication by \(14!\) yields
\[
\kappa(Z_3,\underbrace{Z_6,\ldots,Z_6}_{14})
=-\frac{22917574961886079176524070391}{111742171396932480468750000}.
\]
For general \(p\), the coefficient is \(-(3/224)(3/7)^p+O((1/3)^p)\), by the unique closest simple pole at \(7/3\). This proves eventual negativity in the same mixed family.

The separate \(m=5\) example concerns \(X_{2,2}\) and \(X_{1,4}\), individual customer contributions inside prefix sums. Applying its two-customer backward recurrence with stage horizons of rate \(5-i\) through stage 4, and marking the first variable only during stage 2, also gives the archived \(\kappa(X_{2,2},X_{1,4},\ldots,X_{1,4})=-74740799/6480000000\) with seven repeated copies. That example by itself cannot decide the signs after summing over customers. The \(m=7\) calculation directly supplies the obstruction for the sums.
