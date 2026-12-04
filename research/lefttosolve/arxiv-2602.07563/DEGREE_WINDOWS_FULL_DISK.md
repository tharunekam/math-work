# Degree-dependent relaxation windows at the four-thirds scale

For an absolute \(C\), every physical board with \(m\ge n\ge k\ge2\) and
\[
        (n-k)/n\le \tfrac1{100}k^{-1/3},\qquad m\ge C k^{4/3}\log(2k)          \tag{1}
\]
has a zero-free transform throughout \(|u|<1\), \(u=kz/(mn)\). This includes \((n-k)/n=0\). Together with the sharper short-surplus Gaussian estimate described at the end, the same conclusion holds uniformly for **all** \(m\ge n\ge k\). The symmetric result follows by transposition.

We refine [the logarithmic-stage proof](LOG_STAGE_FULL_DISK.md) by beginning the smooth approximation and its relaxation interval at a different stage in each degree. All quantities \(L,X,Y,P,g,G,A\) and the physical identities are those of [the stage proof](STAGE_APPROXIMATION_FULL_DISK.md). We use its \(\sqrt{j/d}\) kernel estimate and the weighted comparison from [the common-window proof](COMMON_WINDOW_FULL_DISK.md).

## A moving start for each degree

Set \(K=k^{1/3}\), \(\Lambda=\log(2k)\), \(b=n-k\), and \(\beta=b/n\). We may assume sufficiently large \(k\), \(\theta=k/m\le1/30\), and \(|1-u|\le1/K\); outside this last region, \(|x_j|\ge|1-u|/4\) gives \(d|\gamma_j|S_{j,d}\le C K\). In range (1), the physical degree-one bounds for \(X_{j,1}\) and \(L_{j,1}/j\) are absolute: the \(\beta\le1/2\) case in [the uniform increment proof](uniform-log-rectangle.md) gives \(k|r_j-r_{j-1}|\le C\), with \(L_{j,1}=k r_j\).

Choose small positive absolute constants \(\delta_1,\delta_2\) in that order as specified below. Take
\[
       N=\lfloor \delta_1 K/\Lambda\rfloor,\qquad
       D=\lfloor \delta_2 K/\Lambda^2\rfloor,\qquad
       J_d=\lceil (b+d)K\rceil \quad (1\le d\le D).                           \tag{2}
\]
For large \(k\) both truncation orders grow unboundedly, \(D<J_1/2\), and \(2J_D+2<k/4\): for example \(bK\le k/[100(1-\beta)]\) and \(DK=o(k)\).

In constructing degree \(d\), work on complex neighborhoods of the interval \([\log J_d,\log k]\) in \(\zeta=\log z\), starting from the same initial width \(1/8\), less all previously spent strips. The intervals are nested as \(d\) increases, so lower-degree estimates continue to hold on each new domain. Here \(|z|\ge c J_d\), \(|z|\le2k\), \(\Re z\ge c|z|\), and
\[
 \left|g(z)/z\right|+d\left|G(z,d)/z\right|\le C/K.
\]
Indeed \(b/|z|\le C/K\), \(|1-(n/k)u|\le |1-u|+b/k\le C/K\). As before the backward shift \(\Xi(\zeta)=\zeta+\log(1-e^{-\zeta})\) has displacement at most \(C/|z|\).

In degree \(d\) reserve \(N+5\) strips of width
\[
                        w_d=C_0/J_d+C_1/(dK).
\]
First choose the absolute \(C_0\) so a unit shift costs at most \(w_d/2\), then choose \(C_1\) large enough that \(-G(\cdot,d)\Delta\) has relative-norm operator bound \(1/4\) per strip throughout. In detail, Cauchy's estimate applied to \(f(z)=z h(\zeta)\) bounds \(\|\Delta f\|\) by \(C(1+w_d^{-1})\|f/z\|\), and hence bounds \(\|G\Delta f/z\|\) by \(C(1+w_d^{-1})/(dK)\|f/z\|\). This is at most \(1/4\) for large \(k\). The total strip width over all degrees is at most
\[
         (N+5)(C_0+C_1)(1+\log D)/K,
\]
because \(J_d\ge dK\). Choose \(\delta_1\) small enough that this is less than \(1/16\) for large \(k\). These same choices work for \(0<\delta_2\le1\).

## Approximation and all-orders comparison on the constructed region

Construct the finite Neumann approximations \(\widetilde L_d\) using the relative norm and the same sources as in the logarithmic-stage proof. At degree one, \(B_1=z/(1-z/m)\) has bounded first difference. The Neumann correction after its leading term has relative norm \(O(1/K)\) by the first factor \(G\Delta B_1\); hence its first difference costs \(O((1+w_1^{-1})/K)=O(1)\). At higher degree
\[
       \|\widetilde L_d/z\|\le \frac{C}{dK}\|\widetilde P_d\|,
\]
so \(\|\Delta\widetilde L_d\|\), \(\|\widetilde Y_d\|\), \(d\|\widetilde L_d/z\|\) are all bounded by \(C'\|\widetilde P_d\|\). The analytic source \(P=-Y\Delta L+(1+Y)(e^{-\Delta L}-1+\Delta L)\) therefore has the same absolute scalar majorant as in the two previous proofs. In particular all these coefficient norms and the coefficients of \((1+\widetilde Y)e^{-\Delta\widetilde L}-1\) are bounded by \(C_2^d\). The absolute residual in every difference equation is at most \(k C_3^D 4^{-N}\le\epsilon_k=e^{-c_2 N}\), with an absolute \(c_2>0\), for all sufficiently large \(k\). This follows since \(D=o(N)\).

The degree-\(d\) relaxation interval is now \(J_d<j\le2J_d\). There \(j\gg b+d\), and (10) of the stage proof still gives
\[
 \begin{split}
 J_d(-\log |A_{j,d}|)
   &\ge c\,\frac{J_d d(b+d)}{(b+d+J_d|1-u|)^2}\\
   &\ge c'\,\frac{J_d d}{b+d}
      \ \ge c' dK .
 \end{split}                                                                  \tag{3}
\]
The second inequality uses \(J_d|1-u|\le 2(b+d)\). Define
\[
 \xi_{j,d}=\exp\!\left(-c'K\min\big(1,\max(0,(j-J_d)/J_d)\big)\right).
\]
Each degree's product of homogeneous multipliers from \(i\) to \(j\) is bounded by \(\xi_{j,d}/\xi_{i,d}\) for \(j\ge i\ge J_d\). Also \(\xi_{i-1,d}\le C_4\xi_{i,d}\), since \(K/J_d\le1\). Crucially,
\[
                  \xi_{j,\ell}\le\xi_{j,d}\qquad(\ell\le d),
\]
as \(J_\ell\le J_d\). A lower-order discrepancy therefore decays at least as soon as the current order's discrepancy.

For completeness set \(E_{j,d}=k^{-5d}|L_{j,d}-\widetilde L_d(j)|\) for \(j\ge J_d\). At the initial row \(E_{J_d,d}\le1\) by the coarse physical bounds from (3) of the stage proof. The common-window weighted coefficient comparison gives for \(j>J_d\)
\[
 k^{-5d}|P_{j,d}-\widetilde P_d(j)|
       \le C D\max_{\ell<d}(E_{j,\ell}+E_{j-1,\ell}).
\]
The predecessors are defined because \(j-1\ge J_d\ge J_\ell\). With \(|g|/d\le Ck\), \(|1+G|^{-1}\le1\), induction in \(d\) gives
\[
       E_{j,d}\le (C_5 k^4)^d(\xi_{j,d}+\epsilon_k)\qquad(j\ge J_d).           \tag{4}
\]
Indeed replace each \(\xi_{i,\ell}\) in the lower-order source by \(\xi_{i,d}\), use its shift bound for \(i-1\), and sum at most \(k\) terms multiplied by \(\xi_{j,d}/\xi_{i,d}\). The residual and initial terms cost \(k\epsilon_k\) and \(\xi_{j,d}\), respectively. All constants here are independent of \(\delta_2\), since \(D\le k\) and the preceding bounds used no positive lower bound on \(D\).

At \(j\ge2J_d\), undoing the weight in (4) costs at most \(\exp(C_6 D\Lambda)\). In recovering \(X_{j,d}\) from \((1+Y_j)e^{-\Delta L_j}-1\) for \(j\ge2J_d+1\), weighted-norm Lipschitz comparison likewise costs at most \(\exp(C_7 D\Lambda)\) in total, using \(J_\ell\le J_d\) for its lower orders and the current order. Choose \(\delta_2>0\) so small relative to the already fixed \(\delta_1\) that \(\max(C_6,C_7)D\Lambda\le c_2 N/2\) for sufficiently large \(k\). We obtain
\[
       |X_{j,d}|+d|L_{j,d}|/j\le C_8^d
            \qquad(1\le d\le D,\ j\ge2J_d+1).                                 \tag{5}
\]

## The complementary stage-degree pairs and endpoint deletion

For all \(2\le d\le D\) still needing a bound, \(j\le2J_d+1\). If \(b\le d\), use the local finite-log kernel \(d|\gamma_j|S_{j,d}\le C\sqrt{j/d}\le C'\sqrt K\). If \(b>d\), then \(j\le CbK\) and \(\Re x_j\ge b(k-j)/[k(b+j)]\ge c b/(b+j)\); hence \(j|\gamma_j|\le CK\) and \(d|\gamma_j|S_{j,d}\le CK\). At all \(d>D\), (3) of the stage proof gives \(d|\gamma_j|S_{j,d}\le C\sqrt{k/D}\le C'K\Lambda\). In all these estimates \(d S_{j,d}/j\le9\).

Accordingly the response to the nonlinear part of the original finite logarithm equation is bounded by \(C K\Lambda\) on every unsolved pair; every other pair already satisfies (5). For a nonnegative scalar majorant use
\[
         H=A t+\frac{C_9^2 t^2}{1-C_9 t}
                     +C_{10}K\Lambda\,\frac{H^2}{1-H},
\]
where \(A,C_9\) cover degree one and (5). For a pair already bounded use the explicit linear or geometric term. For every other pair apply the full past-row forcing bound from the triangular hierarchy, using its lower-degree induction for all past rows. This covers \(Y_{j,\ell}\) for \(\ell<d\) as well. The scalar series is bounded at \(t=c/(K\Lambda)\) for small absolute \(c\), and thus \(d|L_{k,d}|\le k(C_{11}K\Lambda)^d\). The exact labelled-set identity and deletion argument give the physical endpoint nonvanishing for (1).

## Uniform consequence with the surplus-sensitive Gaussian kernel

The sharpened Gaussian kernel estimate states that for \(0<\beta\le\beta_0\), with sufficiently small absolute \(\beta_0\),
\[
             d(1/j+|\gamma_j|) S_{j,d}
                   \le C\,\big(\beta^{-1}+(k/\beta)^{1/4}\big).
\]
It follows from the five-fourths proof by retaining \(|a'(s)|\le16\beta/k\) on \(k/4\le s\le k\), so that its Gaussian-to-power transition occurs at \(H/\beta\), \(H=k|x_j|+d\), and the tail power is \(c d/\beta\). In particular this estimate is \(O(K)\) when \(1/(100K)\le\beta\le\beta_0\). There even the general degree-one \(O(\Lambda)\) bound and the original scalar majorant suffice for \(m\ge C k K\Lambda\). For \(\beta\ge\beta_0\) use the [five-fourths theorem](FIVE_FOURTHS_FULL_DISK.md), whose \(O(k^{5/4}\Lambda+k\Lambda^2)\) threshold at fixed \(\beta_0\) is below this scale. Combined with (1), the result is
\[
        \boxed{\quad m\ge n\ge k,\quad m\ge C k^{4/3}\log(2k)
                 \quad\Longrightarrow\quad F(z)\ne0
                          \quad\text{for every } |z|<mn/k.\quad}
\]
The final implication uses the separate sharper Gaussian estimate as indicated; the close-surplus theorem (1) is independent of it.
