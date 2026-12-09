# A rank-independent zero-free disk on every square via the survivor polynomial

For every integer \(k\ge1\), let \(C\) be the minimum perfect matching cost on the \(k\)-by-\(k\) iid rate-one exponential board. Then
\[
                   \mathbf E e^{ukC}\ne0\qquad (|u|\le1/512).
\]
The bound is independent of \(k\). The argument also gives the disk \(|u|\le (1-k/n)/8\) on every saturated \(k\)-by-\(n\) board with \(n>k\), under the normalization \(\mathbf E e^{unC}\). These are ordinary mathematical statements about the unconditioned physical transform. The full unit disk on arbitrary squares and rectangles remains open.

## A differential equation for the full survivor mark

Orient the board with horizon side \(m=k\) and column side \(n\ge k\). Put \(z=nu\), \(h_j=n-k+j\), \(\tau_j=z/h_j\), \(\nu_j=k-j\). After a finite stage \(j<k\), write \(E_j(y)=\sum_q e_{j,q}(1+y)^q\), where \(e_{j,q}\) is the actual incoming-to-outgoing tilted mass of the physical queue at endpoint population \(q\). Thus \(E_0(y)=1\). All polynomials here use the actual matching weights.

For \(|u|<1\), the positive-population recurrence in [queue-occupation-transform.md](queue-occupation-transform.md) gives
\[
 E_j(y)+\frac{(1-\tau_j)y-\tau_j}{\nu_j}E'_j(y)
                    =(1+y)E_{j-1}(y).                                      \tag{1}
\]
To check this directly, at positive population \(q\) the row equation for the discounted occupation \(U_q\) is \((\nu_j+(1-\tau_j)q)U_q=e_{j-1,q-1}+(q+1)U_{q+1}\). Multiply by \(s^q\) and sum over \(q\ge1\). With \(U(s)=\sum_{q\ge1}U_qs^q\), the derivative on the left is \(((1-\tau_j)s-1)U'(s)\), and the constant absorption flux \(U_1\) must be added to \(\nu_j U(s)\). The latter sum is exactly \(E_j(s-1)\) and \(E'_j(s-1)=\nu_j U'(s)\). This gives (1), including the constant term. In the infinite final horizon, one particle is born and every remaining life independently earns the factor \((1-\tau_k)^{-1}\). Writing \(p_j=\tau_j/(1-\tau_j)\) where defined gives
\[
                         F(u)=(1+p_k)E_{k-1}(p_k).                            \tag{2}
\]
No normalization by a zero final horizon occurs.

## A local propagation estimate

Fix a finite stage \(j\) with \(\Re(1-\tau_j)>0\) and set \(\gamma_j=(1-\tau_j)/\nu_j\). Center (1) at \(p_j\) and let \(w=y-p_j\). If \(E_{j-1}(p_j)\ne0\), (1) at \(w=0\) implies \(E_j(p_j)=(1+p_j)E_{j-1}(p_j)\ne0\). Let \(L(w)\) be the germ
\(\log(E_j(p_j+w)/E_j(p_j))\), \(G(w)=\log(E_{j-1}(p_j+w)/E_{j-1}(p_j))\), both zero at zero. Write \(D=w\partial_w\), \(X=\gamma_j D L\). Taking the logarithm of (1) as a germ yields the exact identity
\[
 (1+\gamma_j D)L=G+\log(1+(1-\tau_j)w)+X-\log(1+X).                         \tag{3}
\]
In particular every coefficient of \(L\), including degrees exceeding the polynomial degree of \(E_j\), has a nonsingular pivot \(1+d\gamma_j\).

For a series \(H\), let \(\|H\|_r=\sum_d|H_d|r^d\) and \(B(H;r)=\|DH\|_r\). For \(r\) within the germ's convergence disk and \(\|X\|_r<1\),
\[
 \|D[X-\log(1+X)]\|_r
 \le \frac{\|X\|_r}{1-\|X\|_r}\,|\gamma_j|\,\|D^2L\|_r .
\]
This follows from the power series for \(X/(1+X)\), since the derivative is \(X DX/(1+X)\). Multiplying the coefficient equation (3) at degree \(d\) by \(d r^d\) and using \(|1+d\gamma_j|\ge1+d\Re\gamma_j\) shows that whenever
\[
    \frac{\|X\|_r}{1-\|X\|_r}|\gamma_j|\le\Re\gamma_j,\qquad
    r|1-\tau_j|<1,
\]
the nonlinear term is absorbed and
\[
 B(L;r)\le B(G;r)+\frac{|1-\tau_j|r}{1-|1-\tau_j|r}.                         \tag{4}
\]

If the old log was controlled around \(p_{j-1}\) at radius \(R_{j-1}\), put \(\Delta=p_j-p_{j-1}\). For \(r+|\Delta|\le R_{j-1}\), translation gives
\[
 B(G;r)\le \frac{r}{R_{j-1}}B(L_{\rm old};R_{j-1}).                         \tag{5}
\]
Indeed the absolute derivative sum for a monomial of degree \(l\), translated by \(\Delta\), is at most \(lr(r+|\Delta|)^{l-1}\). The subtracted constant does not enter. Positive old radii suffice, and the first row may simply use \(G=0\).

The bounds below use the following continuation argument. Start at \(r=0\) with \(B=0\), increase \(r\) towards \(R_j\), and take a **fixed** temporary upper barrier for \(B\) proportional to \(jR_j\). Under that barrier \(\|X\|=|\gamma_j|B\) obeys the absorption inequality with strict slack. Equations (4) and (5) then give the improved bound proportional to \(jr\), below the barrier even at \(R_j\). No first barrier crossing is possible. No first zero of the polynomial can stop the continuation either. If the nearest zero has distance \(r_*>0\) from \(p_j\), the logarithmic derivative has a genuine pole there, so its coefficient norm \(B(L;r)\) is unbounded as \(r\uparrow r_*\) (evaluate along its radius). A zero at the prescribed closed endpoint is excluded in exactly the same way. The degree-zero polynomial case is immediate. This proves the claimed bounds and nonvanishing on the entire closed mark disk stage by stage.

## Exactly saturated rectangles with positive column surplus

First let \(n>k\), \(b=n-k\), \(\beta=b/n\). Assume \(|u|\le\beta/8\). In every stage \(|\tau_j|\le1/8\) and \(|\gamma_j|/\Re\gamma_j\le9/7\). Put
\[
         R_j=\frac{\beta}{5}\frac{k-j}{b+j}\quad(1\le j<k),\qquad R_k=0 .
\]
These radii are at most \(1/5\). For \(2\le j\le k\),
\[
 R_{j-1}-R_j=\frac{\beta n}{5(b+j-1)(b+j)},\qquad
 |p_j-p_{j-1}|\le\frac{n|u|}{(7/8)^2(b+j-1)(b+j)}
              \le R_{j-1}-R_j .
\]
We prove \(B(L_j;R_j)\le (3/2)jR_j\) at every finite stage. Use the temporary barrier \((8/5)jR_j\). Under it
\[
 \|X\|\le(9/8)(8/5)\frac{jR_j}{k-j}\le9/25,
\]
so \((9/25)/(1-9/25)\cdot9/7=81/112<1\). The source in (4) is at most \((45/31)r<(3/2)r\), since \(|1-\tau_j|\le9/8\) and \(r\le1/5\). Equations (4) and (5) close the improved bound. At stage one use \(E_0=1\); at stage \(k\), (2) and the bound on the last center shift finish the proof. For \(k=1\) the transform is the elementary single exponential of normalized scale one.

## An initial marked polymer bound for a square

It remains to address the square, for which \(\tau_j=ku/j\) can be large at early stages. Set \(J=\lfloor k/48\rfloor\). If \(J=0\), take the prefix polynomial \(E_0=1\). Otherwise \(\nu_j=k-j>0\) through \(J\), and the saturated edge-word identity in [saturated-polymers.md](saturated-polymers.md) applies with \(w=(1-u)^{-1}\). Its polynomial \(Z_i(t)=\sum_{d=0}^i Q_{i,d}t^d\) marks the **total number of distinct heads** of the word, exactly the number of deaths. Since head counts add across disjoint connected components, the labelled-component recurrence in that paper works with the mark included. For an activity on \(s\) labels, \(|a_s(t)|\le(3/2)^s a_s^+\) if \(|t|\le3/2\). The positive majorant \(Z_l^+=(1-l/k)^{-l}\) is unchanged. Absolute convergence follows from the original word bound at each fixed finite \(i\), since the extra common majorant is at most \((3/2)^i\).

Take \(K=4J\), so \(k\ge12K\). Each positive ratio through \(K\) is at most
\[
 \frac{k}{k-K}e^{K/(k-K)}\le(12/11)e^{1/11}\le6/5.
\]
The last estimate uses \(e^x\le(1-x)^{-1}\) for \(0\le x<1\). The component recurrence at \(K\), the bound \(Z^+_{K-s}/Z^+_{K-1}\ge(5/6)^{s-1}\) and \(\binom{K-1}{s-1}\ge4^{s-1}\binom{J-1}{s-1}\) imply
\[
  \sum_{s=1}^J \binom{J-1}{s-1}3^{s-1}a_s^+\le1/5 .
\]
Induct on the actual complex deletion ratios, starting at \(Z_0=1\). When old ratios have modulus at least \(1/2\), the next ratio differs from 1 by at most
\[
 \sum_{s=1}^J\binom{J-1}{s-1} (3/2)^s 2^{s-1}a_s^+\le3/10.
\]
Thus every \(Z_i(t)\) through \(J\) is nonzero on \(|t|\le3/2\). In particular \(E_J(y)=H_J(1+y)^J Z_J((1+y)^{-1})\), where \(H_J=w^J\prod_{i=1}^J(1-i/k)\ne0\), is nonzero on \(|y|\le1/3\). The factor \((1+y)^J\) converts deaths \(d\) to the true survivor count \(J-d\).

## Transport from the prefix to the infinite square horizon

Assume \(|u|\le1/512\) and \(k\ge2\). On the remaining stages \(j>J\),
\[
 |\tau_j|\le3/32,\quad |p_j|\le3/29,\quad
 |\gamma_j|/\Re\gamma_j\le35/29.
\]
At finite stages put \(R_j=(k-j)/(256j)<47/256\), with \(R_k=0\). For \(J+2\le j\le k\),
\[
 |p_j-p_{j-1}|\le\frac{k|u|}{(29/32)^2 j(j-1)}
             \le\frac{k}{256j(j-1)}=R_{j-1}-R_j.
\]
At the first remaining stage \(j=J+1\), all roots \(\zeta\) of \(E_J\) satisfy \(|\zeta|>1/3\). The logarithmic derivative or the series for each root factor gives
\[
      B(G;r)\le \frac{Jr}{1/3-3/29-47/256}<22Jr\quad(0\le r\le R_j).
\]
The strict numerical comparison is \(1/3-3/29-47/256=1031/22272>1/22\). It includes the constant-prefix case by the empty root sum.

Propagate \(B(L_j;R_j)\le24jR_j\), using temporary barrier \(25jR_j\). Under that barrier \(\|X\|\le(35/32)25/256< 11/80\), and \((11/80)/(1-11/80)\cdot35/29<1\). The source in (4) is less than \(2r\), since \(|1-\tau_j|\le35/32\) and \(r\le47/256\). At the first remaining stage (4) gives \(B\le(22J+2)r\). Thereafter (5) gives \(B\le[24(j-1)+2]r\). Both improve the temporary barrier as required. The final shift \(p_k-p_{k-1}\) has modulus at most \(R_{k-1}\), so (2) finishes the square proof.

The proof uses all terminal paths. The constants provide a fixed disk rather than the conjectured radius one. Its early-prefix estimate uses saturation, and its endpoint uses the actual infinite horizon. It does not transfer to an arbitrary nonsaturated terminal stage by deleting the last holds.
