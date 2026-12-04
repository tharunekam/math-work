# A five-fourths sufficient long-dimension bound on the full unit disk

Let $m\ge n>k\ge2$ be integer board dimensions,
$\beta=(n-k)/n$, $\Lambda=\log(2k)$, and $u=kz/(mn)$.
There is an absolute constant $C$ such that the unconditioned physical
matching transform is nonzero everywhere on $|u|<1$ if
\[
 m\ \ge\ C k\Lambda\left[(k/\beta)^{1/4}+\Lambda/\beta^2\right].
 \tag{1}
\]
In particular for $\beta\ge\epsilon>0$ the sufficient long dimension is
$O_\epsilon(k^{5/4}\log(2k))$. If both $\beta\ge\epsilon$ and
$n/k\le L<\infty$, the logarithm can be removed:
$m\ge C_{\epsilon,L} k^{5/4}$ suffices. These are full-disk conclusions
on unbounded families of finite integer boards.

Use the finite logarithmic recursion (2), the labelled-set partition
identity, and the deletion estimate in [the four-thirds proof](FOUR_THIRDS_FULL_DISK.md).
The improvement comes from a sharper absolute estimate on its actual
forcing kernel. It uses the deterministic real drift of the stage
price even for a complex tilt arbitrarily close to the first pole.
No change to the tilted terminal law is made.

## The real drift gives a Gaussian bound along the recent stages

Write $\theta=k/m\le1/30$, as one can ensure by enlarging $C$ in (1).
Use $a_\ell=n\ell/[k(n-k+\ell)]$, $x_\ell=1-a_\ell u$,
$\gamma_\ell=(a_\ell u/\ell-1/m)/x_\ell$,
$T_{\ell,d}=(1+d\gamma_\ell)^{-1}$ and
$A_{\ell,d}=(1-d/\ell)T_{\ell,d}$. Recall
\[
 S_{j,d}=\sum_{i=d}^j |T_{i,d}|\prod_{\ell=i+1}^j|A_{\ell,d}|,
 \quad |T_{\ell,d}|\le3,\qquad S_{j,d}\le9j/d .
\]
Set $S_{j,d}=0$ when $j<d$. We prove the following estimate with absolute
implied constant whenever $\beta d\ge512$:
\[
 d|\gamma_j|S_{j,d}\ \ll\ \sqrt{d/\beta}.                       \tag{2}
\]
For $j\le k/2$, $\Re x_j\ge1-a_j\ge\beta/2$, and the estimate follows
from $S_{j,d}\le9j/d$ and $j|\gamma_j|\ll1/\beta$.
For $j\ge k/2$, $d>j/2$, the bound $d|\gamma_j|S_{j,d}\ll\sqrt{k/d}$
from the four-thirds proof is already an absolute constant. Assume now
$j\ge k/2$, $d\le j/2$. Put
\[
 H=k|x_j|+d,\qquad L_0=\lfloor j/2\rfloor,\qquad P=\beta d/256\ge2 .
\]
For $1\le h\le L_0$ set $\ell=j-h\ge k/4$.
On $[k/4,k]$ the derivative of $a(s)=ns/[k(n-k+s)]$ is at most $4/k$:
$n/(n-k+s)\le4$ and $(n-k)/(n-k+s)\le1$. Consequently
\[
 |x_\ell|\le|x_j|+4h/k\le 4(H+h)/k,\qquad
 \Re x_\ell\ge1-a_\ell
  =\frac{(n-k)(k-\ell)}{k(n-k+\ell)}\ge\beta h/k .
\]
At $\ell=d$ the transfer coefficient $A_{\ell,d}$ vanishes. At
$\ell>d$ it equals $x_\ell/(x_\ell+c_\ell)$ with the positive real
$c_\ell=(1-\ell/m)d/(\ell-d)\ge d/(2k)$. Therefore
\[
 |A_{\ell,d}|^{-2}
 \ge 1+\frac{\beta d h}{16(H+h)^2}.
\]
The added quantity is between zero and one since $H\ge d$.
Applying $\log(1+v)\ge v/2$ there gives
\[
 |A_{j-h,d}|\le
 \begin{cases}
  \exp(-P h/H^2),& h\le H,\\
  \exp(-P/h),&h\ge H .
 \end{cases}                                                     \tag{3}
\]
The vanishing coefficient satisfies both applicable upper bounds.

Write $\Pi_0=1$, $\Pi_s=\prod_{h=1}^s|A_{j-h,d}|$ for $s\le L_0$,
and $N=\lfloor H\rfloor$. For $s\le H$, (3) gives
$\Pi_s\le\exp[-P s(s+1)/(2H^2)]$. The sum of these terms is
$O(1+H/\sqrt P)$ by comparison with the Gaussian integral.
For $s>N$, (3) and $\sum_{h=N+1}^s1/h\ge\log((s+1)/(N+1))$ give
$\Pi_s\le((N+1)/(s+1))^P$. The sum from $s=N+1$ onward is
at most $(N+1)/(P-1)$ by the integral test. In total,
$\sum_{s=0}^{L_0-1}\Pi_s\ll H/\sqrt P$ since $H\ge d\ge\sqrt P$.

The exact recursion for the nonnegative kernel gives
\[
 S_{j-1,d}\le 3\sum_{s=0}^{L_0-1}\Pi_s+\Pi_{L_0}\frac{9k}{d}.
\]
The remote term respects the same estimate even at the row boundary.
Indeed $k\le4(L_0+1)$, and if $L_0\le H$ this is at most $6H$ for
$H\ge2$. If $L_0>H$ the power-tail estimate gives
$\Pi_{L_0}\le(N+1)/(L_0+1)$, so again $\Pi_{L_0}k\le6H$.
Thus $S_{j-1,d}\ll H/\sqrt P$.

Finally $d|\gamma_j T_{j,d}|=|1-T_{j,d}|\le4$, while also
$d|\gamma_j T_{j,d}|\le9d/(k|x_j|)$. Taking the smaller bound gives
$d|\gamma_j T_{j,d}|\le13d/H$. Now
$S_{j,d}=|T_{j,d}|[1+(1-d/j)S_{j-1,d}]$, hence
$d|\gamma_j|S_{j,d}\ll d/\sqrt P\ll\sqrt{d/\beta}$. This proves (2).

## Close the same labelled endpoint expansion

For $\beta d\ge512$, take the smaller of (2) and the previously proved
bound $C\sqrt{k/d}$. The geometric mean bounds it by $C'(k/\beta)^{1/4}$.
For $\beta d<512$, use the other previous comparison
$d|\gamma_j|S_{j,d}\le C d\Lambda/\beta\le512 C\Lambda/\beta^2$.
The $d/j$ part of the kernel costs at most nine. Thus one may take the
parameter controlling higher coefficients in the four-thirds proof to be
\[
 M_*=C_1[(k/\beta)^{1/4}+\Lambda/\beta^2].
\]
The same degree-one estimate costs $A=O(\Lambda)$. Equation (8) of that
proof consequently has $d|L_{k,d}|\le k(8AB)^d$ with
$B=O(M_*)$. Its terminal set partition function is exactly the sum of
the true normalized endpoint rows. Deleting a label bounds its interaction
by $\tfrac12\sum_{d\ge1}(16kAB/m)^d\le1/6$ whenever $m\ge64kAB$.
The no-death reference is nonzero on $|u|<1$. This proves (1).

For the last, logarithm-free assertion, fix $\epsilon>0$ and $n/k\le L$.
The degree-one increment proof in [the uniform logarithmic estimate](uniform-log-rectangle.md)
then gives $A=O_L(1)$, as can be seen without a case split at $\beta=1/2$.
Indeed one can impose $\theta\le1/(2L)$ as well as $\theta\le1/30$.
For its $H_j=1+\Delta U_j-u\Delta V_j$ at $j\ge2$,
\[
 \Re H_j\ge1-\beta/(1-\theta)\ge1/(2L),
\]
because $\beta\le1-1/L$. The increments of $U_j$ and $V_j$ are
nonnegative and nondecreasing with derivatives bounded by a constant
depending only on $L$: the same product-of-convex-functions calculation
in that proof uses $n/k\le L$ here. Thus the total variation of the
sequence $H_j$ is $O_L(1)$. The monotone increments of the forcing $h_j$
are $O(1/k)$. The centered recurrence for the first differences therefore
gives $\sup_j k|r_j-r_{j-1}|=O_L(1)$, including $j=1$. This proves the
stated degree-one improvement. With $\beta\ge\epsilon$,
$M_*=O_\epsilon(k^{1/4})$ since $\log(2k)=O(k^{1/4})$ for $k\ge2$.
The same deletion argument now needs only $C_{\epsilon,L}k^{5/4}$.
All arguments concern the full finite-board transform. The unrestricted
comparable-dimension conjecture remains unresolved.
