# The nearest numerator zero to the first pole, at every square rank

Let $k=m=n\ge3$, $u=z/k$, and let $N_k(u)$ be the numerator of Wästlund's
square recurrence with its standard denominator. The closed complex disk
$$|u-1|\le 1/[k(k-2)]$$
contains **exactly one numerator zero, counted with multiplicity**. It is
real, simple, and lies strictly between the two real poles. Hence it is
the unique nearest numerator zero to the first pole at every square size.
The disk conjecture centered at the origin is a different statement.

## Uniform derivative bound

Put $t=k(k-2)(u-1)$ and $s=k-i$. Use the finite triangle in
[SQUARE_FIRST_ZERO.md](SQUARE_FIRST_ZERO.md), with normalized final sum
$S_k$, and set $H_k(t)=(1-t)S_k$. The factorial majorants in
[SQUARE_LIMITING_ZERO.md](SQUARE_LIMITING_ZERO.md) give analyticity and
$|H_k|<8e^6<5832$ on $|t|\le6/5$. The endpoint residues give $H_k(0)=1$ and
$$H_k(1)=-\frac{k-1}{k-2}\left(\frac{k-2}{k}\right)^{k-2}<0.$$

The accompanying certificate proves $\Re H'_k(t)<-1/4$ on $|t|\le1$
uniformly in $k$. Integrating along the segment between two points of the
disk gives $|H_k(w)-H_k(v)|\ge |w-v|/4$. Thus $H_k$ is injective there,
and its zero in $(0,1)$ is simple. In the punctured disk the factor
relating $S_k$ to the transform does not vanish. The endpoints $t=0,1$
are actual poles of orders $2k-1,1$, exactly their orders in the
denominator, and no other denominator factor vanishes on the disk.

## Exact Taylor certificate

For the unregularized finite triangle $p_{s,d}$ write
$v_{s,d,r}=[t^r]p_{s,d}$ and put $\eta=1/(k-2)$. Define
$$a=1+(2-s-d)\eta,\quad b=1+(2-s)\eta,\quad c=b(1+(3-s-d)\eta)/(1+2\eta).$$
The original recurrence after multiplication by $t(k-s)/(k-2)$ gives
$$sd\,v_{s,d,r}=a v_{s,d,r-1}-b v_{s+1,d,r-1}-c v_{s,d-1,r-1}.$$
Use zero exterior and $p_{s,0}=1$. To avoid interval inflation at the
second pole, compute $w_{d,r}=[t^r]((1-t)p_{1,d})$ directly in the final
row. Here $w_0(t)=1-t$, and $w_1(t)=-t[b p_{2,1}(t)+c]$, using the
coefficients at $s=d=1$. For $d\ge2$,
$$d w_{d,r}=a w_{d,r-1}-b(v_{2,d,r-1}-v_{2,d,r-2})-c w_{d-1,r-1}.$$
Sum this last row, including $d=0$, to obtain $h_j=[t^j]H_k$.

Through order $N=108$ only states $s+d\le N+1$ can contribute:
each dependency step costs one degree, and $p_{s,d}$ starts in degree
at least $d$. Thus for $k\ge110$ no nonzero dependency at these orders
reaches the unavailable-board boundary. A single rational formula covers
$0\le\eta\le1/108$. For smaller $k$ the computation uses the exact
finite triangle.

[check_all_rank_univalence.py](check_all_rank_univalence.py) uses integer
intervals scaled by $2^{128}$ with outward rounding at every operation.
For each $3\le k\le109$ and for each of the 16 closed intervals that cover
$0\le\eta\le1/108$, it verifies $h_3<0$ and $2h_2+12h_3>0$ and bounds
$$h_1+2h_2+3h_3+\sum_{j=4}^{108}j|h_j|.$$
On the unit circle the real part of the first three derivative terms is
$h_1+2h_2x+3h_3(2x^2-1)$ with $x=\Re t$; these sign checks make it
increasing on $[-1,1]$. Its maximum is at $x=1$. The harmonic maximum
principle applies inside the circle as well. For $r=5/6$, the omitted
derivative tail is bounded by
$$5832r^{109}\,[109/(1-r)+r/(1-r)^2]<0.009336.$$
After adding that tail the worst outward upper bound is below $-0.27476$.
[ALL_RANK_UNIVALENCE.json](ALL_RANK_UNIVALENCE.json) records the cover and
the exact rational bound. This is a reproducible interval certificate,
not a Lean checker verdict.
