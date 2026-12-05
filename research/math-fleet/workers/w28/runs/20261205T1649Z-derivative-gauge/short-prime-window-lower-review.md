# Independent review of the short-prime-window lower bound

Write $\mu$ for the law of $S=\sum_p B_p\delta_p$, with $\Pr(B_p=1)=1/p$ independently and $\delta_p=\log(p/(p-1))$. Write $\nu_Z$ for the law restricted to $p\le Z$. Suppose the full law has two-sided tangent density $D\in(0,\infty)$ at $y$ and that $\nu_Z(y+h[A,B])\sim D(B-A)h$ for every fixed $A<B$, with $Z=h^{-a}$. For $1/2<b<a<1$, put $Y=h^{-b}$ and $L=B-A$. Then
\[
 \frac ab D\left[1-\log\frac{2a-1}{2b-1}\right]
 \ \le\ \liminf_{h\downarrow0}\frac{\nu_Y(y+h[A,B])}{Lh}
 \ \le\ \limsup_{h\downarrow0}\frac{\nu_Y(y+h[A,B])}{Lh}
 \ \le\ \frac ab D .
\]
At $a=30/43$ and $b=3/5$ the bracket is $1-\log(85/43)>0$. The bound is for each fixed translated interval, with no uniformity asserted for intervals of vanishing rescaled length.

## Prefix control on the coarser scales

For $T_Z=S-S_Z\ge0$, independence and partial summation with the Chebyshev prime bound give $\mathbf E T_Z\ll1/(Z\log Z)$. Write $F_Z(u)=\nu_Z([y-u,y])$ and take $\varepsilon=(\log Z)^{-1/2}$. For $u\ge (1-o(1))/Z$,
\[
 F_Z(u)\Pr(T_Z\le\varepsilon u)\le\mu([y-u,y+\varepsilon u]).
\]
Markov's inequality and the tangent of $\mu$ give $F_Z(u)\le(D+o(1))u$ uniformly up to any $u_{\max}=o(1)$. This upper estimate suffices below.

The corresponding lower bound is also valid. For fixed small $\eta>0$ and $u\le v\le\eta$, independence and finite upper density yield $F_Z(v)\ll v$ by using $T_Z\le v$. Let $J=[y-(1-\varepsilon)u,y]$. For $T_Z\le\varepsilon u$, landing in $J$ implies that the prefix lies in $[y-u,y]$. For $t>\varepsilon u$ integrate $\nu_Z(J-t)$ against the tail law. This integrand is at most $F_Z(u+t)\ll u+t$ for $t\le\eta/2$ and at most 1 otherwise. Thus the exceptional contribution is
\[
 O\big(u\Pr(T_Z>\varepsilon u)+\mathbf E T_Z+\Pr(T_Z>\eta/2)\big)=o(u).
\]
Since $\mu(J)=(D+o(1))u$, the full coarse-scale asymptotic follows. Endpoint atoms can alternatively be handled by an arbitrarily small relative enlargement of the full-law intervals.

## Removing the contribution from a selected prime between Y and Z

For $I=y+h[A,B]$ the mass in $\nu_Z(I)$ from at least one selected $p\in(Y,Z]$ is at most
\[
 \int \sum_{Y<p\le Z:\ z+\delta_p\in I}\frac1{p-1}\,d\nu_Z(z).
\]
Indeed the measure with bit $p$ removed, multiplied by $1-1/p$, is bounded by $\nu_Z$ on every Borel set. The union bound accounts for overlaps.

Put $u=y-z$. Nonempty prime ranges require $l\le u\le r$ with $l=(1+o(1))/Z$ and $r=(1+o(1))/Y$, taking $l=\delta_Z-Bh$ and $r=\delta_Y-Ah$ using the real function $\delta_x=\log(x/(x-1))$. The inverse of $p\mapsto\delta_p$ is $1/(1-e^{-v})$. Before cutting at $Y,Z$, the full prime interval corresponding to $\delta_p\in[u+Ah,u+Bh]$ has length $H=(1+o(1))Lh/u^2$, uniformly, because $h/u=o(1)$. Here $H\gg h^{1-2b}\to\infty$, $H/p=o(1)$, and $(p-1)^{-1}=(1+o(1))u$. The Brun–Titchmarsh inequality bounds the prime count by $(2+o(1))H/\log H$; a closed endpoint adds at most one. Hence the integrand is at most $(2+o(1))Lh f(u)$, where $f(u)=1/[u\log(h/u^2)]$. The replacement of $\log H$ uses the fixed $L>0$ and the uniform divergence of $\log(h/u^2)$. [Montgomery–Vaughan interval estimate](https://www.math.mit.edu/~drew/PrimeGapsOberwolfach3.pdf#page=4)

For all sufficiently small $h$ the function $f$ is decreasing on $[l,r]$. Stieltjes integration by parts, discarding the nonpositive lower-end contribution, gives
\[
 \int_{[l,r]}f\,dF_Z
 \le (D+o(1))\left(rf(r)+\int_l^r -uf'(u)\,du\right)
 =(D+o(1))\left(lf(l)+\int_l^r f(u)\,du\right).
\]
The extra term $lf(l)$ is $O(1/\log(1/h))$. The integral is $\frac12\log(\log(h/l^2)/\log(h/r^2))=\frac12\log((2a-1)/(2b-1))+o(1)$. This gives the claimed upper bound for the selected-prime mass. The factor 2 in Brun–Titchmarsh cancels the factor $1/2$ from the change of variables in the integral.

Finally the contribution with no selected prime in $(Y,Z]$ is exactly $W\nu_Y(I)$, where Mertens' product formula gives $W=\prod_{Y<p\le Z}(1-1/p)\to b/a$. Subtract the selected-prime bound from $\nu_Z(I)$ for the lower estimate. The upper estimate follows from $W\nu_Y(I)\le\nu_Z(I)$.
