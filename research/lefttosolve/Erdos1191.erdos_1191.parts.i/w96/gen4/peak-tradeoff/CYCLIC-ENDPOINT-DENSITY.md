# A sharp endpoint-density constraint for one cyclic Sidon ruler

For a set of nonnegative integers with unique positive differences, count the represented $d\le N$ whose larger endpoint is at most $Cd$. Consider finite constructions obtained by selecting integer representatives of marks of a single dense cyclic Sidon set, allowing repeated lifts of a label, omissions and translations, provided the resulting integer marks form a Sidon set. When the period is comparable to $N$, the worst-case large-$C$ loss in this class has a different exponent from the unrestricted $L^2$ relaxation. The order and leading coefficient for these finite templates can be determined without solving the integer problem for infinite perfect rulers. [General endpoint-density theorem](ENDPOINT-DENSITY.md).

Write
$$
 J_C(f)=\int_0^1\int_{y\le Ct}f(y)f(y-t)\,dy\,dt .
$$
For $C>1$, let $T(C)$ be its supremum over $c>0$ and measurable nonnegative $f$, supported on $[0,C]$, with $f\le c^{-1/2}$ and $\int f\le c^{1/2}$. Then
$$
 1-\frac1{\sqrt C}\ \le\ T(C)\ \le\
 1-\frac1{3+\sqrt{C+8}} .
$$
In particular $1-T(C)=C^{-1/2}+O(C^{-1})$. The lower bound is the actual limiting fast-gap proportion of complete unshifted finite Ruzsa rulers at the specified ratio of period to horizon. No construction of a single infinite perfect difference set with this sharp constant follows directly.

## The estimate

Fix $c,f$ in the stated class and extend $f$ by zero. Its squared $L^2$ norm is at most one. Denote the unrestricted average correlation by $U=\int_0^1\langle f,T_tf\rangle\,dt$ where $T_tf(y)=f(y-t)$. Set $p=\sqrt c\,f$, $m=\int p\le c$, and $P(x)=\int_{-\infty}^x p$. Since $0\le p\le1$, $P$ is nondecreasing and 1-Lipschitz. It maps $p(x)\,dx$ to Lebesgue measure on $[0,m]$ by the cumulative distribution formula. Thus pairs $0<y-x\le1$ map to $0\le P(y)-P(x)\le1$, with ties having zero mass. Their weighted area is bounded above by the corresponding area for the full interval:
$$
 U\le\frac1c\int_0^m \min(v,1)\,dv
 \le
 \begin{cases}
 c/2,&0<c\le1,\\
 1-1/(2c),&c\ge1 .
 \end{cases}
$$

Write $D=C-1>0$, $\delta=1-J_C(f)$. At shift $t$, the accepted correlation is at most $Dt/c$, since the possible upper endpoint is in $[t,Ct]$ and the product is at most $1/c$. We will also use the uniform bound
$$
 1-\langle f,T_tf\rangle\le3(1-U)\le3\delta
 \qquad(0\le t\le1).
$$
By Plancherel the first inequality follows from $1-\cos(tu)\le3(1-\operatorname{sinc}u)$, together with the constant contribution $1-\|f\|_2^2\ge0$. For $0\le u\le\pi$, $\cos(tu)\ge\cos u$ and $u(2+\cos u)-3\sin u\ge0$. The last expression is zero at zero and has derivative $2\sin(u/2)(2\sin(u/2)-u\cos(u/2))\ge0$, since the inner factor has nonnegative derivative. For $u\ge\pi$, $\operatorname{sinc}u\le1/\pi<1/3$. Evenness treats negative $u$.

If $c<1$ then $\delta\ge1/2$ by the interval bound. If $c>D$ then integration of $Dt/c$ gives $\delta\ge1-D/(2c)\ge1/2$. For $1\le c\le D$ put $\tau=c/D$. On $[0,\tau]$ the accepted correlation loses at least $\int_0^\tau(1-Dt/c)\,dt=c/(2D)$. On $[\tau,1]$ retain the unrestricted deficit $1-U$ after subtracting at most $3\tau\delta$ for its early part. Therefore
$$
 \delta\ \ge\frac{1}{2c}+\frac{c}{2D}-\frac{3c}{D}\delta,\qquad
 \delta\ \ge\frac{D+c^2}{2c(D+3c)}
 \ \ge\frac1{3+\sqrt{D+9}} .
$$
For the last step set $b=3+\sqrt{D+9}$, so $D=b(b-6)$. The difference of the two cross-products is $(b-6)(c-b)^2\ge0$. The earlier $\delta\ge1/2$ cases obey the same final bound.

The comparison function $f=c^{-1/2}{\bf1}_{[0,c]}$ with $c=\sqrt C$ satisfies
$$
 J_C(f)=\frac1c\int_0^1\min(c-t,(C-1)t)\,dt
       =1-\frac1{2c}-\frac c{2C}=1-C^{-1/2},
$$
where the two pieces meet at $t=c/C$. This gives the lower bound.

## Passage from cycles to the envelope

Consider finite cyclic Sidon sets $B_M\subset\mathbb Z/M$ with $|B_M|=(1+o(1))\sqrt M$, and assume their marks divided by $M$ are equidistributed on the circle. Thus the discrepancy of their counts in arcs is $o(\sqrt M)$ uniformly in the arc, by a fixed fine partition. Repeated lifts are automatically sparse in the relevant window. If $k_r$ marks in $[0,CN]$ share residue $r$ modulo $M$, all their positive pair differences are distinct multiples of $M$. Thus $\sum_r(k_r-1)_+\le\sum_r\binom{k_r}{2}\le\lfloor CN/M\rfloor$. For $M/N\to c\in(0,\infty)$ one may remove $O_C(1)$ surplus lifts to retain at most one point per occupied label, without changing the limiting measure. For this thinned set, the normalized real counting measures $N^{-1/2}\sum_{a\in A\cap[0,CN]}\delta_{a/N}$ have mass at most $\sqrt c+o(1)$. On any fixed scaled interval $I$ of length $|I|<c$, its integer points project injectively modulo $M$ for large $N$, so the count divided by $\sqrt N$ is at most $|I|/\sqrt c+o(1)$. Consequently each limiting density $f$ is at most $c^{-1/2}$ and has integral at most $\sqrt c$. The product-measure argument of the general theorem bounds the fast-gap proportion by $T(C)$. An additional $o(\sqrt N)$ exceptional marks is harmless if the complete set still has unique positive differences, since their product-measure mass vanishes at this scale.

For the full unshifted cyclic sets with their least nonnegative representatives and $N=\lfloor M/\sqrt C\rfloor$, the same arc equidistribution gives exactly $f=c^{-1/2}{\bf1}_{[0,c]}$ with $c=\sqrt C$. Hence their normalized fast-gap counts converge to $1-C^{-1/2}$ at each fixed $C$. Taking the supremum of limsups over the comparable-period class, followed by $C\to\infty$, gives the sharp leading deficit $C^{-1/2}$ for that class of finite integer constructions, even with arbitrary lifts.

For a direct example take $M=p(p-1)$ and the Ruzsa set with CRT coordinates $(i,g^i)$ for $0\le i<p-1$. Each group difference with both coordinates nonzero occurs once. A nonprincipal additive character sum on this set has absolute value at most $\sqrt p$. Indeed it is the finite-field Gauss sum $\sum_{x\ne0}\chi(x)e_p(bx)$, of magnitude $\sqrt p$ when both characters are nontrivial, zero when only the multiplicative character is nontrivial, and one when only the additive character is nontrivial. The usual square-and-substitute computation for the first case gives $p$ for the squared magnitude. Fourier inversion on $\mathbb Z/M$, with the interval transform bounded by $\min(|I|,O(M/\min(k,M-k)))$, gives discrepancy $O(\sqrt p\log M)$ uniformly in integer arcs. This proves the equidistribution input, including every rotation and unit multiplier. [I. Z. Ruzsa, *Solving a linear equation in a set of integers I* (1993)](https://doi.org/10.4064/aa-65-3-259-282).

When $M/N\to0$ with $M\to\infty$, even unrestricted repeated lifts give zero limiting mass: Cauchy–Schwarz bounds the squared total number $m$ of marks in the window by $|B_M|\sum_r k_r^2\le|B_M|(m+2CN/M)$. Hence $m/\sqrt N=O_C(\sqrt{M/N}+M^{-1/4})$. For Ruzsa sets with $M/N\to\infty$ and $p\log^2 M=o(N)$, the same discrepancy bound gives $o(\sqrt N)$ marks in $[0,CN]$, again giving zero mass there. Large-modulus restrictions on much shorter arcs require additional information. The theorem here concerns comparable periods, with these two separate vanishing-mass cases. The exponent in the general Airy bound for arbitrary integer Sidon rulers is $2/3$.

## The relaxation changes at two components

Suppose two components of the same period scale are available. The necessary continuous constraints are now $f=f_1+f_2$ with $f_i\ge0$, $\|f_i\|_\infty\le1/\sqrt c$, $\int f_i\le\sqrt c$, and the separate global Sidon condition $\|f\|_2\le1$. We still require support in $[0,C]$. The scale $c$ can depend on $C$. The first three constraints are equivalent, after allowing $c>0$ to vary, to
$$
 \|f\|_\infty\|f\|_1\le4 .
$$
Necessity follows by summing the two caps. For sufficiency take $f_1=f_2=f/2$ and choose $\sqrt c$ between $\|f\|_1/2$ and $2/\|f\|_\infty$, treating the zero function separately.

The supremum $T_2(C)$ for this two-component envelope has the full Airy asymptotic from the general endpoint theorem:
$$
 \lim_{C\to\infty}C^{2/3}(1-T_2(C))=\kappa .
$$
The unrestricted upper bound applies directly. For the matching test, take the positive half-line ground state $G$ from the general theorem, normalized to unit $L^2$ norm. Its equation is $G''=6(z-\kappa)G$. Put $Q=(G')^2-6(z-\kappa)G^2$. Then $Q'=-6G^2$ and $Q$ tends to zero at infinity. Consequently $Q>0$ and $(\log G)''=-Q/G^2<0$ in the interior. If $z_0$ maximizes $G$, log concavity gives $G((z+z_0)/2)^2\ge G(z)G(z_0)$. Integrating in $z\ge0$ proves $\|G\|_\infty\|G\|_1\le 2\|G\|_2^2=2$. Nonnegative smooth cutoffs of $G$ used in the recovery argument, normalized after cutoff, hence have product strictly below four for all sufficiently large cutoffs. The product is invariant under $g(z)\mapsto\sqrt\varepsilon\,g(\varepsilon z)$. For each such fixed compact test the rescaled function obeys the two-component caps, so the variational recovery proof applies. Mutual integer difference uniqueness between the two components would impose additional constraints. [Airy recovery proof](ENDPOINT-DENSITY.md).

There is also a direct integer constraint on attempts to exceed the one-template bound by adding exceptional marks. Suppose each finite Sidon ruler is the union of one comparable-period template as above and $k_N$ other marks in $[0,CN]$. Every newly counted gap has an endpoint among those $k_N$ marks. Each such mark has at most $(\sqrt2+o(1))\sqrt N$ other marks at distance at most $N$, uniformly, by the finite Sidon bound on an interval of length $2N$. For completeness, if $m$ marks lie in length $L$, their translated intervals of length $h=\lceil L^{3/4}\rceil$ have total mass $mh$, support length at most $L+h+1$, and total squared overlap count at most $mh+h(h-1)$. Cauchy–Schwarz and the elementary $m=O(\sqrt L)$ bound give $m\le(1+o(1))\sqrt L$ uniformly in the interval position. Thus, on any subsequence with fast-gap proportion tending to $\alpha>T(C)$,
$$
 \liminf k_N/\sqrt N\ \ge\ (\alpha-T(C))/\sqrt2 .
$$
In particular, reaching $1-O(C^{-2/3})$ in the fast-gap proportion along such finite constructions needs at least $(1/\sqrt2-o(1))C^{-1/2}\sqrt N$ exceptional marks in the iterated large-$N$, large-$C$ sense. This obstruction applies to actual finite integer sets. The unrestricted Airy asymptotic for two components concerns their necessary continuum conditions.
