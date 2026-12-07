# Counting the edges needed to make a marked polygon chord frequent

Suppose an $n$-point planar set contains $j\ge 5$ marked vertices of a regular $q$-gon. The marked vertices can occupy an arbitrary subset of the polygon. Let $R$ count positive distances supported on at most $n$ unordered pairs, and let $\ell$ count the distinct positive marked chords. Then

$$
 R\ \ge\ \frac{j-1}{2}-16\frac nj\quad(q\text{ odd}),\qquad
 R\ \ge\ \frac{j-1}{2}-88\frac nj\quad(\text{all }q).
$$

Consequently $j/\sqrt n\to\infty$ forces $R\ge(1-o(1))j/2$. If $R\le1$, the necessary population is at least $(1/20-o(1))j^2$ for odd $q$ and $(1/114-o(1))j^2$ for arbitrary $q$.

## Counting old edges outside the unit circle

Normalize the circumcircle to radius one and center zero. Put $G=\mu_q$. Let $U$ contain **all** sites on the unit circle, including those outside $G$. Put $k=n-|U|$, let $c$ indicate whether the center is present, and let $X$ be the $k-c$ noncentral off-circle sites. Let $g$ count the occupied dihedral classes under multiplication by $G$ and complex conjugation, omitting the center. At most $2g-1$ ordinary rotation cosets are occupied because the marked class $G$ itself is a single coset.

Suppose that, from any $x\in X$, at most $L$ sites of **each** ordinary rotation coset are at an old chord distance, over all old lengths together. Write $M=L(2g-1)$. Then
$$
                         \ell\ \le\ R+M+1. \tag{1}
$$
When the center is absent the upper bound improves to $R+M-1$. In odd order the length one is absent among marked chords, giving the bound $R+M$ even when the center is present.

To prove (1), discard the possible old unit distance if the center is present. For each remaining old length, the graph within $U$ has degree at most two, so it uses at most $|U|$ unordered edges. Each frequent length therefore needs at least $k+1$ further edges. Each such edge has an endpoint in $X$. This includes the remaining central edges, because center-to-unit-circle edges all have the discarded distance. Assign each required edge to one of its endpoints in $X$. No site in $X$ receives more than $M+c$ edges, with at most one coming from the center. The number $P$ of frequent old lengths after the possible deletion satisfies
$$
 P(k+1)\le(k-c)(M+c).
$$
With $c=0$, this implies $P<M$ for $M>0$. With $c=1$, it implies $P\le M$. Restore the possible unit distance. This proves (1). The estimate charges the number of edges required for popularity and permits the same label to appear in many rotation cosets.

## Old neighbors in a fixed ordinary coset

For odd $q$, the existing trace-doubling quartic gives $L=4$. As the target moves through one ordinary coset, each site corresponds to a unique offset $x\in G$. At an old hit, $y+y^{-1}=a+bx+d/x$ for a direction $y\in G$. The cleared quartic has cubic coefficient $2ab$ for $a\ne0$. When $a=0$ its middle coefficient is $2bd-2$, nonzero because one of the radii differs from one. This bounds target sites, including repeated spoke lengths. The degree-$2e$ version gives $L=2e$ whenever $e\ge2$ is coprime to $q$.

For unrestricted $q$, take $L=23$. The Laurent curve has Newton polygon the diamond of area two. Substitution along a torsion translate of a one-dimensional subtorus would force $a=0$ and $bd=1$. In terms of the radii this would give $r^2+s^2=2$ and $r^2s^2=1$, so both radii would be one. Beukers and Smyth therefore bound the number of ordered torsion pairs by 44. Each hit site contributes two inverse old directions, apart from a hit at the diameter. At most two target sites are a diameter distance from the observer, since the target circle and the circle about the observer have different centers. For $H$ hit sites this gives $2H-2\le44$. [Beukers and Smyth, *Cyclotomic points on curves*, §4](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf)

The power-map and representative-row results used here are in W50 at ee4eab3028e497b68f1bcab1a945b3947add0a9e, under certificates/odd-torsion-density. The new estimate is the linear-in-$g$ inequality (1). The finite cases and constants were independently audited by the W50 geometry worker formal_next.

## Elimination and exact thresholds

Let $D$ count all positive distances in the full set, $Z=D+1$, $t=n/j$, and $u=g-1$. The representative-row result gives
$$
 j^2g\le Z(2j+Cu),
$$
where $C=8$ for odd $q$, $C=44$ without an order restriction, and $C=4e$ for the coprime-power argument. Each frequent label consumes at least $n+1$ unordered pairs. Thus $D<R+\lfloor n/2\rfloor$.

Suppose $R<(j-1)/2$. Then $Z\le(n+j)/2$, so
$$
 ju\le tj+(C/2)(t+1)u.
$$
If $j\ge2C(t+1)$ this gives $u\le4t/3$, and hence $\ell-R\le(8L/3)t+L+1$. In the complementary case $(j-1)/2<C(t+1)\le2Ct$. At one marked vertex every old length occurs at most twice, so $\ell\ge(j-1)/2$. The leading constants 16 and 88 follow from $8L/3+L+1\le2C$ for the two indicated pairs $(L,C)$. For the coprime-power argument the same proof gives the constant $8e$.

If $R\le1$, put
$$
g_0=\max\{1,\lceil(\ell+L-2)/(2L)\rceil\}.
$$
Inequality (1) forces $g\ge g_0$. When $2j\ge C$, the quotient $g/(2j+C(g-1))$ is nondecreasing. Consequently
$$
 n\ge2\left\lceil\frac{j^2g_0}{2j+C(g_0-1)}\right\rceil-2.
$$
Using $\ell\ge(j-1)/2$ yields the asymptotic coefficient $2/(8L+C)$, namely $1/20$ or $1/114$. If $\ell\ge j-1$, the coefficient becomes $2/(4L+C)$, including $1/12$ for odd order.

There is also a bound in terms of the actual old palette. If $j^2\ge2CZ$, then $g\le4Z/j\le4(R+n/2)/j$. In that case (1) gives $(j+8L)R\ge j(\ell-1)-4Ln$. Otherwise $R>j^2/(2C)-n/2$. Thus
$$
 R\ge\min\left\{\frac{j(\ell-1)-4Ln}{j+8L},
                    \frac{j^2}{2C}-\frac n2\right\}.
$$

These statements are ordinary mathematical results under the stated marked-set hypotheses. The associated stock Lean grades are tracked independently.

## Exact characteristic-zero replay

The companion JavaScript file reduces all coordinates, conjugates, and squared lengths in the integral cyclotomic basis, without approximating a distance. It checks 115 configurations at 23 orders from 5 to 31. There are 99,787 unordered edges, 34,661 noncentral off-circle old incidences and 11,159 comparisons of distinct representative rows. Seventy configurations have at least one frequent old label, and the sample attains both the four old neighbors and eight row coincidences allowed for odd order. Run `node replay.mjs` to reproduce the entire JSON.
