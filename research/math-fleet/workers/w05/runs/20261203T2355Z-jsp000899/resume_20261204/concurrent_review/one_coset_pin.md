# A sharper bound from one angular coset

Let $k$ sites lie on a circle and let $x$ be a further site away from both the circle and its center. Suppose the full configuration determines at most $d<k$ distinct positive distances, and put $e=k-d$. Then at least one of the following holds:
\[
  e\le12 \qquad\text{or}\qquad (e+11)(2e-1)\le22k.
\]
For $d\ge132$ this method gives the specific bound $5k\le6d+3$, or $5k\le6d$ if the sample includes an antipodal pair. In an $n=2d+2$ counterexample with $d\ge132$, these are respectively $k\le\lfloor(3n-3)/5\rfloor$ and $k\le\lfloor(3n-6)/5\rfloor$. The all-circle or circle-plus-center exceptions are already excluded for such a counterexample by the elementary argument in [the circle theorem](populated_circle.md). No general position is used for the local estimate.

## A coset with pairwise different spokes

Scale the radius to one. Write $A$ for the sample angles, $D=A-A$ for their differences, $H$ for the stabilizer of $D$, and $h=|H|$. Let $t$ be the number of $H$-cosets occupied by $A$, and $M=th-k$ the total number of missing sites in those cosets. Chords identify an angle difference with its negative and no others, giving $b=|D|\le2d+1$. Also $b\le2d$ in the antipodal case. Kneser's inequality gives $b\ge(2t-1)h$. As $b$ is a multiple of $h$ and $2d+1\le2k-1<2th$, equality holds:
\[
 b=(2t-1)h,\qquad h\ge2M+2e-1.
\]
The latter follows by substituting $k=th-M$ in $b\le2d+1=2k-2e+1$. The positive old chord palette has size $\lfloor b/2\rfloor$: the symmetric set $D$ contains zero and contains the unique nonzero involution precisely when $b$ is even. [Matt DeVos, Theorem 1](https://arxiv.org/abs/1303.3539)

If $t=1$, then $D=H$ and $A$ lies on one regular grid. Since $k>d$, two spokes to $x$ coincide; its direction is a half-grid angular step. As shown in the [grid argument](populated_circle.md), the overlap $I$ of the old chord and actual spoke palettes then satisfies $I\le12$ by Beukers–Smyth's area-two bound and the three possible endpoint incidences. On the other hand $I\ge\lfloor h/2\rfloor+\lceil k/2\rceil-d\ge e$.

Suppose $t\ge2$, and denote the direction to $x$ by $\phi$. For two distinct angles in the same coset $\alpha+H$ to give equal spokes, their sum must be $2\phi$ modulo $2\pi$. Thus the coset class must satisfy $2\alpha=2\phi$ modulo $H$. The circle group modulo its finite cyclic subgroup is again a circle group, so at most two coset classes satisfy this equation. If $t=2$ and both occupied classes satisfied it, their difference would be a nonzero involution in the quotient. The image of $D$ would be a two-element subgroup, and $D$, being $H$-invariant, would itself be a subgroup of order $2h$. Its stabilizer could not then have order $h$. Thus whenever $t\ge2$ there is an occupied coset on which all spokes to $x$ have different lengths, even if every point of that grid coset were used.

This single coset contains at least $h-M$ sample sites. Let $J$ count its distinct spoke lengths that coincide with old positive chords. Then
\[
 J\ge(h-M)+\left\lfloor(2t-1)h/2\right\rfloor-d
   = e+\lfloor h/2\rfloor .
\]

## Uniform overlap estimate

In complex coordinates fix the chosen angular coset as $\alpha H$ with $|\alpha|=1$, and let $\beta H$ be one of the $2t-1$ angular difference cosets. Writing the finite rotation group $H$ multiplicatively, a shared length has witnesses $X,Y\in H$ satisfying
\[
 |x|^2-1-\bar{x}\alpha X-x\bar\alpha X^{-1}
           +\beta Y+\bar\beta Y^{-1}=0 .
\]
All four nonconstant coefficients and the constant are nonzero. The Newton polygon is the area-two diamond. A substitution $X=\gamma z^u,Y=\delta z^v$ with integers $(u,v)\ne(0,0)$ cannot annihilate it identically: for $uv\ne0$ the constant stays unmatched, and if one exponent is zero the nonzero extreme exponents stay unmatched. The curve therefore has at most 44 torsion points. Its coefficients may be arbitrary complex numbers. [Beukers and Smyth, Section 4.1](https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf)

Every shared value gives at least two pairs over all the indexed difference cosets by using the two inverse old angle differences; only the possible diameter supplies just one. Count a pair separately in its specified difference coset, even if numerical representatives in $H$ happen to coincide across different cosets. Distinct lengths give distinct pairs within any one indexed equation. Consequently $2J-1\le44(2t-1)$, hence
\[
 e+\lfloor h/2\rfloor\le22(2t-1).
\]
Since $h\ge2e-1$, this implies $2e-1\le44t-22$ and so $e\le22t-11$ by integrality. Also $k=th-M\ge t(2e-1)+(2t-1)M\ge t(2e-1)$. Multiplying $e+11\le22t$ by $2e-1$ proves the stated quadratic bound.

## The explicit three-fifths threshold

Let $u=2d+1$ generally or $u=2d$ in the antipodal case, and suppose $5k>3u$. As $k\le th$ and $u\ge(2t-1)h$, this gives $5t>3(2t-1)$, so $t\le2$. The grid case $t=1$ is impossible when $d\ge132$ because $e>d/5>12$. When $t=2$, the uniform overlap estimate above yields
\[
 d\ge k+\lfloor h/2\rfloor-66\ge k+\lfloor(k+1)/4\rfloor-66 ,
\]
since $h\ge\lceil k/2\rceil$. The right side is at least $(5k-2)/4-66$ and hence strictly greater than $3d/2-66.5$ using $5k>6d$. For $d\ge133$ this is already at least $d$ before the strict comparison, a contradiction. At $d=132$, $k\ge159$ and $h\ge80$, giving $d\ge159+40-66=133$. This proves the threshold including its endpoint.

The argument gives finite, explicit bounds for a given circle sample. It does not force any arbitrary point set to contain a populated circle.
