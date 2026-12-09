# A translated-lattice disk comparison for Erdős 99

Let Λ be the unit triangular lattice, with fundamental area a = √3/2. Write ρ = 2/√3, κ = π/(2√3), and M(R) for the largest number of points of Λ in a closed disk of radius R, allowing every translation of the disk. The following estimates hold:

$$
M(R)\geq \frac{2\pi}{\sqrt 3}R^2+
\frac{\sqrt R}{16\pi\sqrt\rho}\qquad(R\geq1),
$$

$$
n\geq 1+\kappa D^2+
\frac{\sqrt D}{16\pi\sqrt{2\rho}}\qquad(D>2),
$$

where D is the diameter of any global n-point optimizer. The first estimate is an explicit-constant specialization of classical translated-ball discrepancy. The second is a same-cardinality comparison for arbitrary planar minimizers. The arguments here are written mathematics.

## Two Fourier coefficients suffice

Give the torus of translates normalized Haar measure, and put
$F(t)=\sum_{p\in\Lambda}1_{\{|p-t|\leq R\}}$. Unfolding the integral gives mean $\pi R^2/a$. For a nonzero reciprocal lattice vector ξ of length s, the same unfolding gives

$$
\widehat F(\xi)=\frac1a\int_{|x|\leq R}e^{-2\pi i\xi\cdot x}\,dx
 =\frac{R}{as}J_1(2\pi Rs).
$$

The last identity follows by integrating in polar coordinates using the circular integral for $J_0$ and $(xJ_1(x))'=xJ_0(x)$. Disk boundaries do not affect these integrals. Since $M(R)-F$ is nonnegative and the nonzero character has mean zero,
$|\widehat F(\xi)|\leq\int(M(R)-F)=M(R)-\pi R^2/a$. This step gives the surplus with its required positive sign. [Bessel integral representations](https://dlmf.nist.gov/10.9) · [Bessel derivatives](https://dlmf.nist.gov/10.6)

Choose a shortest reciprocal vector of length ρ. For example, with direct basis $(1,0),(1/2,\sqrt3/2)$ take $\xi=(0,2/\sqrt3)$. Set $x=2\pi\rho R$. For $j=1,2$,

$$
\widehat F(j\xi)=\frac{\sqrt R}{\pi a\rho^{3/2}}
j^{-3/2}\bigl(\cos(jx-3\pi/4)+e_j\bigr),\qquad
 |e_j|\leq\frac{3}{8jx}.
$$

For this explicit error, truncate the positive-real-argument expansion of $H_1^{(1)}$ after the constant term, take real parts, and apply the first-neglected-term remainder bound with order one and truncation index one. Its first coefficient is $a_1(1)=3/8$. [NIST DLMF, §10.17(i) and (iii)](https://dlmf.nist.gov/10.17)

Write $u=x-3\pi/4$. If $|\cos u|\geq1/8$, the first frequency suffices. Otherwise $\cos(2u)\leq-31/32$ and $|\sin(2u)|\leq1/4$, so
$|\cos(2u+3\pi/4)|\geq23/(32\sqrt2)$. After multiplication by $2^{-3/2}$ this is $23/128>1/8$. Thus the largest weighted leading cosine has absolute value at least $1/8$ for every real x. When $R\geq1$ we have $x\geq6$. The largest weighted error is at most $3/(8x)\leq1/16$. Taking the larger coefficient, and using $a\rho=1$, proves the estimate on M(R).

Parnovski and Sobolev obtained the uniform lower bound of order $R^{(d-1)/2}$ for the translation $L^1$ discrepancy of balls in every dimension $d\not\equiv1\pmod4$, including the plane. For a mean-zero discrepancy, its positive part has half its $L^1$ norm. Their result therefore already gives the one-sided square-root surplus for a fixed planar lattice after rescaling its covolume. The argument above records explicit constants and uses two frequencies for this application. [Parnovski and Sobolev, Duke Math. J. 107 (2001), 209–238](https://doi.org/10.1215/S0012-7094-01-10721-7) · [Parnovski and Sidorova, statement of the ball result in Theorem 1(b)](https://www.homepages.ucl.ac.uk/~ucahnsi/Papers/mmnp-parnovsky.pdf)

## Comparison at the exact cardinality and the number of free sites

If $R<D/2$, then $M(R)\leq n-1$. Otherwise take n lattice sites in one such disk. Their minimum distance is at least one and their diameter is strictly below D. Dividing the coordinates by their attained minimum distance gives an admissible n-point competitor of strictly smaller diameter. Apply the continuous lower bound for $M(R)$ and let $R$ increase to $D/2$ from below; D > 2 ensures radii of at least one are available. This proves the stated inequality for n, including the additive one. It requires neither continuity of $M$ nor a lattice hypothesis on the optimizer.

At all sufficiently large n, the pinned FP19 estimate for a contact-minimal triangle-free optimizer with f free sites gives $f>n+19D-\kappa D^2$. Substitution gives

$$
f>19D+1+\frac{\sqrt D}{16\pi\sqrt{2\rho}}.
$$

This improves the necessary number of independently movable sites. The free-site upper estimate required to prove the unrestricted conjecture remains open. [FP19 comparison in Reduction.Main](https://github.com/factory-ahmet-demirbas/erdos99-reduction/blob/6ac62e9246e8433fd5cec887b956282201c992be/SRC/Reduction/Main.lean)

Mingyu Jeong's December 3 preprint states a stronger unrestricted packing construction. In the proof of its Theorem 1, equation (8) gives at least $2\pi R^2/\sqrt3+(146/10000)R$ separated sites for every $R\geq200000$. Its boundary bands use multiple placements. The same limit therefore gives $n\geq1+\kappa D^2+(73/10000)D$ whenever $D>400000$. Combining with FP19 gives $f>1+(19+73/10000)D$ at sufficiently large cardinalities in that diameter range. These implications use the preprint's stated construction; no independent replay of that construction is part of this note. [Jeong, Theorem 1, equation (8)](https://hexagonmath.org/pdf/2612.00324v1)

## An exact finite certificate with no special functions

At radius 50, take the center with lattice-basis coordinates $(1/2,1/2)$. The quadratic form of the lattice is $Q(u,v)=u^2+uv+v^2$. Exact integer enumeration gives 9,078 sites and maximum fourfold squared radius 9,997. Thus these sites have diameter at most $\sqrt{9997}<100$. For comparison the translation mean for radius 50 is $5000\pi/\sqrt3<27500000/3031<9074$, using $\pi<22/7$ and $\sqrt3>433/250$. The following finite arithmetic verifies the certificate. The bounds on i and j include every solution because $Q(u,v)\geq(u^2+v^2)/2$.

```python
values = []
for i in range(-100, 101):
    for j in range(-100, 101):
        u, v = 2*i - 1, 2*j - 1
        q = u*u + u*v + v*v
        if q <= 10000:
            values.append(q)
assert len(values) == 9078 and max(values) == 9997
```

More generally $M(R)$ itself is computable by rational arithmetic when $R^2$ is rational. Translate a point of a maximizing cluster to the origin. Every site of the cluster then belongs to the finite set $V=\{v\in\Lambda:Q(v)\leq4R^2\}$. Enumerate centers at the sites of V, at midpoints of its pairs, and at circumcenters of its noncollinear triples. Count how many sites of V lie within squared distance $R^2$ of each center. The largest count equals $M(R)$. Indeed a smallest enclosing disk of the chosen cluster has such a center, has radius at most R, and encloses the cluster. Every counted disk is an admissible translate for the original maximum. The characterization of the smallest enclosing disk follows by separating its center from the convex hull of the sites on its boundary if that center could move inward. In the plane Carathéodory then leaves one point, a diameter pair, or a circumcircle triple. Circumcenters solve two linear equations with rational coefficients in lattice coordinates, so each comparison is exact.

## An elementary uniform proof from the lattice rows

The following separate proof gives
$$
 M(R)-\frac{2\pi}{\sqrt3}R^2\geq \frac{\sqrt{hR}}{5120000}
 \quad\text{for }R\geq2000h,\qquad h=\sqrt3/2.
$$
It uses only elementary chord lengths, derivatives, and averaging. The constant is smaller than the Fourier constant.

The triangular lattice has horizontal rows of spacing h and horizontal site period one in each row. Set $r=R/h$. For a vertical shift with phase $z\in[0,1]$, measured in rows inward from the top of the disk, average the number of occupied sites over one horizontal translation period. Each row contributes its chord length, so the conditional mean is
$$
 S(z)=2h\sum_{j\in\mathbb Z} f_r(z+j),\qquad
 f_r(s)=\begin{cases}\sqrt{s(2r-s)},&0\leq s\leq 2r,\\0,&\text{otherwise}.\end{cases}
$$
The row staggering disappears under horizontal averaging. Then $S$ is one-periodic, $S(z)\leq M(R)$, and $\int_0^1S(z)\,dz=\pi R^2/h$.

Use $\tau=1/256$ and the centered difference $\Delta_\tau g(s)=g(s+\tau)+g(s-\tau)-2g(s)$. Fix $0\leq z\leq\tau/100$. Single out the top row $j=0$ and the row $j_0$ nearest to the bottom tangency, choosing a nearest integer to $2r-z$. Put $g(s)=\sqrt{\max(s,0)}$. On this interval
$$
 \Delta_\tau g(z)\geq\sqrt\tau-2\sqrt{\tau/100}=\tfrac45\sqrt\tau.
$$
At every real b we have $\Delta_\tau g(b)\geq(\sqrt2-2)\sqrt\tau$. Indeed, scale to $\tau=1$. The second difference is nonnegative at $b\leq0$ and decreases on $[0,1]$ by direct differentiation. For $b>1$ its derivative is nonnegative by convexity of $s\mapsto1/\sqrt s$. Its minimum is attained at one. In particular the lower bound at the bottom row exceeds $-3\sqrt\tau/5$.

For arguments $|s|\leq1$ the error of approximating $f_r(s)$ by $\sqrt{2r}\,g(s)$ is at most $1/\sqrt{2r}$, by rationalizing the square root for $s\geq0$. By symmetry this approximation holds at the bottom with $s$ replaced by $2r-s$. All three arguments at the top are within one of zero, and all three at the bottom are within one of $2r$. Thus the sum of the two singled-out row differences is at least $\sqrt{2r\tau}/5-8/\sqrt{2r}$.

For the other rows, on $0<s<2r$ the exact curvature satisfies
$$
 |f_r''(s)|=\frac{r^2}{[s(2r-s)]^{3/2}}
 \leq\frac{\sqrt r}{\min(s,2r-s)^{3/2}}.
$$
During each of these second differences, every contributing argument stays at least $1/4$ of a row from both endpoints. Indeed, shifting by at most $\tau$ keeps all rows other than $j_0$ at distance at least $1/2-\tau$ from the bottom tangency and all rows other than zero at distance at least $1-z-\tau$ from the top. At any intermediate shift, split the contributing rows at the midpoint of the disk. The distances on either half start at or above $1/4$ and differ by one. The sum of their inverse powers $3/2$ is at most
$$
 2\sum_{m\geq0}(m+1/4)^{-3/2}
 \leq 2\left(8+\int_0^\infty (t+1/4)^{-3/2}\,dt\right)=24.
$$
Integrating the second derivatives against the triangular kernel $\tau-|u|$ on $[-\tau,\tau]$ bounds the total loss from these rows by $24\sqrt r\,\tau^2$. Rows identically outside the disk throughout this interval contribute zero.

Combining the inequalities, for $r\geq2000$,
$$
 \frac{\Delta_\tau S(z)}{2h}\geq
 \frac{\sqrt{2r\tau}}5-24\sqrt r\,\tau^2-\frac8{\sqrt{2r}}
 \geq \frac{\sqrt r}{200}.
$$
For example, after dividing by $\sqrt r$, the positive term exceeds $1/80$, the curvature loss is below $1/2000$, and the endpoint approximation loss is at most $1/250$. Since $S(z\pm\tau)\leq M(R)$, it follows that $M(R)-S(z)\geq h\sqrt r/200$ throughout an interval of length $1/25600$. Integrating the nonnegative function $M(R)-S(z)$ over one full period gives the displayed uniform lower bound.
