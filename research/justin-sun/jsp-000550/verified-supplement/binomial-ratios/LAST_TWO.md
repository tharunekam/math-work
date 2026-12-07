# Two unrestricted five-term binomial equations

Let $F(X)=X(X^2-1)(X^2-4)$. For positive centers $3\le x<y$, the equation $3F(y)=4F(x)$ has precisely the solution $(17,18)$. The equation $F(y)=3F(x)$ has no solution. Equivalently, for $5\le N<M$, the first binomial equation has just $(N,M)=(19,20)$, since $F(N-2)=120\binom N5$. This uses no divisibility, LCM or disjointness assumption. For arbitrary integer centers each equation has the 25 zero-product pairs in $\{-2,-1,0,1,2\}^2$; the first additionally has $(17,18),(-17,-18)$. Indeed, outside these five roots $F$ has the same sign as its argument, is odd, and is strictly increasing for arguments at least three.

## The signed Abelian logarithm

Let $(a,b)=(3,4)$ or $(1,3)$, with $aF(y)=bF(x)$, $t=y/x$, and $\alpha=(b/a)^{1/5}$. Then $1<t<\alpha<5/4$, since $F(x)/x^5$ strictly increases for $x\ge3$. The equation in $u=x^{-2}$ reads
$$
at^5-b-5(at^3-b)u+4(at-b)u^2=0.
$$
As $b/a>t$, one has $0<\alpha^5-t^5<5(b/a)u$ and $0<\alpha-t<4u$. Put
$$
 f(t)=9a^2t^6+16ab t^5-50ab t^3+16ab t+9b^2,\quad
 z=5(at^3-b)-8(at-b)u .
$$
Thus $P=(t,z)$ lies on $C:z^2=f(t)$; $P_\alpha=(\alpha,5(a\alpha^3-b))$ is its pole at $u=0$. For both ratios $T^5-b/a$ is irreducible, as the valuation of $b/a$ at 3 is prime to 5. Both curves are smooth. Write $D_P=[P-O_+]$, $D_\alpha=[P_\alpha-O_+]$ with $z/t^3\to\pm3a$ at $O_\pm$. The inequality $b-a\alpha^3>2/5$ gives $f(\alpha)>4$. On $[1,5/4]$, $|f'|<7000$. For $x\ge100$ the entire segment between $t$ and $\alpha$ has $f>1$, and $|z-5(a\alpha^3-b)|\le(60a(5/4)^2+8b)u<1$. The negative sheet therefore gives a real Abel integral $v$ from $P_\alpha$ to $P$ in the coordinates dual to $dt/z,t\,dt/z$, with $0<\lvert v_1\rvert<4/x^2$ and $|v_2|<5/x^2$. Smaller positive centers enter the eventual finite enumeration.

## Integral groups, the trace, and the heights

Both full rational Jacobians are torsion-free of rank four. The two included Magma V2.30-1 inputs and outputs give proved finite-index and complete flags using MordellWeilGroup. All fixed finite points below have positive ordinates and represent their classes minus $O_+$. The signed determinants are recomputed from the actual four coordinate rows in the full basis.

| $b/a$ | Four controls $G_i$, in log order | Signed determinant | Coordinates of $\operatorname{Tr}D_\alpha$ in the full basis |
|---|---|---:|---|
| $4/3$ | $(-1,21),(1,3),(-2,60),(2,84)$ | $3$ | $(4,-6,0,-1)$ |
| $3$ | $(-1,12),(1,6),(-2,15),O_-$ | $-1$ | $(-2,4,2,-1)$ |

The printed index 1 refers to the complete submitted point list. Use $s=3,1$ in these respective rows, so that $sD_P=\sum n_iG_i$ with integral $n_i$. The divisor of $z-5(at^3-b)$ has poles of order three at each infinity and simple zeros at the five conjugates of $P_\alpha$ and at $R=(b/a,5(a(b/a)^3-b))$. This follows from $25(at^3-b)^2-f(t)=16(at^5-b)(at-b)$. Thus $\operatorname{Tr}D_\alpha=3[O_--O_+]-[R-O_+]$. Each trace has a full-basis coordinate prime to 5, so $D_\alpha-D_P$ is nontorsion for every rational point $P$. The independent good-reduction computations trace.gp and torsion.gp also give a finite check.

For coefficient 3 the Galois group is $S_6$ by the factorizations at 7, 11 and 23, giving geometric endomorphism ring $\mathbb{Z}$ by Zarhin. Coefficient $4/3$ has a separate proof. At 19 and 29 the Frobenius pairs $(a_1,a_2)$ are $(-4,36)$ and $(-2,-30)$. In each ordinary reduction every positive power of Frobenius generates its non-Galois quartic CM field with unique quadratic subfield. These real subfields are respectively $\mathbb{Q}(\sqrt 6)$ and $\mathbb{Q}(\sqrt{89})$. The centralizer and specialization argument gives geometric endomorphism algebra $\mathbb{Q}$, hence absolute simplicity. The integer replay checks both point counts and the auxiliary irreducibilities in the complete [endomorphism proof](https://github.com/tharunekam/math-work/blob/86982321ee793bf21d9e7c5a8133d9b572545925/research/math-fleet/workers/w12/jsp-000550/descent/sources/general/ENDOMORPHISM_CERTIFICATES.md). [Zarhin, Theorem 2.1](https://arxiv.org/abs/math/9909052).

In the standard even-sextic Kummer coordinates a representative for $D_P=P+O_--(O_++O_-)$ is
$$
(0,x^3,x^2y,16abxy^2+48a^2y^3-30abx^3-48a^2y+48abx).
$$
For example the fourth coordinate before scaling is $16ab t^2+18a^2t^3+6az$, by letting the second affine point approach $O_-$. Hence $h_\kappa(D_P)\le3\log x+\log5000$. The certificate interpolates the multiplication-by-two quartics on 148 distinct Mumford point pairs for $4/3$ and 180 for $3$ using a rank-135 interpolation matrix for 136 unknowns after reduction by the Kummer equation. Existence of the tuple is the classical Kummer duplication formula; uniqueness up to scalar and exact evaluations on all input rows identify the tuple. Its integer coefficient row norms yield $\hat h-h_\kappa\le(1/3)\log\max_i\Vert \delta_i\Vert _1$ over every number field. In the reverse direction the degree-nine Macaulay identities express a common integer times each coordinate ninth power through the Kummer quartic and the duplication quartics. Apply the product formula to their common denominator, then sum the geometric series. Full construction details and the arithmetic normalization are given in the [shared arithmetic proof](https://github.com/tharunekam/math-work/blob/86982321ee793bf21d9e7c5a8133d9b572545925/research/math-fleet/workers/w12/jsp-000550/descent/sources/general/ratio6_12-arch-shared/ARITHMETIC_INPUTS.md). The local source and receipts give the following independently reproducible bounds.

| $b/a$ | $h_\kappa-\hat h\le$ | $\hat h-h_\kappa\le$ | Gram least eigenvalue exceeds | $\hat h(2G_i)<$ | $\hat h(2D_\alpha)<$ |
|---|---:|---:|---:|---:|---:|
| $4/3$ | 58 | 10 | $1/10$ | 13 | 35 |
| $3$ | 40 | 8 | $1/50$ | 8 | 16 |

For the Gram matrix, heights of all $128G_i$ and $128(G_i+G_j)$ are enclosed by primitive rational coordinates and the two discrepancies. Rational midpoint eigenvalue bounds subtract the maximum interval-error row sum and verify all leading principal minors. For the pole, $a\alpha$ is integral and all conjugates have magnitude less than four. The primitive integral polynomial coordinates of $32D_\alpha$ bound its absolute projective height at every place. The resulting canonical bound divides by $16^2$ to give the displayed height of $2D_\alpha$.

## Primitive periods and effective initial bound

For $4/3$, the three upper roots of the sextic lie in the radius $1/200$ disks centered at $(-1849+1307i)/1000,(-390+399i)/1000,(1054+50i)/1000$. The lower roots are the conjugates. The double cover of the upper hemisphere is a once-bordered torus. Lift each straight arc between successively listed upper roots, returning on the other sheet. These two integral cycles have oriented intersection of magnitude one, and their conjugates give the basis for the lower half. The sums with their conjugates form the primitive real period basis. The upper integrals use the leading square-root coefficient $9$. For each positive-sheet finite control of abscissa $t_i$ the doubled log is $-2\int_{t_i}^\infty(1,t)\,dt/\sqrt f$. The doubled pole log is $-2\int_{-\infty}^\alpha(1,t)\,dt/\sqrt f$, following the negative sheet from $O_+$ at negative infinity. The exported infinity control is omitted from this rank-four lattice. The full topological and Hermitian formula for this branch pattern is given in the [conjugate-pairs period proof](https://github.com/tharunekam/math-work/blob/86982321ee793bf21d9e7c5a8133d9b572545925/research/math-fleet/workers/w12/jsp-000550/descent/sources/c/ratio32-real-periods/REAL_PERIODS.md).

For 3 the real roots are in radius $1/200$ disks centered at $-4.529,-2.341$; the upper roots are in disks with centers $-.439+.611i,1.207+.215i$. From the larger real root $b_0$ the straight arcs to the two upper roots and their conjugates have no crossings except at their shared endpoint. Their four doubled lifts in angular order have alternating intersection matrix with all upper entries one, Pfaffian one, so form an integral basis. Conjugate sums again give primitive real periods. Write $J(t)=\int_t^\infty(1,w)\,dw/\sqrt{f(w)}$, $K=J(b_0)$. The doubled finite logs are $-2J(t_i)$, the doubled infinity class has log $-4K$, and the doubled pole log is $2(J(\alpha)-2K)$. The path follows the positive sheet down to $b_0$ and continues back along the negative sheet. The [real-branch period proof](https://github.com/tharunekam/math-work/blob/86982321ee793bf21d9e7c5a8133d9b572545925/research/math-fleet/workers/w12/jsp-000550/descent/sources/c/remaining-real-periods/REAL_PERIODS.md) derives the intersection and period-norm formulas.

The 512-decimal enclosures use certified complex Gauss integration on endpoint-regularized straight arcs. Two contour integrations at 12,000 and 18,000 decimal places, respectively for 3 and $4/3$, use bounded fixed-point Taylor recurrences and different rectangular paths per run. Each rectangle encloses the required branch points, as checked by rational Rouché bounds in geometry.py. A curve with two real roots also uses a one-branch rectangle to compute the signed integral through $b_0$. The last omitted dyadic interval next to $\alpha$ has $f>1$ by the derivative bound above; each doubled coordinate error there is less than $4\cdot2^{-L}$ at internal bit precision $L$. Every stored high-precision component lies inside its independently integrated 512-place interval. The reciprocal period matrix has row-sum norm below three. The tangent metric for $2\Theta$ has largest eigenvalue below 35. All entries of the seven chosen vectors have magnitude below two, so their squared polarized norms are below 280. [Fixed-point recurrence and remainder estimates](https://github.com/tharunekam/math-work/blob/86982321ee793bf21d9e7c5a8133d9b572545925/research/math-fleet/workers/w12/jsp-000550/descent/sources/c/ratio2-real-periods/HIGH_PRECISION.md).

Write $P_0$ for the real period matrix, $u_1,\ldots,u_4,u_5$ for the doubled logs of the controls and the pole. There is an integral row $\beta=(n_1,\ldots,n_4,-s,m_1,m_2)$ such that
$$
 2sv=\sum n_i u_i-s u_5+P_0m .
$$
For $X=\log x$ the arithmetic bounds give $\Vert n\Vert _2^2\le9\cdot50(3X+19)$. Inverting the period matrix and using $\sum|n_i|\le2\Vert n\Vert _2$ gives $\Vert \beta\Vert _\infty<1300\sqrt{1+X}$. Put $d=\gcd(\beta)$, and let $\phi:J^7\to J$ have coefficient row $\beta/d$, which is split over $\mathbb{Z}$ by Bézout. At the algebraic tuple $p=(2G_1,\ldots,2G_4,2D_\alpha,0,0)$, $d\phi(p)=2s(D_P-D_\alpha)$ is nontorsion. Thus $\phi(p)$ is nontorsion.

Use Gaudron Theorem 3.1, formula (14), with $g=14,t=2,D=5,H=0,y=1$ and $\mathcal W_0=\operatorname{Lie}\ker\phi$. Any connected algebraic subgroup of the product with the additive group is of the form $V\times B$, since homomorphisms from and to the vector part and abelian quotients vanish. Geometric simplicity gives $\phi(B)=J$ or 0. The first case has surjective projection to the tangent quotient. In the second case no nonzero multiple of $p$ is in the subgroup. This is the required hypothesis (1). At finite places the primitive row splits on Néron models; at infinity the tangent quotient has the norm of $J$ divided by $\Vert \beta/d\Vert _2$. Its height is $-h_F+\log(\pi/2)+2\log\Vert \beta/d\Vert _2$. Distance to the graph of the quotient map is at most $\Vert 2sv\Vert _M<300/x^2$. [Gaudron, §§3.1–3.3 and §4.3](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf).

All branch values $t_j$ have absolute value below 68 and $9a^2t_j$ are algebraic integers with all pair differences below 12,000. By Thomae the eighth powers of the ten nonzero even theta coordinates are projectively products of twelve integral scaled branch differences, up to roots of unity. Thus $h_\Theta\le(12/8)\log12000+\log4<16$, giving $|h_F|<2000$ by Pazuki's comparison $|h_\Theta-h_F/2|\le96\log16\log(\max(h_\Theta,1)+2)$. Take Gaudron's $\log a_i=1000, \varepsilon=e,\ \log b'=5(2020+\log(1+X))$; his integer in (9) is below 11000. Formula (14) gives
$$
 2X\le\log300+K(22000+5\log(1+X)),\qquad
 K=160^{1664}\,105(1+5\cdot11000\cdot1000)^7<10^{3800}.
$$
Tangency of the concave logarithm at $5\cdot10^{3800}$ gives $X<10^{3806}$, so every coefficient of the original integral row has magnitude below $10^{2000}$. cutoff.py checks all numerical inequalities using integers and rationals. [Pazuki, Corollary 1.3](https://arxiv.org/abs/0907.1458). [Hyperelliptic Thomae formula](https://www.ams.org/tran/2019-372-10/S0002-9947-2019-07764-4/S0002-9947-2019-07764-4.pdf).

## Two lattices and exhaustive integer scales

Append to the seven-dimensional identity two columns obtained by rounding $Q$ times the seven numerical rows. Each endpoint has rounding error at most one. If $\Vert \beta\Vert _\infty\le B$ and $x^2\ge10sQ/B$, the last two coordinates in the lattice vector have magnitude at most $8B$, and its squared length is at most $135B^2<(12B)^2$. Its fifth coefficient is $-s\ne0$. Each lattice verifier checks an exact unimodular change of basis and a lower bound on all its Gram–Schmidt orthogonal lengths by integer determinants.

For $Q=2^{34000},B=10^{2000}$, both certified minima exceed $2^{9714}>12B$, giving $x<10^{4119}$. The arithmetic and inverse-period bounds now give $\Vert n\Vert _2<4000$ and $\Vert m\Vert _\infty<50000$, even after rounding $4119$ up to $4200$. For $Q=2^{96},B=10^5$, both minima exceed $2^{27}>12B$, using the 512-place enclosures. Therefore $x<10^{13}$.

Set $D=2^{192},A=\lfloor D\alpha\rfloor$ and $p/q=y/x$ in lowest terms. Then $|Aq-pD|q\le5D$ because $q^2<D$. Choose successive convergents $h/k,h'/k'$ of $A/D$ with $k\le q<k'$; the last denominator exceeds $10^{13}$. The approximation bound $|Ak-hD|\le D/k'$ gives $|pk-hq|\le5k/q+q/k'\le6$. The terminal script enumerates all 13 integer determinant values and the complete arithmetic progression of allowed denominators per value, clipping to the cap. If $x=gq,y=gp$ then $w=g^2$ satisfies
$$
 (ap^5-bq^5)w^2-5(ap^3-bq^3)w+4(ap-bq)=0.
$$
The leading coefficient never vanishes because $b/a$ is not a rational fifth power. Testing its discriminant, both signs, divisibility and squareness exhausts every natural scale. The 188 primitive directions for $4/3$ give just $(17,18)$; the 187 for 3 give none.

## Reproduction

From this directory, run the commands below. The default replay uses Python 3 and SymPy. It checks the endomorphism inputs in a temporary directory, all four lattice minima, the height and period bounds, the group coordinates and both terminal sets. To regenerate native arithmetic use PARI/GP 2.17.2. To regenerate the six integrations use python-flint 0.9.0 with FLINT 3.6.0, a C++17 compiler and GMP. The two .m files can be resubmitted independently to Magma. Their full-rank Mordell–Weil results are the computer-algebra input to this proof.

    sha256sum -c LAST_TWO_SHA256SUMS
    sha256sum -c DEPENDENCIES.sha256
    python3 replay.py | cmp - replay.json
    python3 replay.py --gp /absolute/path/to/gp | cmp - replay.json
    python3 replay.py --integrals | cmp - replay.json

The unrestricted statement concerns two particular scalar equations in length five. It has no quantification over longer LCM intervals.
