# All positive integral sections on a cover prescribing one mark

**Theorem.** Fix positive integers $a<b$ and $u$. Let $D$ be the squarefree part of $(1+au)(1+bu)$ and put $c=(Dz^2-1)/u$. This parameter includes every positive integral $c$ for which $u$ is a mark, using an integral $z$. Suppose $x,y\in\mathbb Q(z)$ satisfy $y^2=(1+ax)(1+bx)(1+cx)$ as a rational-function identity. If $x$ is positive and integral for infinitely many integral $z$ with $c$ positive and integral, then either $x=u$ or $x=(c-a-b)/(ab)$. Both functions give rational sections. Positivity and integrality of the regular mark at an individual parameter still require the stated value to be a positive integer.

**Geometry of the cover.** Use the coordinates and elliptic surface of FixedPairSections.md. The quadratic map to the $c$-line ramifies only at $-1/u$ and infinity. The former is a smooth fiber of the initial surface. The three finite $I_2$ fibers each split into two $I_2$ fibers. At infinity the old $I_0^*$ acquires good reduction. Indeed, taking $s=1/z$ and minimizing by $X'=s^2X,Y'=s^3Y$ gives distinct limiting roots $0,-aD/u,-bD/u$. These six $I_2$ fibers exhaust the singular fibers. The surface over the projective line has Euler number 12, a section, and fundamental line bundle of degree one, hence is a rational elliptic surface. Shioda–Tate yields geometric Mordell–Weil rank $10-2-6=2$.

The invariant subgroup for the involution $\sigma:z\mapsto-z$ contains the nontorsion old point $P$. The anti-invariant subgroup contains the prescribed point $U$ with $x=u$ and $y=z\sqrt{D(1+au)(1+bu)}$. Its specialization at infinity on the good elliptic curve is nontorsion, as proved below. The invariant and anti-invariant parts over $\mathbb Q$ therefore have dimensions one each. On the anti-invariant subgroup the good-fiber specialization has trivial kernel. For a nontorsion point in the kernel, a nonzero multiple would equal a nonzero multiple of $U$ after killing torsion, contradicting the specialization of $U$. A torsion point reducing to the identity must already be the identity, by the formal group in residue characteristic zero.

By polynomial division, a rational $x(z)$ that is integral at infinitely many integers is a polynomial. If it is nonconstant, the minimal abscissa $X'=s^2abc\,x$ has a pole at $s=0$, so this section $S$ reduces to the identity there. The same holds for $\sigma S$. Their difference is anti-invariant and specializes to the identity, and hence $\sigma S=S$. The full section descends to $\mathbb Q(c)$. FixedPairSections.md now gives the regular mark. A positive constant $x$ gives a quadratic in $z$ with nonzero leading term and zero linear coefficient; such a polynomial can be a rational-function square only if its constant term is zero. This gives $x=u$.

**Infinite order of the prescribed point at infinity.** Divide the limiting abscissae by $bD/u$ and put $r=a/b$. The three roots have normalized abscissae $0,-r,-1$ with $0<r<1$. The prescribed point has normalized abscissa $t=au\ge1$. All division formulas below are invariant under this scale, regardless of whether its square root is rational. Mazur's theorem on the actual curve over $\mathbb Q$ with full rational two-torsion allows nontrivial orders $2,3,4,6,8$. A point with normalized abscissa $t\ge1$ has none of the first three orders. In fact the nonzero two-torsion has nonpositive abscissa, the three-division polynomial $3t^4+4(1+r)t^3+6rt^2-r^2$ is positive, and duplication gives
$$v=\frac{(t^2-r)^2}{4t(t+r)(t+1)}>0.$$
The double is still in the real identity component, where the only finite two-torsion is at zero. Moreover $v\ge(t-1)^2/(4t)>1$ for integer $t\ge6$, so the double cannot have order three or four in this range.

It remains to test $1\le t\le5$. Order eight would require $v^2=r$, because doubling a point at $v$ must give zero. Order six would require $3v^4+4(1+r)v^3+6rv^2-r^2=0$. Clearing denominators gives the homogeneous polynomials orderEight and orderSix in OneMarkedCover.lean with $r=k/l$. At $t=3$, the latter factors as $(k-l)(5k+27l)$ times the displayed homogeneous sextic. Neither linear factor can vanish for $0<r<1$. The following primes certify that the remaining forms have no rational projective root, since a primitive integral pair would reduce to a point on the projective line modulo each prime.

| $t$ | Order eight | Order six (residual at $t=3$) |
|---:|---:|---:|
| 1 | 3 | 19 |
| 2 | 5 | 79 |
| 3 | 5 | 5 |
| 4 | 3 | 23 |
| 5 | 7 | 59 |

The pinned Lean 4.33.1 kernel checks the homogeneous factorization and all ten complete projective-line enumerations. The reduction, Mordell–Weil rank and specialization arguments are the mathematical proof above. Standard elliptic surface facts are in Schütt–Shioda, *Elliptic surfaces*, arXiv:0907.0298. The torsion input is Barry Mazur, *Rational isogenies of prime degree*, Inventiones Mathematicae 44 (1978).
