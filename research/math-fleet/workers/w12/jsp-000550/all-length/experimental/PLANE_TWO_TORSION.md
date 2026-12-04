# The seven length-five plane Jacobians have no rational two-torsion

For each $b/a\in\{2,3,4,6,12,3/2,4/3\}$, let $C$ be the smooth
projective plane quintic $aF(y)=bF(x)$, $F(t)=t^5-5t^3+4t$. Then
$$
                         J_C(\mathbb Q)[2]=0 .
$$
In particular every rational function $f\in\mathbb Q(C)^\times$ having
even order at all geometric affine points of $C$ is a rational constant
times a square of an element of $\mathbb Q(C)^\times$. This includes all
products of arbitrary polynomials and rational functions whose finite
divisor is supported with even multiplicity on the grid.

## The two double covers

The quintic is smooth at infinity, where its five distinct slopes
satisfy $a t^5=b$. They form one Galois orbit: a rational prime has
a valuation on $b/a$ not divisible by 5, so the valuation of a fifth
root has reduced denominator 5, forcing its extension degree to be
at least 5. For affine smoothness note the polynomial identity
$F'(X)\mid 3125F(X)^4-47500F(X)^2+82944$, obtained by division.
If $v$ and $rv$ are critical values for a rational $r=b/a>1$, the two
resulting quadratic equations in $v^2$ give
$v^2=82944(r^2+1)/(47500r^2)$. But the discriminant of the
quadratic $3125z^2-47500z+82944$ is $2^4\,5^5\,29^3$, a nonsquare,
a contradiction. Both partial derivatives cannot vanish on the curve.

The involution $\sigma:(x,y)\mapsto(-x,-y)$ fixes exactly the origin
and the five infinity points. These are precisely the ramification
points of the degree-two quotient $\pi:C\to D$. On $x\ne0$ set
$t=y/x$ and $u=x^2$. The quotient equation is
$(at^5-b)u^2-5(at^3-b)u+4(at-b)=0$, with smooth projective
hyperelliptic model
$$
 Z^2=\Phi(t)=9a^2t^6+16ab t^5-50ab t^3+16ab t+9b^2 .
$$
The sextic is irreducible for every ratio. Reduce at 7 for
$2,3,4,12,3/2$ and at 11 for $6,4/3$. The leading coefficient
is nonzero and the gcd with $X^{p^j}-X$ is one for every $j=1,2,3$.
A reducible sextic has a factor of degree at most three. The adjacent
standard-library checker supplies each remainder and verifies the gcd.
In particular the sextic is squarefree, $D$ has genus two, and its
six geometric hyperelliptic branch points form one Galois orbit.

## An equivariant description of invariant two-torsion

For a ramified double cover $\pi:C\to D$ in characteristic zero
with involution $\sigma$ and finite geometric ramification set $B$,
there is a Galois-equivariant exact sequence over an algebraic closure
$$
 0\longrightarrow J_D[2]\xrightarrow{\pi^*}
 (J_C[2])^\sigma\longrightarrow
 \{S\subset B:\#S\text{ even}\}/(S\sim B\setminus S)
 \longrightarrow0 .
$$
Here the final group law is symmetric difference. We give the divisor
argument to justify both descent and the Galois action.

Every $\sigma$-invariant divisor class admits an invariant divisor
representative over the algebraic closure. Indeed if
$\sigma A-A=\operatorname{div}(u)$ then $u\sigma u$ is a nonzero
constant. Rescale $u$ so that $u\sigma u=1$. If $u=-1$, $A$ is
already invariant. Otherwise $g=1+u$ satisfies $g/(\sigma g)=u$,
so $A+\operatorname{div}(g)$ is invariant. For an invariant
degree-zero representative, take the subset $S$ of ramification
points at which its coefficient is odd. Nonramified orbits have
two points with equal coefficient, so $S$ is even.

Two invariant representatives differ by $\operatorname{div}(h)$
with $\sigma h=\pm h$. For invariant $h$ all branch-point orders
are even, by pullback from $D$. For anti-invariant $h$ the order at
*every* branch point is odd: a local parameter can be chosen with
$\sigma t=-t$ since the cover is simply ramified, and the leading
term in the Laurent expansion changes by $(-1)^{\operatorname{ord}h}$.
Thus changing representative preserves $S$ up to complement. This
construction, independent of all choices, commutes with Galois.

The map $\pi^*:J_D\to J_C$ is injective: if the pullback of a divisor
is principal, its generating function has invariant divisor, hence
is invariant or anti-invariant. The latter would give odd coefficients
at every branch point, impossible for a pullback. An invariant
generating function descends to $D$, proving the original divisor
principal. If the subset class of an invariant divisor is zero,
make its branch coefficients even by subtracting the divisor of an
anti-invariant function when necessary. Such a function exists in the
quadratic function-field extension. The resulting invariant divisor is
a pullback: keep the shared coefficients on two-point orbits and halve
the coefficients at ramified points. If the initial class is killed by
2, injectivity shows that its preimage is also killed by 2.
This proves kernel exactness.

For surjectivity take even $S$ and form
$A=\sum_{P\in S}P-(\#S/2)\pi^*Q_0$ for any geometric point $Q_0$ of
$D$. Its double is the pullback of a degree-zero divisor on $D$.
Multiplication by two on $J_D$ is surjective over the algebraic
closure. Adding a suitable pullback divisor class to $[A]$ therefore
makes its double zero without changing its subset class. The claimed
sequence follows.

## Descent of rational two-torsion

Apply this sequence first to $D\to\mathbb P^1$. Its hyperelliptic
involution acts by $-1$ on $J_D$, since each point plus its conjugate
is a fiber and all fibers are linearly equivalent. Thus $J_D[2]$
is the group of even subsets of the six branch points modulo
complement. Each nonzero class has a unique representative of size
two. The transitive Galois action on the six roots of $\Phi$ admits
no invariant two-element subset. Hence $J_D(\mathbb Q)[2]=0$.

Now take $T\in J_C(\mathbb Q)[2]$. Its norm $\pi_*T$ belongs to
$J_D(\mathbb Q)[2]$ and is zero. Since
$\pi^*\pi_*T=T+\sigma T$, and $T=-T$, the class is $\sigma$-invariant.
Its branch subset modulo complement is Galois-invariant. The unique
representative omitting the rational origin is therefore itself
Galois-invariant; no Galois element can exchange it with its complement.
It is an even subset of the single orbit of five infinity points, hence
empty. By the exact sequence $T=\pi^*V$ for a unique $V\in J_D[2]$.
Uniqueness makes $V$ Galois-invariant, thus zero.

Finally, the orders of a rational $f$ at the five infinity points
are all equal. If all its affine orders are even, degree zero gives
that five times this common order is even, and hence every order is
even. The rational divisor $\operatorname{div}(f)/2$ is then a
rational 2-torsion class, so is principal. It has a rational
generating function: its principal Riemann--Roch space is
one-dimensional after base change and descends to $\mathbb Q$.
Consequently $f=cg^2$ with $c\in\mathbb Q^\times$ and
$g\in\mathbb Q(C)^\times$. This proves the asserted obstruction for
all degrees; quadratic covers ramified at affine points are outside
its scope. It does not determine all integral points of $C$.

    python3 verify_two_torsion.py > two-torsion.json
