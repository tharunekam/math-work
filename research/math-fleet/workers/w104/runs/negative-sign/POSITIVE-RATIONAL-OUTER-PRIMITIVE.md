# The primitive outer quotient and a lower bound growing with the denominator

For coprime odd integers $1<a<b$ with $b-a>2$ put $h=(b-a)/2$ and
$K=a(b-1)/2$. Set $z=X^2+X$ and write $A(z)=X^a+(X+1)^a$,
$B(z)=X^b+(X+1)^b$. Let $W$ generate the common function field
$\mathbf F_2(A,B)$ inside $\mathbf F_2(z)$, normalized to be a polynomial.
Define $f=\deg W$, $L=K/f$, $H=h/f$, and
\[
 c=\min(L-2,L-H+1).
\]
Over every sufficiently large $\mathbf F_Q$, $Q=2^m$, in which $b$ is prime
to $Q-1$, the differential uniformity of the positive power $a/b$ is at
least $2c$, and thus at least $2b$. One effective condition is
$\sqrt Q\ge(2c+1)[a(b-1)]^c$. In particular, for a fixed numerator
and denominator the lower bound does not require $a$ to be a unit.

When $f=1$, the corresponding eventual maximum is **exactly** the
two-character formula of [the primitive-family paper](POSITIVE-RATIONAL-PRIMITIVE-MAXIMA.md),
including its effective bound. This extends its original hypothesis on
$\gcd(a-1,b-1)$ to a generic polynomial gcd condition that is necessary and
sufficient for primitivity of the folded map. The consecutive pair $b=a+2$
has the [separate exact formula](POSITIVE-RATIONAL-ALL-DEGREES.md). It also
satisfies the eventual $2b$ lower bound for $a\ge5$. For $3/5$ its exact
odd-degree maximum is eight.

## The outer quotient is always primitive

The [common-factor construction](../negative-powers/ALL-POSITIVE-PROPER-RATIONALS.md)
factors the folded cover as $F(z)=A(z)^b/B(z)^a=U(W(z))$ over $\mathbf F_2$.
It proves $f\mid(a-1)/2$, $f\mid(b-1)/2$, $f\mid h$ and $H\ge2$. Inertia at
target zero on the $L$ sheets of $U$ has one distinguished orbit $S$ of size
$H$ and all other orbits have size $b$. It contains a subgroup transitive on
$S$ fixing every exterior sheet. Every nontrivial block for the geometric
action on the outer sheets has size at least $b/f>2H$. This last assertion
follows because any geometric inner field of original index strictly below
$b$ contains the canonical field $k(A,B)$, for $k=\overline{\mathbf F}_2$.

Suppose there is a block system with block size $t>1$ and take its block $C$
meeting $S$. Since $t>2H$, it contains an exterior sheet. The supported
inertia subgroup fixes that sheet; hence it preserves $C$ and forces all of
$S$ inside $C$. The full inertia now preserves $C$, since it stabilizes $S$
and any translate of $C$ meeting $C$ equals $C$. Its description at zero gives
$t=H+i b$ with $i\ge1$. The block count $r=L/t$ satisfies $r<a/(2f)<b$.
Modulo $b$, both $K$ and $h$ equal $-a/2$, and $f$ is invertible; thus
$L\equiv H\pmod b$. We also have $t\equiv H\pmod b$ and $\gcd(H,b)=1$.
The identity $rt=L$ forces $r\equiv1\pmod b$. As $0<r<b$ one has $r=1$.
This proves geometric primitivity. The nonsingleton Jordan set $S$ occupies
strictly less than half the degree. The geometric group therefore contains
$\mathrm{Alt}(L)$ by Praeger–Shalev, Section 3, Theorem 3.1(ii),
[DOI](https://doi.org/10.1017/S1446788700002895).
Consequently the original folded cover is primitive if $f=1$, and is
imprimitive if $f>1$, because its polynomial inner map then gives a proper
block system. With $f=1$, every later step of the cited two-character proof
uses this alternating containment and the same zero inertia, so its
conclusion follows unchanged.

## Rational sheets over every binary extension

Use the physical cover $w\mapsto z=w/(1+w)^2$; inversion on $w$ exchanges
the two inputs in a translate pair. Inertia at zero has a subgroup
fixing all physical sheets outside the $2h$ central sheets and transitive
on those $2h$ sheets. Its index on excluding the exterior clusters divides
$b$, coprime to $2h$. Thus the stabilizer of each of the $H$ tags in $S$
is transitive on its $2f$ physical lifts. This is the ramification calculation
from [the all-degree lift](POSITIVE-RATIONAL-ALL-DEGREES.md).

The alternating group is transitive on ordered $c$-tuples of distinct tags
because $c\le L-2$. Within any such ordered tuple we may move one specified
member into $S$ and place the $c-1$ others outside $S$, since $c-1\le L-H$.
Lift that permutation to the geometric group of the physical map. The local
tag stabilizer can then adjust the chosen member to any of its physical lifts
while fixing every other chosen lift. Conjugating back and treating each
coordinate in turn proves that the complete inverse image of the outer
ordered $c$-tuple orbit is one geometric orbit. This orbit and its integral
curve are defined over $\mathbf F_2$. Good rational points yield $c$ physical
sheets with distinct outer tags, thus $c$ distinct reciprocal pairs. The
$b$-power map is bijective over $\mathbf F_Q$, so these give $2c$ distinct
inputs $x=(1+w^b)^{-1}$ and $x+1$ of a single actual derivative fibre.

The identity $L-H=b(a-1)/(2f)$ gives $L-H\ge b$. Together with $H\ge2$,
this proves $L-2\ge b$ and $L-H+1\ge b+1$. More precisely, the lower count
is $(a-1)b/f$ if $H=2$ and $(a-1)b/f+2$ when $H\ge3$.

For the stated effective bound put $M=a(b-1)$. A selected ordered
$i$-tuple field has degree at most $M$ over the field of the first $i-1$
sheets and degree at most $M^{i-1}$ over its last rational coordinate.
These two subfields generate it. The Castelnuovo–Severi bound gives
$g_i\le M g_{i-1}+M^i$, starting with $g_1=0$. Hence $g_c\le(c-1)M^c$.
There are at most $2M-2$ geometric branch values by Riemann–Hurwitz, and
the component degree is at most $M^c$. Deleting their fibres and those
of $0,1,\infty$ costs at most $(2M+1)M^c$ points. Hasse–Weil supplies a
remaining point under the asserted square-root condition.

## Computing the common degree

For a second independent variable $T$, $f$ is the degree in $T$ of
\[
 \gcd\!\left(A(T)-A(z), B(T)-B(z)\right)\quad\text{over }\mathbf F_2(z).
\]
The common generic solutions are exactly the conjugates over the generated
function field, equivalently the roots of $W(T)-W(z)$. They are simple
because $A$ is separable. As the two polynomials are monic in $T$ and
primitive, their bivariate polynomial gcd has the same degree. The code
builds $A,B$ using the recurrence $P_j=P_{j-1}+zP_{j-2}$, $P_0=0$,
$P_1=1$, then computes the gcd directly in $\mathbf F_2[T,z]$.
