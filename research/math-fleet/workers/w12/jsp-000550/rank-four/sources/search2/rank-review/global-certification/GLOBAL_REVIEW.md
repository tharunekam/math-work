# Global squareclasses and local dimension for the surviving 4/3 cover

Let $K$ be the degree-six field of the 4/3 elliptic cover, $M$ the
degree-18 field obtained by adjoining a nonzero 2-torsion abscissa,
and $F$ its distinguished degree-nine subfield. The set of rational
primes used is $S_0=\{2,3,5,7,181\}$. In each field take all places
above $S_0$ and all infinite places. The producer's clean
`general/rank43/locals18.txt` and the sources identified in
`review.json` support a 42-dimensional global squareclass space,
24-dimensional norm kernel, and a four-dimensional 2-Selmer group.
The last dimension bounds the Mordell–Weil rank above by four.
It does not determine the rank within the independently established
range $2\le r\le4$.

## The degree-nine class group and the quadratic tower

The irreducible degree-18 model is $G(y^2)$ with $\deg G=9$. Squaring
the generator embeds $F$ in $M$; $M$ contains $\sqrt{-5}$ by exact
root extraction, and $F$ has odd degree, so $M=F(\sqrt{-5})$.
The independent NF computation gives signatures $(3,3)$ and $(0,9)$
and $|D_M/D_F^2|=80$. Therefore no finite place outside $S_0$ ramifies
in this quadratic extension. Of the 18 finite places in $S_F$, exactly
three are nonsplit; the three real places all become complex. The
remaining finite $S_F$ places split, giving $3+2(15)=33$ finite
places in $S_M$.

The Minkowski bound for $F$ is
$(4/\pi)^3 9!\sqrt{|D_F|}/9^9<190000$, verified by rational arithmetic
using $\pi>3.14$. Every class contains an integral ideal up to this
bound. If every prime ideal up to the bound is principal, factorization
of an ideal representing each class proves $h_F=1$. The producer's
`minkowski9.gp` enumerates all rational primes through 190000, all
prime ideals above each, and keeps precisely those with $p^f\le190000$.
It asks the provisional BNF for a generator but accepts it only after
checking equality of the two integral ideal HNFs. This witnesses
principality independently of how the generator was found. Its receipt
reports 17,140 successes. An independent `nfinit`-only enumeration
reproduced 17,140 ideals. The second enumeration checks coverage; the
producer supplies the checked principal-generator identities.

For $G_2=\operatorname{Gal}(M/F)$, the ordinary $S$-class version of
the ambiguous class-number formula gives
$$
 |\operatorname{Cl}_{S_M}(M)^{G_2}|
 =
 |\operatorname{Cl}_{S_F}(F)|
 \frac{\prod_{v\in S_F}[M_w:F_v]\prod_{v\notin S_F}e_v}
 {2[U_{F,S_F}:U_{F,S_F}\cap N_{M/F}(M^\times)]}.
$$
This is Li–Yu, Theorem 2.1, with trivial modulus and trivial subgroups
$C,D$. The subgroup in its denominator uses norms of arbitrary field
elements, not just norms of $S$-units. Here the two products give $2^6$
and 1. At the three real places and three nonsplit finite places, the
six quadratic Hilbert characters of five explicit elements of $F$
give a matrix of rank five over $\mathbb F_2$. The independent
checker verifies that each pivot's fractional ideal is supported on
$S_F$ and recomputes all signs and Hilbert symbols from its polynomial
coordinates. All 32 binary combinations have distinct images. Hence
the norm index is at least 32. The formula and $h_F=1$ bound the
positive integer on the left by one, so it equals one and the index
equals 32. This argument needs no completeness assumption about the
five sampled $S$-units. Any nontrivial 2-primary subgroup of the
finite $S$-class group of $M$ would have a nonidentity fixed point
under the order-two action: on its nontrivial 2-torsion subspace
$(\sigma-1)^2=0$. Therefore the $S_M$-class number is odd.

Primary source: J. Li and C.-F. Yu, *The Chevalley–Gras formula over
global fields*, J. Théor. Nombres Bordeaux 32 (2020), 525–543,
Theorem 2.1. https://doi.org/10.5802/jtnb.1133

## Why these classes and this prime set are complete

Write $M(S_M,2)$ for the squareclasses with even valuation outside
$S_M$. Its quotient by $U_{M,S_M}/U_{M,S_M}^2$ is
$\operatorname{Cl}_{S_M}(M)[2]$. Indeed, if outside $S_M$ the
principal divisor of $a$ equals twice $D$, the class of $D$ has order
at most two, and a trivial class lets one remove the square to obtain
an $S_M$-unit representative. Every 2-torsion ideal class arises in
this way. Thus Dirichlet's unit theorem gives dimension
$0+9+33=42$, including the single roots-of-unity bit. A candidate
generator can have nonzero *even* valuations outside $S_M$.
`membership18.gp` explicitly checks exactly that condition by
factoring all 42 principal ideals. Then 42 independent binary
valuation/residue character rows establish independence in the field
squareclass group, hence spanning by the known dimension. Reducing
compact unit exponents modulo two preserves the class, even if the
representative is no longer an $S$-unit. No provisional degree-18
ordinary class-group calculation is used as a theorem here.

The degree-18 model is the actual cubic Kummer algebra over $K$.
The independent checker embeds the degree-six field into $M$,
extracts a root of the complementary cubic and checks that
$d_0\bar h_0/(u-\theta)$ satisfies the elliptic two-division cubic.
That cubic is irreducible over $K$, and $[M:K]=3$, proving the
identification for this explicit embedding. Abstract degree alone
would not suffice.

The chosen $S_0$ contains the dyadic and all bad-reduction places
for the elliptic curve. Let $\delta$ be the original field $S$-unit
for mask 197633. The $18/17$ control gives the exact equality
$d_0=\delta R^2$, verified again in this review, so use the
isomorphic model with twisting scalar $\delta$. Before twisting,
the integral model has coefficients
$[0,\bar h_1,0,\bar h_0\bar h_2,\bar h_0^2]$, with
$$
 \Delta_1=16\bar h_0^2\operatorname{disc}(\bar h),\qquad
 |N_{K/\mathbb Q}(\Delta_1)|=2^{100}3^{150}5^{19}7^6 181^3 .
$$
After twisting the discriminant is $\delta^6\Delta_1$ and the model
is integral away from $S_0$, with unit discriminant at every such
place. This proves good reduction independently of prime factors in
a nonminimal presentation of the $d_0$ model.

The cubic norm on squareclasses lands in $K(S_K,2)$. It is surjective
because restriction gives a section: $N(u)=u^3\equiv u$ modulo
squares for $u\in K^\times$. The degree-six certificate in
`norm43_field.txt` reports `bnfcertify=1`, signature $(0,3)$, 15
finite $S_K$ primes and trivial $S_K$-class group. The target therefore
has dimension $3+15=18$,
so the true norm kernel has dimension $42-18=24$. The 18 independent
sampled norm-character rows give explicit equations for it. For a
good rational $p$ used here all fields are unramified; normalize
each factor at a place above $p$ by $p^{v_w(u)}$. Outside $S_0$ these
valuations are even, so normalization preserves the class. Finite
field norm carries a quadratic character into the quadratic
character of its preimage. Multiplying over the places above $v$
gives the row for the norm. The corrected `maps18.gp` performs this
normalization. Contracting primes by positive valuation of the second
generator of $(p,\alpha_v)$ works because all candidate primes
already lie over $p$. The independent checker verifies the partition,
the local degree sums and all uniformizer valuations at the fifteen
finite places over $S_0$.

## Local spans and the rank upper bound

For a given finite place $v$ of $K$, let $g_v$ be its number of
extensions to $M$. The cubic splits over $K_v$ into $g_v$ irreducible
factors, giving $\dim E(K_v)[2]=g_v-1$ for each of the three cubic
factorization types. The finite index of doubling on the formal
group adds $[K_v:\mathbb Q_2]$ to
$\dim E(K_v)/2E(K_v)$ if $v\mid2$ and adds zero otherwise. Thus the
source's target local dimension is exact. Above the unique dyadic
place it is $2-1+6=7$.

For a general Weierstrass model, an abscissa $X$ belongs to a local
point precisely when $4X^3+b_2X^2+2b_4X+b_6$ is a square. The
script accepts only witnessed square values; it can omit
two-torsion points because it stops only after reaching the known
dimension. The local Kummer coordinate is $X-\theta_{\min}$; under
the change of model $X_0=u^2 X+r$ the corresponding root becomes
$(\theta_0-r)/u^2$, giving the same squareclass. At each extension
place, separate valuation parity from the unit part. At odd places
the quadratic residue symbol suffices. At dyadic places the unit
class modulo squares is determined modulo
$\mathfrak p^{2e+1}$ by Hensel's lemma. The PARI call
`idealstar(...,1,2)` returns the group modulo squares, so its
discrete logarithms modulo two are valid binary coordinates.
Every sampled class is in the true image. A span reaching the
known target is the full image; an incomplete sample must not be
used to exclude other classes. All fifteen places attained the
target. At other places good reduction and odd residue characteristic
make the local image the unramified norm kernel. Both have dimension
$g_v-1$: monic integral cubic and separable reduction give even
valuations of each Kummer class, and the norm of the unramified
squareclasses has one independent bit. There are no real places of $K$.

The independent replay begins with the 42 explicit elements of $M$,
the 24 abscissas in $K$, and the original model. It factors each of
the 42 principal ideals and recomputes all 42 witness rows for their
global independence and all 18 norm rows. At each of the 15 places it
maps every local abscissa to the original cubic, verifies that the
right side is a local square, and computes the Kummer classes of the
local witnesses and the 42 global inputs. At the dyadic factors it
uses discrete logarithms in the full unit group modulo
$\mathfrak p^{2e+1}$, taking parity in the cyclic factors of even
order. This gives the same squareclass information in independent
coordinates.

Let $W$ be the direct sum of the 15 spans of witnessed local
classes, each embedded with zero norm coordinates. Let $V$ be the
span of the 42 explicit global columns with their norm coordinates
appended. Exact binary elimination gives
$\dim(W+V)-\dim W=38$. Every reported kernel mask maps into $W$,
and the four masks are independent. This yields exact 2-Selmer
dimension $42-38=4$ and Mordell–Weil rank between two and four.
The calculation leaves open whether either of the two residual
Selmer dimensions is represented by a further independent global
point.

    python3 review.py --gp /path/to/gp | cmp - review.json

The driver uses PARI number-field operations and exact Python integer
arithmetic. It does not initialize or certify any BNF.
