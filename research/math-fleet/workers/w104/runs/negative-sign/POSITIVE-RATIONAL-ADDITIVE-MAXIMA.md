# Exact differential maxima for positive fractions with additive inner cover

Let $1<a<b$ be odd coprime integers, let $h=(b-a)/2>1$, and suppose
$\gcd(b,2^m-1)=1$. Use the positive exponent $a/b$ modulo $2^m-1$.
Let $W$ be the canonical common polynomial generator of $A(z)=P_a(z)$,
$B(z)=P_b(z)$ from the [primitive-outer-quotient theorem](POSITIVE-RATIONAL-OUTER-PRIMITIVE.md),
where $P_j(X^2+X)=X^j+(X+1)^j$. Suppose that after an affine change
this generator is a monic additive polynomial over $\mathbf F_2$ with
$W(0)=0$. This includes $W(z)=z$. Write
\[
 f=\deg W,\qquad L=a(b-1)/(2f),\qquad H=h/f,\qquad
 P(U)=W(U^2+U),\qquad V=\ker(P).
\]
The finite binary vector space $V$ has $2f$ elements. Let $A_0,B_0$ be
monic polynomials such that $A=A_0(W)$ and $B=B_0(W)$. Define $\delta$ as
the penultimate coefficient of $B_0(T)^a$. Set $Q=2^m$, $d_m=|V\cap\mathbf F_Q|$.
The following is the exact differential uniformity for all sufficiently large
eligible $Q$. One uniform bound is $\sqrt Q\ge(2M+1)M^M$, $M=a(b-1)$.

| Degree-$m$ arithmetic coset on the $L$ outer sheets | $\Delta$ |
| --- | ---: |
| Contains the tag identity, and $P(U)=\delta$ has a solution in $\mathbf F_Q$ | $Ld_m$ |
| Contains the tag identity, and $P(U)=\delta$ has no solution in $\mathbf F_Q$ | $(L-1)d_m$ |
| Contains only odd tag permutations | $(L-2)d_m$ |

The tag identity test can be decided using the quadratic sign character of
$A_0(T)^b+yB_0(T)^a$ over $\mathbf F_2(y)$. Its geometric monodromy contains
$\mathrm{Alt}(L)$. Thus an odd-only coset occurs precisely in odd $m$ when
the sign is a nonzero constant Artin–Schreier character. The formula also
covers nonunit numerators.

## The geometric translation group

In physical coordinates $u=1/(1+w)$, $u^2+u=w/(1+w)^2=z$. The outer
tag of $u$ is $P(u)$. All labels above one generic tag form an affine
copy of $V$. Choose one $u_i$ over each of the $L$ outer tags $T_i$. The
$T_i$ are the roots of $A_0(T)^b+yB_0(T)^a$. The two terms have degrees
$L-H$ and $L$ with $H\ge2$, so their root sum is exactly $\delta$.
Consequently $S=\sum_i u_i$ satisfies $P(S)=\delta$ and is a finite constant.

Over algebraically closed constants a geometric automorphism acts by a tag
permutation and translations from $V$ on its paired affine fibres; it fixes
all elements of $V$. Its kernel $C$ on tags is an additive subgroup of
$V^L$, contained in the zero-sum space $E(V)$. The kernel is stable under the
plain permutation action of $\mathrm{Alt}(L)$ on its coordinates, since
translation offsets cancel on conjugation. We prove $C=E(V)$.

Fix any nonzero binary linear functional $\ell:V\to\mathbf F_2$. Collapse
each physical fibre modulo $\ker\ell$, leaving two sheets per tag. The
kernel on tags of this collapsed permutation action is exactly $\ell(C)$
coordinatewise. Suppose $\ell(C)$ consisted entirely of constant vectors.
Choose a set $B$ of $L-1$ tags containing the $H$ central zero tags.
There are exterior tags in $B$, since $L-H=b(a-1)/(2f)\ge b$.
The local zero-inertia subgroup fixing every exterior physical sheet is
transitive on all $2h$ central physical sheets, by the tame-index argument
in [the lift proof](POSITIVE-RATIONAL-ALL-DEGREES.md). Its collapsed image
is therefore supported on those central tags and transitive on their $2H$
sheets. Its normal closure $J$ in the preimage of the set stabilizer of $B$
is supported on $B$. The projection of $J$ on tags of $B$ is nontrivial and
normal in $\mathrm{Alt}(B)$ or $\mathrm{Sym}(B)$, hence contains
$\mathrm{Alt}(B)$. Here $H\ge2$, $L-H\ge b\ge7$, so $|B|\ge8$.
Also $J$ is transitive on the doubled sheets in $B$, since it is transitive
on tags and a central orbit includes both lifts of a tag.

A kernel element supported on $B$ cannot be a nonzero constant on all $L$
tags. Thus $J$ injects into its projected group. If its image is alternating,
the simple point stabilizer has no quotient of order two and cannot exchange
the two lifts. If its image is symmetric, transitivity on the doubled sheets
requires the tag stabilizer to act by its sign. The representation is the
coset action of $\mathrm{Sym}(B)$ on the cosets of
$\mathrm{Alt}(|B|-1)$. Every permutation fixing a physical sheet is even,
and the even subgroup has two separate orbits each containing exactly one
lift of every tag. But the original central inertia subgroup fixes exterior
physical sheets in $B$ and connects both lifts of a central tag. This is
impossible. Each nonzero $\ell$ must therefore see a nonconstant kernel vector.

It follows that the binary span of all $c_i+c_j$ for $c\in C$ is $V$,
as otherwise a nonzero linear functional would annihilate them. For any
such difference, relabel the two positions as 2 and 3. The vector
$b=c+(123)c$ is supported on the first three positions, with
$b_3=c_3+c_2$. Then $b+(345)b$ has just two possible nonzero
coordinates, both equal to $c_3+c_2$. Relabelling by alternating permutations
and adding produces every two-position vector with matching entries anywhere
in $V$. They generate the entire zero-sum space, proving the claim.

## Arithmetic maxima and special fibres

A degree-$m$ Frobenius coset element induces a tag permutation $\pi$. On
the fibre of tag $i$ it acts as $u_i+v\mapsto u_{\pi(i)}+t_i+v^Q$. Its
translations have sum $S^Q-S$. Conversely for any allowed $\pi$ every
translation pattern with this fixed sum is possible, by $C=E(V)$.
Put $J_m=(v\mapsto v^Q-v)(V)$. A fixed tag contributes $d_m$ fixed
physical sheets if $t_i\in J_m$ and zero otherwise. The sum $S^Q-S$
belongs to $J_m$ exactly when some $S+v$ is rational, or equivalently
$P(U)=\delta$ has a root over $\mathbf F_Q$. When the identity tag permutation
is available, put all compatible translations in $J_m$, or concentrate
an incompatible sum at one tag. If only odd permutations are available,
choose a transposition and put the entire translation sum on a moved tag.
These constructions attain the three upper bounds in the table.

For a maximizing permutation, the tuple of its fixed sheets has a geometric
orbit stable under the indicated Frobenius. Good rational points on the
resulting curve realize its full tuple for all large eligible fields.
The degree over the target of a selected ordered $i$-tuple is at most $M^i$
and its genus is at most $(i-1)M^i$, by the iterated Castelnuovo–Severi
argument in the outer-quotient theorem. Here $i\le M$. Hasse–Weil, deleting
the at most $2M+1$ branch or endpoint values, gives the stated bound.
At a ramified value the number of rational points above it is the average
fixed count on a local Frobenius coset of inertia; it is bounded by the
same maximum. Both defined endpoints already occur as $w=0,\infty$. The
exceptional point $w=1$ has no finite input and can be omitted. For other
rational $w$, the map $x=(1+w^b)^{-1}$ and equality of the $b$-th powers
of the derivative outputs yield the actual inputs and common output. The
invertibility of $b$ supplies both assertions.

The nontrivial-functional and pair-difference steps, arithmetic translation
criterion, and special $5/17$ calculation in the companion were checked
independently against the full permutation and physical-root actions.
