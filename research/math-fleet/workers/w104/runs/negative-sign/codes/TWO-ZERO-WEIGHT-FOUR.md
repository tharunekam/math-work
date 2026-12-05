# Weight-four words of binary cyclic codes with two fixed powers

Let $a,b$ be nonzero coprime signed integers and put $Q=2^m$, $n=Q-1$.
Let $A_4(m)$ count subsets of four distinct elements of $\mathbf F_Q^\times$
whose $a$-powers and $b$-powers each sum to zero. These are the weight-four
words of the binary cyclic code with zeros $\alpha^a,\alpha^b$ for any
primitive $\alpha$. The exact formula below also applies when neither
exponent is invertible modulo $n$.

For the asymptotic statement remove the powers of two separately, use
simultaneous sign and swap to fix either $1<a<b$ or the mixed-sign pair
$-a,b$ with $a,b>1$ odd. For a positive pair let $W$ generate the common
field of the two folded positive polynomials as in the
[outer-quotient theorem](../POSITIVE-RATIONAL-OUTER-PRIMITIVE.md) and put
$P(U)=W(U^2+U)$. Let $e_m$ be the number of geometric irreducible components
of $P(U)=P(V)$, other than $U=V$ and $U=V+1$, stable under the
$2^m$-power Frobenius. Then
\[
 A_4(m)=\frac{1+e_m}{24}Q^2+O_{a,b}(Q^{3/2}).
\]
For every proper mixed-sign pair the same formula holds with $e_m=0$.
Thus every such pair has quadratically many weight-four words in every
sufficiently large extension degree. The leading coefficient is $1/24$
for a primitive positive folded map. For an additive common quotient it
is $(|\ker(P)\cap\mathbf F_Q|-1)/24$. For coprime Gold indices
$2^r+1,2^s+1$ it is $(2^{\gcd(m,r,s)}-1)/24$.

## An exact count from ratios

For $w\in\mathbf F_Q^\times\setminus\{1\}$ set
$A(w)=1+w^a$, $B(w)=1+w^b$. When both are nonzero put
$R(w)=A(w)^b/B(w)^a$. Let $N_y$ count such $w$ with $R(w)=y$.
Inversion fixes $R$ and pairs all these $w$. Set $g_a=\gcd(|a|,n)$,
$g_b=\gcd(|b|,n)$. For each multiplicative coset $C$ modulo the subgroup
of $b$-th powers, let $u_C$ count the $w$ with $A(w)=0$ and $B(w)\in C$.
For each coset $D$ modulo the $a$-th powers let $v_D$ count the $w$ with
$B(w)=0$ and $A(w)\in D$. Since $a,b$ are coprime the two zero sets are
disjoint on the allowed $w$, of respective sizes $g_a-1,g_b-1$. Then
\[
 \frac{24A_4(m)}{Q-1}
 =
 \sum_{y\ne0}N_y(N_y-2)
 +g_b\sum_C u_C^2-2(g_a-1)
 +g_a\sum_D v_D^2-2(g_b-1).
\]

To see this, orient and order both pairs of a partition of a four-set.
There are $3\cdot2\cdot2^2=24$ choices. Write the pairs as
$(x,xw)$ and $(xk,xkv)$, with $x\in\mathbf F_Q^\times$. Their two-coordinate
syndromes agree exactly when $k^aA(v)=A(w)$ and $k^bB(v)=B(w)$.
For nonzero factors these equations have a unique common solution if and
only if $R(v)=R(w)$. Indeed if $pa+qb=1$, $\alpha=A(w)/A(v)$ and
$\beta=B(w)/B(v)$, the condition $\alpha^b=\beta^a$ gives
$k=\alpha^p\beta^q$ with both required powers; uniqueness uses the same
Bézout identity. The two pairs are then equal as unordered pairs precisely
for $v=w,w^{-1}$. Distinct pairs cannot share just one member: cancellation
of a shared column would give equality of both powers of two positions,
hence equality of positions by coprimality. This gives the first sum.

If both $A$-values vanish, the sole remaining equation in $k$ has $g_b$
solutions exactly when the two $B$-values belong to the same coset.
This includes the coincident pair for $v=w,k=1$ and for $v=w^{-1},k=w$,
once each. After subtracting these choices the count is
$g_b\sum_Cu_C^2-2(g_a-1)$. The other zero case is symmetric. Multiplying
the total number of relative shapes by the $Q-1$ choices of $x$ proves
the identity. Both boundary sums are bounded in terms of $a,b$ alone.
The identity can be evaluated with one pass over the multiplicative
group after the field logarithm table is available.

## Why the asymptotic coefficient has this form

The first sum counts ordered pairs of physical ratios $w,v$ from distinct
reciprocal pairs on the same regular target fibre, together with the
finitely many additional pairs above branch values. Pass to
$U=1/(1+w)$, $V=1/(1+v)$; inversion becomes $U\mapsto U+1$. On the
geometric curve of equal targets, the locus of distinct outer tags is
one geometric orbit of ordered physical sheets by the independent physical
lifts in [the positive rational proof](../POSITIVE-RATIONAL-OUTER-PRIMITIVE.md).
It is defined over $\mathbf F_2$ and gives a geometrically integral
component. In the positive consecutive case the alternating group on
tags and independent flips give the same conclusion. For other positive
pairs all further ordered pairs lie on $P(U)=P(V)$; the diagonal and
translate give the two disallowed shapes. The polynomial $P$ is separable
because the folded input polynomials have simple roots and nonzero
derivative. Thus the generic same-tag equation has distinct roots, and
its geometric components describe precisely the additional possibilities.
They all dominate the target. For a proper mixed-sign pair the primitive
alternating tag action and its full even translation group make the
different-tag physical pairs one orbit, and there are no other allowed
pairs above the same tag. The negative proof is in
[the exact signed theorem](../ALL-NEGATIVE-RATIONAL-MAXIMA.md).

For a fixed geometrically irreducible component stable in degree $m$,
Hasse–Weil on its normalization counts $Q+O_{a,b}(\sqrt Q)$ good rational
points. Omitting its points at infinity and over the finitely many
excluded or branch values costs $O_{a,b}(1)$. A nonstable component can
contain rational points only at its finitely many intersections with a
distinct conjugate. Consequently the first sum is
$(1+e_m)Q+O_{a,b}(\sqrt Q)$. The exact count implies the asserted leading
term. In the additive case all same-tag factors are the lines
$U=V+t$ with $P(t)=0$. Exactly $|\ker(P)\cap\mathbf F_Q|-2$ additional
lines are stable. The [Gold-ratio calculation](../GOLD-RATIOS-EXACT.md)
identifies that translation group as $\mathbf F_{2^{\gcd(r,s)}}$.

The accompanying computation uses logarithms to count ratio shapes and
boundary cosets. Independently for $m\le9$, it constructs the actual
two-coordinate columns and enumerates all pair syndromes. Two disjoint
pairs with the same syndrome give a codeword; each four-set has three
partitions. The small-field verification includes positive and mixed
signs, zero coordinates in intermediate syndromes, and cases in which
both check exponents are nonunits. It also includes singleton examples
to test the exact identity outside the hypotheses of the displayed
asymptotic coefficient.
