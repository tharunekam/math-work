# Exact eventual differential uniformity for coprime ratios of Gold indices

Let $1\le r<s$, $a=2^r+1$, $b=2^s+1$, and assume the odd integers $a,b$
are relatively prime. On $\mathbf F_{2^m}$ assume just
$\gcd(b,2^m-1)=1$. The positive power $a/b$ has the following exact
differential uniformity for all sufficiently large eligible $m$.
Put $g=\gcd(r,s)$.

| Ratio | Even $m$ | Odd $m$ |
| --- | ---: | ---: |
| $3/5$ | $12$ | $8$ |
| $5/17$ | $80$ | $36$ |
| Every other pair | $(2^r+1)2^{s-g+\gcd(m,g)}$ | $(2^r+1)2^{s-g+\gcd(m,g)}$ |

The thresholds in [the additive-inner theorem](POSITIVE-RATIONAL-ADDITIVE-MAXIMA.md)
and [the consecutive exception](POSITIVE-RATIONAL-ALL-DEGREES.md) are
effective. Inverting gives the same maximum for $b/a$ wherever both powers
are permutations. These are fixed rational ratios as the ambient degree
grows; $r,s$ are independent of $m$.

## The exact inner field and its rational translations

Write $T_j(z)=z+z^2+\cdots+z^{2^{j-1}}$. Over the physical coordinate
$u$ we have $z=u^2+u$ and
\[
 u^{2^j+1}+(u+1)^{2^j+1}=1+u^{2^j}+u=1+T_j(z).
\]
For additive polynomials the composition symbol of $T_j$ is
$(t^j-1)/(t-1)$ over $\mathbf F_2[t]$. The gcd of the symbols of $T_r,T_s$
is $(t^g-1)/(t-1)$, even when the individual polynomials have repeated
factors. Polynomial composition therefore gives both $T_r,T_s$ as
polynomials in $T_g$, and the Bézout identity writes $T_g$ as a sum of
polynomials in $T_r$ and $T_s$. The generated field is precisely
$\mathbf F_2(W)$ with $W=T_g(z)$. Its degree is $f=2^{g-1}$. Hence
\[
 P(u)=T_g(u^2+u)=u^{2^g}+u,\quad V=\mathbf F_{2^g},\quad
 d_m=2^{\gcd(m,g)},\quad L=a2^{s-g}.
\]
The outer denominator is $B_0(W)^a$, where
$B_0(W)=1+\sum_{j=0}^{s/g-1} W^{2^{gj}}$ has degree $2^{s-g}$. When
this degree is at least four its penultimate coefficient is zero, as its
nonconstant terms have power-of-two exponents. The same holds for $B_0^a$.
Therefore $\delta=0$, whose preimage under $P$ includes zero.

## Binary sheet sign at the poles

The $2^{s-g}$ outer pole centres are the affine binary space
\[
 \{T\in\mathbf F_{2^s}:\operatorname{Tr}_{\mathbf F_{2^s}/\mathbf F_{2^g}}(T)=1\}.
\]
This space has dimension $s-g$ over $\mathbf F_2$ and binary squaring acts
by an affine permutation. Any affine permutation on binary dimension at
least three is even. Translations move points in $2^{s-g-1}$ disjoint
transpositions, and elementary linear transvections in $2^{s-g-2}$; these
generate the affine group. At each pole the folded local extension is tame
of odd degree $a$. Label local branches by their leading coefficient against
$y^{-1/a}$. Binary Frobenius, keeping this uniformizer fixed, acts between
the blocks as $j\mapsto2j+c$ on $\mathbf Z/a\mathbf Z$. The translations are
even, and the fixed multiplier contributes the same sign at each of the even
number of centres. The total sheet sign at the poles is therefore just the
sign of binary squaring on the centres.

For $s-g\ge3$ this constructs an even element of the binary arithmetic
coset. The geometric group contains $\mathrm{Alt}(L)$ by the outer
primitivity theorem, so the binary and all subsequent cosets contain
the tag identity. The additive-inner formula gives $Ld_m$.

When $s-g=1$ we must have $g=1$, $s=2$, $r=1$. This is the consecutive
$3/5$ case. If $s-g=2$, then $g$ divides two. With $g=1$, we have $s=3$
and coprimality excludes $r=1$. For $r=2$ the three-term trace polynomial
has one rational root at $1$ above value one and three further roots in
one Frobenius 3-cycle over $\mathbf F_8$. Its even sign gives the same $Ld_m$
formula for $5/9$.

The remaining pair has $g=2,s=4,r=2$ and ratio $5/17$. Here $L=20$ and
the folded outer map is
\[
 (1+T)^{17}/(1+T+T^4)^5 .
\]
The four pole centres are the roots of the irreducible binary polynomial
$T^4+T+1$, a Frobenius 4-cycle. The geometric group here is *exactly*
$\mathrm{Alt}(20)$. At zero the two local indices are $3,17$ and at the
four poles the local index is five. Away from those locations the logarithmic
derivative has a zero only at $T=0$ since $A_0+B_0=T^4$.
The local index there is five: expanding $(1+T)^{17}+(1+T+T^4)^5$,
the first nonzero term is $T^5$. Thus all ramification is tame of odd
order and geometric inertia generates an even group. The already-proved
alternating containment gives equality. Binary Frobenius has odd tag sign,
so even $m$ attain $20\cdot4=80$ while odd $m$ attain $(20-2)\cdot2=36$.

The companion program independently enumerates all pole cycles in concrete
binary fields for the 25 coprime pairs $r<s\le9$. It also computes complete
finite-field derivative histograms in 187 eligible parameter–field triples,
without using the folded map. These finite checks verify the stated universal
upper bounds on their range; the proofs supply eventual attainment.
