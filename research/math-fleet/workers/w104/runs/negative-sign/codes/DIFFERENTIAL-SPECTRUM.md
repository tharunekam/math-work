# Complete asymptotic differential spectra from the physical translation kernel

Consider a fixed proper positive fraction with monic additive common
right factor as in [the additive-inner theorem](../POSITIVE-RATIONAL-ADDITIVE-MAXIMA.md).
The case of trivial common factor and every coprime ratio of Gold indices
are included. Alternatively take any [proper mixed-sign fraction](../ALL-NEGATIVE-RATIONAL-MAXIMA.md)
with coprime odd numerator and denominator of absolute value greater than one.
In both cases the physical fibres over each outer tag are affine copies of
a binary group $V$ and the geometric translation kernel is the full zero-sum
space $E(V)$. In the mixed-sign case $V=\mathbf F_2$ and the generic sum
of physical lifts is rational over $\mathbf F_2$. The [positive consecutive
case](../POSITIVE-RATIONAL-ALL-DEGREES.md), with unrestricted translations,
is included by the modification below.

For a fixed eligible $Q=2^m$ let $L$ be the number of outer tags in a generic
fibre, $d=|V(\mathbf F_Q)|$, and let $\theta=0$ for geometric tag group
$\mathrm{Sym}(L)$. For geometric $\mathrm{Alt}(L)$ take $\theta=1$ if the
$m$th Frobenius is even on tags and $\theta=-1$ otherwise. In the zero-sum
case put $r_m=d$ if the constant equation for the sum of lifts has a solution
over $\mathbf F_Q$, and $r_m=0$ otherwise. In the unrestricted-translation
case put $r_m=1$. Define the explicit polynomial
\[
 G_m(X)=\sum_{j=0}^{L-2}\frac{(X-1)^j}{d^j j!}
   +(1+\theta)\frac{(X-1)^{L-1}}{d^{L-1}(L-1)!}
   +(1+\theta)r_m\frac{(X-1)^L}{d^L L!}.
\]

Write $D(y)=|\{x:f(x+1)+f(x)=y\}|$ for the ordinary power derivative. For
$0\le k\le L$, the number of ground-field outputs with $D(y)=dk$ equals
\[
 \boxed{\quad Q[X^k]G_m(X)+O_{a,b}(\sqrt Q).\quad}
\]
All other multiplicities occur at only $O_{a,b}(1)$ outputs. The parameters
of the polynomial depend periodically on $m$. The error constant is uniform
in $m$ for the fixed rational exponent. In the mixed-sign case the endpoint
at output one can add two inputs to a regular rational-map count, affecting
only that one output. This formula is for the entire output spectrum and is
independent of a unit assumption on the numerator.

## Ordered physical lifts and factorial moments

Restrict first to target values away from branch or endpoint values. There
are only boundedly many exclusions. A rational tag fibre is either empty or
a coset of $V(\mathbf F_Q)$ on physical rational points. Thus $D(y)=dZ(y)$
for the number $Z(y)$ of outer tags carrying rational lifts. The physical
rational map counts the actual derivative since taking the $b$-th power is
a bijection over an eligible field. In the reversed positive orientation
the target is additionally inverted, also a bijection on the regular locus.

For $j$ ordered distinct outer tags with one physical lift over each,
the rational-point count above $y$ is $d^j(Z(y))_j$, where
$(z)_j=z(z-1)\cdots(z-j+1)$. The components of this tuple curve are the
orbits of the geometric monodromy action on such lifted tuples.

* For $j\le L-2$ the tag group is $j$-transitive. Every choice of the $j$
  lifts is reachable by geometric translations, since one unused coordinate
  can absorb the required group sum. There is one geometric orbit, defined
  over the binary field.
* For $j=L-1$ the lifts are still freely adjustable on the chosen coordinates.
  The symmetric tag group has one orbit; the alternating tag group has two.
  Even arithmetic Frobenius fixes both and odd Frobenius interchanges them.
  The number of rationally stable geometric components is therefore $1+\theta$.
* For $j=L$ and zero-sum translations, in each tag-ordering orbit the sum of
  the selected physical lifts is a complete invariant on their lifts. Every
  element of the constant root torsor occurs and the kernel acts transitively
  on lifts with that sum. Geometric automorphisms fix the sum and arithmetic
  Frobenius acts on it by field powering. Thus the component labels are the
  ordering orientation, if present, and the independent sum value. Exactly
  $(1+\theta)r_m$ components are stable. For the full translation kernel there
  is no sum constraint or invariant, giving the same count with $r_m=1$.

On a Frobenius-stable geometric component Hasse–Weil counts
$Q+O_{a,b}(\sqrt Q)$ good points. Intersections, branch fibres and boundary
points contribute $O_{a,b}(1)$ because each tuple has bounded length and
all maps have fixed finite degree. An unramified rational tuple lies on a
unique component. Consequently
\[
 \sum_{\text{good }y}\binom{Z(y)}j
 =\frac{c_jQ}{d^j j!}+O_{a,b}(\sqrt Q),
 \qquad
 c_j=\begin{cases}
 1&j\le L-2,\\
 1+\theta&j=L-1,\\
 (1+\theta)r_m&j=L.
 \end{cases}
\]
Using $X^Z=\sum_j\binom Zj(X-1)^j$ proves the spectrum formula coefficient
by coefficient. The fixed numerical parameters range over a finite set;
the estimate applies along every residue class of $m$.

For $3/5$ the even-degree limiting proportion of twelve-input outputs is
$1/23040$, and the odd-degree proportion of eight-input outputs is $1/384$.
For $5/17$ the corresponding proportions for its maximal regular fibres
are $2/(4^{19}20!)$ in even degrees and $1/(2^{18}18!)$ in odd degrees.
See [the Gold-ratio theorem](../GOLD-RATIOS-EXACT.md) for the signs and
translation groups. For fixed $d$ and increasing $L$, the polynomial agrees
with the Taylor expansion of $\exp((X-1)/d)$ through degree $L-2$ in $X-1$.
This is also the corresponding list of exact limiting factorial moments.

The companion enumerates the finite cosets independently of the curve count.
It iterates each tag permutation and each vector of binary translation
classes, computes the fixed usable tags, then compares their exact rational
frequencies with the coefficients above. It checks all 72 combinations of
$3\le L\le6$, $d=2,4$, three allowed tag signs and three translation constraints.
