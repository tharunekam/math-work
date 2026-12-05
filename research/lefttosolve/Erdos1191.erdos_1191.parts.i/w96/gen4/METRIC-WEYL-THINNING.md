# Prescribing a Sidon prefix while keeping original marks at their original locations

Let $A$ be an infinite Sidon subset of the natural numbers and let $F$ be any finite Sidon subset. Write $S(x)=|S\cap[1,\lfloor x\rfloor]|$. For each real $0<\beta<1/3$, there exists an infinite $G\subseteq A$ such that $F$ is the initial segment of $F\cup G$, this union is Sidon, and
$$
\lim_{x\to\infty}\frac{G(x)}{A(x)}=\beta .
$$
The fraction is independent of the size and span of $F$. All retained marks keep their original integer values.

## A multiplier for the full sequence

Write the increasing positive elements of $A$ as $a_1,a_2,\ldots$. For almost every real $\alpha\in[0,1]$, the fractional parts $\{\alpha a_j\}$ are uniformly distributed modulo one. Here is the metric argument. For a nonzero integer $h$, put
$$
V_{N,h}(\alpha)=\frac{1}{N}\sum_{j=1}^N\exp(2\pi i h a_j\alpha).
$$
Distinct $a_j$ give orthogonal integer frequencies, so integrating the squared modulus on $[0,1]$ gives $1/N$. At $N=k^2$ the sum of these integrals over $k$ is finite. Integrating the nonnegative series termwise shows that $\sum_k|V_{k^2,h}(\alpha)|^2$ is finite for almost every $\alpha$. At any such multiplier $V_{k^2,h}(\alpha)\to0$. If $k^2\le N<(k+1)^2$, then $|V_{N,h}-(k^2/N)V_{k^2,h}|\le(2k+1)/k^2$. Therefore the exponential averages converge to zero along all $N$. Intersecting the full-measure sets for all nonzero $h$ gives uniform distribution by Weyl's criterion. Indeed the convergence of means first holds for trigonometric polynomials, extends by uniform approximation to continuous periodic functions, and then holds for interval indicators by bounding them above and below with continuous functions of arbitrarily close integrals. This argument includes open intervals.

The metric theorem and the use of the middle-third interval in sum-free set constructions are classical. The interval must retain a margin here because the old marks shift one of the two sum ranges. [Aistleitner and Larcher on metric equidistribution](https://doi.org/10.1007/s00605-015-0860-2) · [Eberhard, Green and Manners on Erdős's interval argument](https://annals.math.princeton.edu/2014/180-2/p05)

## Placing the new marks

Set $B=\max(F\cup\{0\})$ and $\delta=(1/3-\beta)/2$. Since $0<\delta<1/6$, the interval $(0,\delta/(B+1))$ has positive length. Choose in it a multiplier with the uniform distribution property. Then $0\le\{\alpha f\}<\delta$ for every $f\in F$. Retain those $a_j$ for which $\{\alpha a_j\}$ lies in
$$
I=(1/3+\delta,\,2/3-\delta).
$$
Its length is $\beta$. The proportion retained among the first $N$ positive marks tends to $\beta$.

Remove every retained mark at most $2B$. For each positive difference of $F$ that is realized between two remaining marks, remove the upper endpoint of that pair. Sidon uniqueness makes this at most one deletion per positive difference. Indeed if $v-u=v'-u'>0$, the Sidon alternatives for $v+u'=v'+u$ give $(v,u)=(v',u')$. The other alternative would force $v=u$. Thus this second deletion removes at most $|\Delta^+F|\le\binom{|F|}{2}$ marks. Call the surviving set $G$. Both deletions are finite. Taking $N=A(x)\to\infty$ proves $G(x)/A(x)\to\beta$. Zero, if originally in $A$, was excluded from the positive enumeration. It remains available as a prescribed prefix mark if $0\in F$. The empty prefix is allowed.

Every new mark exceeds $2B$, so all old–old sums are below all sums involving a new mark. For two mixed sums to coincide with unequal new marks would require a common positive difference of $F$ and $G$. The deletions exclude this. A mixed sum has fractional part after multiplication by $\alpha$ in $(1/3+\delta,2/3)$. The fractional parts for two new summands add before reduction to a point of $(2/3+2\delta,4/3-2\delta)$. Its reduction lies in $(2/3+2\delta,1)\cup[0,1/3-2\delta)$, disjoint from every mixed-sum residue. This applies equally to doubled new marks. Within $F$ or within $G$, the Sidon property is inherited. These verifications include every possible equality of unordered sums.

## Density and the endpoint

Put $L(S)=\liminf_{x\to\infty} S(x)\sqrt{\log x/x}$. Because $F$ is finite and $A(x)\to\infty$, we have $(F\cup G)(x)/A(x)\to\beta$. Multiplying an eventually nonnegative sequence by a factor tending to $\beta>0$ gives
$$
L(F\cup G)=\beta L(A)
$$
in the extended nonnegative reals, also when $L(A)=0$ or $L(A)=\infty$. For an all-cutoff lower bound at any prescribed $\gamma<1/3$, choose $\beta\in(\max(0,\gamma),1/3)$. Then $G(x)\ge\gamma A(x)$ eventually, and $G(x)\ge\gamma A(x)-C$ for every $x\ge1$ with some finite $C$.

The supremum of the relative densities supplied by these open arcs is $1/3$. A single connected arc of length $t$ has double-sum arc of measure $\min(2t,1)$. Disjointness from even one translate of the original arc therefore forces $t\le1/3$. At equality the translate must occupy the entire complement up to endpoints. Two distinct old residues cannot both do so. This bounds the single-arc separation argument. The proof gives a possibly different $G$ for each $\beta<1/3$ and leaves open larger guaranteed densities for general undilated constructions.
