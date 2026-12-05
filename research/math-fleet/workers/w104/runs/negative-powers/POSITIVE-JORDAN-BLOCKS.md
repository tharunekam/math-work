# A divisor criterion for positive rational exponents

Let $a<b$ be coprime positive odd integers with $a>1$, set $h=(b-a)/2\ge3$ and $K=a(b-1)/2$, and let $n=2m$, $q=2^m$ with $\gcd(ab,q^2-1)=1$. Suppose the following conditions hold.

1. $\gcd(K,h)=1$, or $\gcd(K,h)=2$ and the folded map of the [gap-four argument](POSITIVE-GAP-FOUR.md) has no geometric deck involution. The latter condition holds whenever $a$ or $b$ has binary weight at least three. When both are $1+2^i$ and $1+2^j$, it also holds if $\gcd(i,j)=1$.
2. Every positive divisor $s$ of $K$ with $s>h$ satisfies $s\ge5$ and $s>\min(1+(h-1)^2,4h+6)$.

Then the exponent $a/b$ modulo $q^2-1$, its reciprocal and their Frobenius rotations have differential uniformity at least six when $q\ge32K^6$. For example $a=47$, $b=59$ gives $h=6$ and $K=29\cdot47$. The prior necessary congruence $\gcd(n,v_2(b-a))=2$ is automatic in this example.

## The permutation group on a block

Use the geometric monodromy $G$ of the separable, degree-$K$ folded map $F(z)=M_a(X)^b/M_b(X)^a$ with $X^2+X=z$. Its zero fibre has one cluster $S$ of $h$ geometric sheets at infinity, and the other clusters have odd tame ramification index $b$. The kernel $N$ of the inertia action on those other clusters fixes their sheets pointwise. The geometric tame extension of degree $b$ of the completed base field is unique inside a fixed separable closure, so the quotient by $N$ has order dividing $b$. The full inertia is transitive on $S$. Its normal subgroup $N$ has equicardinal orbits there, and their number divides both $h$ and the index of $N$. Since $\gcd(h,b)=1$, $N$ is transitive on $S$.

Choose an inclusion-minimal $G$-block $B$ containing $S$, allowing the entire set of sheets. Consider any system of nontrivial subblocks for the setwise block stabilizer $G_B$ on $B$. Such subblocks and their translates under $G$ give a block system on the entire set. The group $N$ lies in $G_B$. If a subblock meets both $S$ and its complement, every element of $N$ fixes the exterior point, hence preserves the subblock; the subblock must contain $S$ by transitivity. This contradicts minimality. Otherwise $S$ is a disjoint union of whole subblocks. Their size divides both $K$ and $h$. The first hypothesis excludes this possibility: size two would give a degree-two intermediate extension of the sheet field, hence a deck involution, exactly as in the [involution proof](POSITIVE-GAP-FOUR.md). The same argument rules out $B=S$, since $h\ge3$ and $h\nmid K$. Thus the action of $G_B$ on $B$ is primitive and contains a subgroup transitive on $S$ fixing the nonempty complement pointwise. Jordan's theorem makes this action doubly transitive. [*Extensions of a theorem of Jordan on primitive permutation groups*](https://www.cambridge.org/core/journals/journal-of-the-australian-mathematical-society/article/extensions-of-a-theorem-of-jordan-on-primitive-permutation-groups/B851AA15BF4D44B37B23544444676E71)

## A permutation moving only two or three sheets

Write $s=|B|$ and choose a nonidentity element $u\in G$ of smallest mover support among elements fixing the complement of $B$ pointwise. Its support $D$ has size $t\le h$ because $N$ acts nontrivially. Fix $x\in D$. For uniform $g$ in the stabilizer of $x$ in $G_B$, the support of $v=gug^{-1}$ is $gD$. Double transitivity gives the mean

$$\mathbb E|D\cap gD|=1+\frac{(t-1)^2}{s-1}.$$

If $s>1+(h-1)^2$, some overlap consists of $x$ alone. Two permutations whose supports meet at exactly one moved point have a commutator which is a single 3-cycle: with the convention $uvu^{-1}v^{-1}$, the moved set is $\{x,u(x),v(x)\}$. Thus the group contains a 3-cycle supported in $B$.

There is also a linear bound. Suppose $t\ge4$. Let $I=|D\cap gD|$. The bad event $u(x)\in gD$ has probability $(t-1)/(s-1)$, and on this event $I\ge2$. On the complementary event $u$ and $v$ cannot commute, since $v$ moves $x$ and fixes $u(x)$. Moreover the commutator moves at most $3I$ points: the places where $uv$ and $vu$ differ lie in $D\cap gD$ or its preimages under $u,v$. The conditional mean satisfies

$$\mathbb E[I\mid u(x)\notin gD]\le\frac{s+t^2-4t+2}{s-t}.$$

If $s>4h+6$, then $(t-3)s>4t(t-3)+6$. Consequently three times this conditional mean is strictly less than $t$. Some nonidentity commutator fixing the exterior of $B$ would move fewer than $t$ points, contradicting minimality. Hence $t\in\{2,3\}$ in this range.

## Alternating groups and every Frobenius coset

The primitive block action now contains either a pure transposition or a pure 3-cycle, supported on $B$ in the full set of sheets. In the former case, its conjugates under $G_B$ generate the supported symmetric group on $B$ using the connected graph argument from the [gap-four proof](POSITIVE-GAP-FOUR.md). In the latter case, their supports form a connected 3-uniform hypergraph on $B$ by primitivity, and they generate its supported alternating group. To see the generation assertion, alternating groups on intersecting sets of size at least three generate the alternating group of their union. For two or more common vertices, cycles involving these and each new vertex generate the larger group. For just one common vertex, the commutator of 3-cycles meeting there supplies a cycle joining it with one vertex from each side, reducing to the preceding case. Proceed along intersecting hyperedges.

On all $K$ sheets use the hypergraph of supports of **all** 3-cycles of $G$. It is preserved both by $G$ and by its arithmetic normalizer. One connected component contains $B$, so by transitivity every component has size at least $s\ge5$. The full supported alternating group of each lies in $G$. In any arithmetic Frobenius coset choose a lift, and multiply by a geometric element that brings the image of one component back to itself. On that component a further supported even permutation makes the resulting restriction either the identity or a transposition. It fixes at least three sheets. The resulting geometrically integral ordered-triple component over $\mathbb F_q$ therefore gives a genuine six-input derivative fibre by the genus, Hasse–Weil and lifting bounds of the [gap-four proof](POSITIVE-GAP-FOUR.md).

## Unbounded gaps and numerators

For every even $h$ divisible by three there are infinitely many odd $a$ satisfying the first condition with $\gcd(K,h)=1$ and such that every prime divisor of $K$ exceeds $4h+6$. Choose $a\equiv3\pmod4$ and $a\equiv2\pmod3$. For each other odd prime $p\le4h+6$, avoid $a\equiv0$ and $a\equiv1-2h\pmod p$. The Chinese remainder theorem gives a full arithmetic progression. These restrictions also ensure $\gcd(a,2h)=1$, and neither $a$ nor $b=a+2h$ is divisible by three. For each such pair choose infinitely many $m$ congruent to one modulo all multiplicative orders of $2$ at the prime factors of $ab$. Then $\gcd(ab,2^{2m}-1)=1$. This allows, for example, all gaps $2h=3\cdot2^{2j}$ with $j\ge1$, for which the valuation obstruction still allows infinitely many eligible degrees.
