# All but one quadratic–cubic direction have power growth

Let $A$ be an $n$-site $B_3$ set of integers of diameter $T$. Translate it into $[0,T]$. For a projective direction $v=[u:w]\in\mathbb P^1(\mathbb R)$, mark a site by $f_v(a)=ua^2+wa^3$ and let $G_v=\{(a,f_v(a)):a\in A\}$. Write $C_3=\binom{n+2}{3}$ and $K_v=|4G_v|/C_3$. A nonzero rescaling of a direction does not affect these cardinalities.

For every pair of distinct directions $v,v'$,
$$
 K_vK_{v'}\ \ge\ \frac{(n+3)^2}{16n M},\qquad
 M=\max\left(1,\max_{1\le m\le (2T)^3}\tau(m)\right).
$$
In particular, on any polynomial-diameter family $T\le n^C$, at most one direction can have fewer than $n^{7/2-o(1)}$ different marked four-sums, with the finite threshold specified by the displayed inequality. If one direction has $n^{3+\theta+o(1)}$ marked four-sums, every other one has at least $n^{4-\theta-o(1)}$. These statements hold for individual finite blocks. Changing the origin translates the projective direction by an invertible linear change modulo affine functions. In particular one may test the family of ordinary cubes after arbitrary different integer shifts of the original sites.

## Disjoint physical representations and a divisor bound

At a fixed physical sum $S$, let $r_S$ count unordered multisets of four sites with that sum. Any two different such multisets have disjoint support: cancel a shared site and the $B_3$ property identifies the remaining triples. Thus $r_S\le n$ and $\sum_S r_S=\binom{n+3}{4}$.

For one representation write $Q=\sum a_i^2$ and $C=\sum a_i^3$. At fixed $S,Q,C$, at most $M$ four-multisets occur. This is the divisor injection in [PhysicalFourSumMomentFibres.md](PhysicalFourSumMomentFibres.md) and [FourSumDivisorInjection.lean](FourSumDivisorInjection.lean). Concretely the product of the three complementary pair imbalances is determined by $S,Q,C$ and has absolute value at most $(2T)^3$. If nonzero, the nonnegative imbalance $c+d-a-b$ of a sorted quadruple $a\le b\le c\le d$ determines a positive divisor and, together with $S$, both complementary pair sums, whose unordered pairs are recovered by $B_2$. The zero case is unique by $B_2$. Thus $M=T^{o(1)}$ as $T\to\infty$.

Let $L_v(S)$ be the number of distinct marked totals above $S$. The values in two distinct directions determine $Q,C$ by inversion of a nonsingular real two-by-two matrix. Hence
$$r_S\le M L_v(S)L_{v'}(S).$$
Using $r_S\le n$ and summing,
$$\sqrt{|4G_v|\,|4G_{v'}|}\ \ge\ \sum_S\sqrt{L_v(S)L_{v'}(S)}
\ \ge\ \frac{\binom{n+3}{4}}{\sqrt{Mn}}.$$
Division by $C_3$ proves the stated finite bound. Restricting to four distinct sites additionally gives $|4G_v|\,|4G_{v'}|\ge4\binom n4^2/(Mn)$, since these four-site supports in each fibre are pairwise disjoint.

An irrational ratio $u/w$ (with $w\ne0$) separates all joint integer labels outright: equality $u\Delta Q+w\Delta C=0$ then forces both differences to vanish. The same holds for any rational direction absent from the finite list perpendicular to a nonzero difference of two joint labels at equal physical total. Such a direction has exactly $J$ labels in the notation below.

For any prime $p>3$ one can also mark in the finite height group $\mathbb F_p$. Distinct projective directions in $\mathbb P^1(\mathbb F_p)$ recover $Q,C$ modulo $p$. At fixed integer $S$ the identity for the product of the complementary pair imbalances determines that product modulo $p$. Its actual signed value lies in $[-(2T)^3,(2T)^3]$. Thus the same product inequality holds with $M$ replaced by $M(1+\lfloor2(2T)^3/p\rfloor)$. This costs only one residue-lifting factor, because the single product already controls the physical multiplicity.

## Simultaneous bounds in arbitrarily many directions

Let $B_S$ be the set of distinct joint pairs $(Q,C)$ at physical total $S$, and put $J=\sum_S|B_S|$. Then $\binom{n+3}{4}/M\le J\le\binom{n+3}{4}$. For every finite family $\mathcal V$ of distinct projective directions,
$$\sum_{v\in\mathcal V}\left(\frac{J}{|4G_v|}-1\right)\le n-1.$$
Indeed, Cauchy's inequality shows that the number of ordered pairs of distinct joint labels at identical physical and projected totals in direction $v$ is at least $J^2/|4G_v|-J$. Two distinct planar joint labels have identical projection in at most one projective direction. Summing over directions therefore counts at most $\sum_S |B_S|(|B_S|-1)\le(n-1)J$ pairs. Thus, in any family of $n$ distinct directions, the harmonic mean of the marked four-sum cardinalities is at least $J/2$. For instance, in any list of $n$ distinct integer translations of the cubic marking, fewer than half can have cardinality smaller than $J/4$.

## Uniform growth controls the worst projected fibre

For any finite $B_h$ set and any abelian marking, the above argument has a useful independent companion. Write $G$ for its graph, $K=|(h+1)G|/|hG|$. Choose a nonempty minimal-expansion subset $X\subset hG$ as in [Petridis' inequality](https://arxiv.org/abs/1101.3507), so $|X+jG|\le K^j|X|$. Every point of $X$ has a different physical coordinate by $B_h$. If $F$ is any fibre of $jG$ with one fixed physical total, then $X\times F\to X+F$ is injective. Consequently $|F|\le K^j$ simultaneously at every physical total. The distinct-direction product bound above uses disjointness of the four-multisets and is stronger at its stated order.
