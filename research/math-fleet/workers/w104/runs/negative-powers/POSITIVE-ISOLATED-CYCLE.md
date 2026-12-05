# An isolated tame cycle for positive rational exponents

Let $a<b$ be coprime positive odd integers with $a>1$. Write $b-a=sr$ with $s=2^L$, $r$ odd, put $h=(b-a)/2$ and $M=a(b-1)$. Fix $n=2m$, $q=2^m$ and require $\gcd(ab,q^2-1)=1$. The power with exponent $a/b$ modulo $q^2-1$, its inverse and its Frobenius rotations have a derivative with at least six inputs whenever $q\ge7M^3$, under either of the following hypotheses.

* $\gcd(T^r+1,(T+1)^r+1)=1$ over $\mathbb F_2$.
* Every prime divisor of $a$ exceeds $s+1$.

The first test includes every pure power-of-two gap, $r=1$. It also includes every $r$ prime to three for which some $2^j\equiv-1\pmod r$. Indeed $u+v=1$ with $u,v\in\mu_r$ would give $u^{-1}+v^{-1}=1$ after that Frobenius power, hence $uv=1$, forcing $u$ to have order three. The second test includes $L=2$ with $5\nmid a$ since odd units over an even-degree binary field are prime to three. The sharper valuation-two result in [the companion](POSITIVE-VALUATION-TWO.md) handles almost all remaining parameters at $L=2$.

## Ramification above one

Use the folded map $F(z)=M_a(X)^b/M_b(X)^a$, where $M_j(X)=X^j+(1+X)^j$ and $z=X^2+X$. Its degree is $K=M/2$. In the coordinate $w=(X+1)/X$, $z=w/(1+w)^2$ and $F=(1+w^a)^b/(1+w^b)^a$. The points $w=0,\infty$ project to the single point $z=0$ over $F=1$ with odd ramification index $a$, as the expansion at $w=0$ starts $1+w^a$. Away from zeros, poles and $w=0,1,\infty$, the logarithmic derivative is

$$\frac{F'(w)}{F(w)}
=\frac{w^{a-1}(1+w^{b-a})}{(1+w^a)(1+w^b)}.$$

Here $w\mapsto z$ is unramified. Every other ramified point over one comes from an $\alpha\in\mu_r$, $\alpha\ne1$. If $\beta=\alpha^a$, its value is $(1+\beta)^{sr}$, so such a point exists precisely when a nontrivial $\beta$ and $\beta+1$ both lie in $\mu_r$. At each such point the derivative has zero of order $s$, so its ramification index is at most $s+1$.

Under the first hypothesis, $z=0$ is consequently the only ramified point above one. Its local inertia gives a pure $a$-cycle. Under the second, the image of inertia on all the other sheet clusters above one lies in a product of symmetric groups of degrees at most $s+1$. Its order is prime to $a$, whereas the action on the tame $a$-cluster has cyclic image of order $a$. Therefore the kernel fixing the other clusters still surjects onto this cyclic group. Again $G$, the geometric monodromy, contains a pure $a$-cycle.

## No block smaller than $b$

A nontrivial geometric block system of block size $f$ yields an intermediate curve. Factor the sheet cover through it, calling the first map $V$ (degree $f$) and the second map $U$. Ramification indices multiply. The distinguished point $z=\infty$ over zero has index $h$; every finite zero has index $b$. If $1<f<b$ and $V(\infty)$ shared its fibre with a finite zero, the outer index there would divide $h$ and $b$, hence equal one. That finite zero would have inner index $b>f$. Thus infinity is alone in this fibre, and $f$ divides $h$. The other inner fibres over zeros consist entirely of finite zeros, with a common inner index dividing both $b$ and the total fibre degree $f$. Since $\gcd(h,b)=1$, that index equals one. Each contributes exactly $f$ finite zeros. The nonzero count $(a-1)/2$ is divisible by $f$, giving $f<a$.

At $z=0$ over one, a shared inner fibre would again have outer index one, because each other index there is coprime to $a$. This would leave inner index $a>f$. Thus $f$ divides $a$ as well as $h$, impossible since $\gcd(a,h)=1$. This proves that every nontrivial block size is at least $b$.

## A full alternating subgroup on a component

For $h\ge2$, the kernel of zero-fibre inertia fixing the tame index-$b$ clusters acts transitively on its $h$-cluster $S$, fixing the complement. The tame quotient has order dividing $b$ and is coprime to $h$, as in the [Jordan-set proof](POSITIVE-JORDAN-BLOCKS.md). Choose a minimal global block $B$ containing $S$. Its size is at least $b$. A system of nontrivial proper subblocks on $B$ for its stabilizer would extend to global subblocks. A subblock meeting $S$ and its complement would contain $S$ by the pointwise exterior stabilizer, contradicting minimality. Otherwise $S$ would be a union of subblocks, whose sizes are all at most $h<b$. Thus $G_B$ is primitive on $B$.

The support of the pure $a$-cycle belongs to a single translate of $B$. Otherwise every block meeting that support and an exterior point would be stabilized by the cycle and contain the whole support, while a union of whole blocks could not have size $a<b$. Conjugate the cycle into $B$. The Jordan–Marggraff theorem says a primitive group containing a cycle fixing $k$ points is $(k+1)$-transitive. On $B$, $k=|B|-a\ge2h$. Choose a nonidentity zero-inertia element supported on $S$. There is a conjugate under $G_B$ whose support meets its original support at just one point: prescribe the images of its at most $h$ moved points using this transitivity. Their commutator is a pure 3-cycle in $B$. The connected-hypergraph argument of the [variable-gap proof](POSITIVE-JORDAN-BLOCKS.md) gives supported $\mathrm{Alt}(B)$, then geometric 3-cycle components of size at least $b\ge5$ preserved by the arithmetic monodromy. Every arithmetic Frobenius coset fixes an ordered triple. The ordered-triple curve and field lifting give a six-input fibre for every sufficiently large admissible even $n$. If $h=1$ the [opposite-residue theorem](POSITIVE-OPPOSITE-PARITY.md) already gives the same eventual conclusion. [The theorem of Marggraff on primitive permutation groups which contain a cycle](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/CEEEA0BAB23BDD8620DB3B4087B09D29/S0004972700036832a.pdf)

## Cubic half-field bound

Apply the Fermat-curve method proved for negative rationals in [W104's cubic threshold](https://github.com/tharunekam/math-work/blob/096daea9c177b3605d5c739b05357fe1e10449a1/research/math-fleet/workers/w104/runs/h4-output-degrees/split-specializations/NEGATIVE-RATIONAL-CUBIC.md). Invert the permutation so that its exponent is $b/a$. On $C:U^a+V^a=Z^a$ use the input map $\phi=(U/Z)^a$ of degree $a^2$ and the output $R=(U^b+V^b)/Z^b$. The genus is $g=(a-1)(a-2)/2$. At $a-1$ points at infinity $R$ has poles of order $b$. At $[1:1:0]$ the local relation $1+V^a=Z^a$ gives $V-1$ order $a$, so $R$ has pole order $b-a$. Thus $\deg R=M=a(b-1)$, with separability from its odd poles.

The eventual six-fibre result just proved applies for all sufficiently large prime half-degrees $p$, since $3\nmid ab$ and the order of $2$ modulo any fixed prime factor of $ab$ cannot divide $2p$ for arbitrarily large primes. Inverting a permutation preserves differential uniformity, and every nonzero increment can be normalized to one. On $C$ each input has unique $a$th-root lifts in these finite fields. An input fibre of size six therefore gives three pairs of distinct inputs. One might hit the endpoints only above output one. But for sufficiently large prime $p$, points of the fixed finite divisor $R=1$ rational over $\mathbb F_{2^{2p}}$ all lie in $\mathbb F_4$, too few for six distinct inputs. The same holds for intersections of geometrically distinct components of $C\times_R C\times_R C$. A suitable triple therefore belongs to a unique geometric component, whose Frobenius orbit length divides $2p$ and is smaller than $p$, so it descends to $\mathbb F_4$.

The cited complete-intersection calculation bounds its normalization genus by $g_*=1+M^2(2M+3g-3)$. Each of the three component coordinate projections has degree at most $M^2$. Deleting points over $\phi=0,1,\infty$ and the six graphs of equality or translation among inputs costs at most $(9a+12a^2)M^2$ points. Hasse–Weil over $\mathbb F_{q^2}$ leaves a good point as soon as $q\ge2g_*+9a+12a^2$, since this bound exceeds $M^2$. Finally

$$2g_*+9a+12a^2=2+M^2(4M+3a^2-9a)+9a+12a^2\le7M^3,$$

using $M\ge a^2$ and $a\ge3$. Each good triple gives six genuine inputs to the original derivative. This cubic improvement also applies to the [general divisor criterion](POSITIVE-JORDAN-BLOCKS.md), since that result, too, gives eventual witnesses in all eligible even dimensions.

## All numerators beyond an explicit bound for each fixed gap

For arbitrary $r$, the same cubic conclusion holds whenever $a>(s+1)h$. In particular it holds for every positive even gap $g=b-a$ once $a>g(g+1)/2$. This requires no hypothesis on the roots of the two unity polynomials or the prime divisors of $a$ beyond the original unit assumptions.

To see this, a nontrivial block of size $f<b$ again must divide $h$ and $(a-1)/2$ by the zero fibre. At $z=0$ above one, a singleton inner fibre would give $f\mid a$, impossible. Otherwise its outer index also divides the index at another point over one and is at most $s+1$ by the derivative calculation. Hence $a\le f(s+1)\le (s+1)h$. Thus every nontrivial block has size at least $b$ under the displayed strict inequality. As before the induced action on a minimal block $B$ containing $S$ is primitive and doubly transitive. For $L\ge2$, $h\ge2$, $s\ge4$ and $|B|\ge b=a+2h>(s+3)h\ge4h+6$. The [linear small-support proof](POSITIVE-JORDAN-BLOCKS.md) therefore supplies a pure 3-cycle and a supported alternating group of size at least five, with no isolated $a$-cycle needed. For $L=1$ the [opposite-residue result](POSITIVE-OPPOSITE-PARITY.md) gives the eventual witnesses directly. The cubic transfer then applies in both cases.
