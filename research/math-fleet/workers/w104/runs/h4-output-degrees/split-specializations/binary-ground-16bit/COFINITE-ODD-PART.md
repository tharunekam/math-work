# A single binary collision seed controls all but finitely many shifts

Fix any odd $r>1$. For $L\ge1$ put $d_L=1+2^Lr$. Suppose there is one nonzero signed integer $a$ such that the following odd seed has a geometrically integral ordered three-pair component over $\mathbb F_2$:
$$
 e_a=
 \begin{cases}
  1+2^a r,& a>0,\\
  r+2^{-a},& a<0 .
 \end{cases}
$$
The three generic pairs are distinct and their common derivative output is nonconstant. **Then for all but finitely many positive $L$, $x^{d_L}$ has a six-input derivative fibre in every sufficiently large binary field, with no restriction on its degree.** For each such $L$ a sufficient cutoff is $2^{m/2}\ge2(d_L-3)^2(d_L-5)+9$. The conclusion transfers to an arbitrary ambient power with this subfield exponent, up to Frobenius. The torus data in a quadratic extension are unrestricted.

In particular the result holds for **every odd $3\le r\le65535$** and for every odd Mersenne $r=2^h-1$, $h\ge2$, without an upper bound. The proof gives only finitely many potentially exceptional shifts for a fixed $r$; it does not classify these exceptional shifts or give a uniform threshold in $r$.

## Transferring a prime divisor of a shift difference

Write $F_h(X)=X^h+(X+1)^h$. On the fixed seed component, exclude all points at infinity, coincidences between pairs and the zeros of $F_r$ in each of the three coordinates. The last exclusions are finite: $F_r$ is nonzero, and each coordinate is nonconstant over the output line. Hasse–Weil yields points outside this finite set over every $\mathbb F_{2^p}$ with $p$ sufficiently large. In particular all six inputs have $F_r(x)\ne0$.

Let $p$ be a prime large enough for this conclusion and not dividing $2a\operatorname{ord}_r(2)$. Whenever $L\equiv a\bmod p$, the three pairs have equal $F_{d_L}$ values over this same degree-$p$ field. For $a>0$ this follows from $2^Lr+1\equiv2^ar+1\bmod(2^p-1)$. For $a=-b<0$, one has $2^b d_L\equiv r+2^b\bmod(2^p-1)$; the output Frobenius is bijective. The criterion $F_r(x)\ne0$ is sufficient for simplicity of every transferred input, because $F'_{d_L}=F_r^{2^L}$. This extra finite exclusion is important for negative shifts.

Let $c_L$ be the constant degree of the physical ground splitting field. The [tame and additive local normal form](../../../negative-powers/INTEGER-FULL-FIBRES.md) gives
$$
    c_L\mid \operatorname{lcm}(2L,\operatorname{ord}_r(2)).
$$
As $p\nmid a$ and $L\equiv a\bmod p$, we have $p\nmid c_L$. Hensel lifting the simple ground witnesses at their common output gives the selected function field inside both the ground splitting field and $\mathbb F_{2^p}((t))$. Its constant degree divides $\gcd(p,c_L)=1$. Thus $d_L$ itself has a binary admissible triple. The genus and omitted-place estimate for three pairs gives the displayed cutoff.

## Why the exceptional set of shifts is finite

From one seed choose a single sufficiently large prime $p_0$ as above, and choose two distinct positive shifts $a_1,a_2$ congruent to $a$ modulo $p_0$. The transfer proves that $d_{a_1}$ and $d_{a_2}$ are both binary seeds. Repeat the transfer separately for $a_1$ and $a_2$. There is a fixed finite set $S$ of primes containing every prime too small for either use of Hasse–Weil and every prime dividing $2a_1a_2\operatorname{ord}_r(2)$. If some prime outside $S$ divides either $L-a_1$ or $L-a_2$, the binary triple for $d_L$ follows.

For $L>\max(a_1,a_2)$, failure would therefore require both positive integers $L-a_1$ and $L-a_2$ to have prime support in $S$. With their nonzero difference fixed, there are only finitely many such pairs by the rational $S$-unit theorem. Explicitly divide their difference equation by $a_2-a_1$ and apply finiteness of $x+y=1$ after adjoining the finitely many primes dividing the difference. This proves cofiniteness, beyond the zero-density conclusion available from a single shift. A classical reference is [Evertse and Győry, Theorem 1.2.1](https://assets.cambridge.org/97810090/05852/excerpt/9781009005852_excerpt.pdf).

## The explicit seed range

For odd $3\le r\le65533$ choose the negative shift $a=-1$ when $r\equiv1\bmod4$, and $a=-2$ otherwise. Then $e_a$ is $r+2$ or $r+4$, is at least seven and congruent to three modulo four, and is at most $65535$. Every Gold or Kasami integer other than three is congruent to one modulo four. Thus the complete [binary sixteen-bit table](BINARY-GROUND.md) provides the required seed. For $r=65535$, and more generally $r=2^h-1$, the positive shift $a=1$ gives the Mersenne seed $2^{h+1}-1$. Its ground splitting field has constant degree one by the local normal-form theorem cited above. Three distinct generic translation pairs in it supply the required component.
