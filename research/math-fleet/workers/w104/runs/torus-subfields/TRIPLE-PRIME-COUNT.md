# Exact proper-even-subfield count at triple-prime half-degrees

Let $h=pqr$ for three distinct primes of at least seven, $n=2h$, $M=2^n-1$ and $H=\operatorname{lcm}(4^{pq}-1,4^{pr}-1,4^{qr}-1)$. The exact number of unit Frobenius orbits in degree $n$ whose restrictions to **all three maximal proper even subfields** belong to their explicit classical families is
$$
(4\varphi(h)+1)\frac{\varphi(M)}{\varphi(H)}.
$$
Exactly $(2\varphi(h)+1)\varphi(M)/\varphi(H)$ of these agree modulo $H$ with a global classical rotation. The other $2\varphi(h)\varphi(M)/\varphi(H)$ fail this global agreement despite satisfying every proper even test. These are counts of necessary arithmetic patterns. Differential uniformity in the ambient field is a separate condition.

## Counting the local choices

The three field half-degrees are the edges $pq,pr,qr$ of a triangle on $p,q,r$. Two fields sharing a prime $s$ have common degree $2s$. The inverse, Gold, reciprocal Gold, Kasami and reciprocal Kasami categories are distinct at all these degrees. Every compatible triple therefore has one common category. Inverse gives one orbit triple. In each of the four indexed categories the local parameter in degree $2u$ is a unit $j$ modulo $u$ up to simultaneous negation, with exponent index $2j$. Restriction is reduction of $j$.

At each vertex $s$ fix an absolute parameter $[j_s]\in(\mathbb Z/s)^\times/\{\pm1\}$. For an edge $st$ there are exactly two possible relative signs joining $[j_s]$ to $[j_t]$ because the edge parameter permits simultaneous sign change. All three edge choices preserve the shared vertex orbits. Thus one indexed category gives
$$
2^3\prod_{s=p,q,r}\frac{s-1}{2}=\varphi(h)
$$
compatible triples. Exactly half admit a single global parameter. Indeed the product of the three relative signs must be positive. When it is positive choose vertex signs successively and apply ordinary CRT. When it is negative the signs around the triangle are inconsistent. This gives $\varphi(h)/2$ additional triples per indexed category. The rotation has no effect on this parameter test. [Classical orbit uniqueness and restriction](CLASSICAL-SYNCHRONIZATION.md)

## Realizing every counted triple by an actual unit

Choose an actual exponent in the selected orbit on each edge. At each vertex choose a representative of its common orbit with residue one modulo three. This is possible because multiplication by two changes either nonzero residue into the other. On the edge $st$ the rotations aligning its endpoints with these choices have the same parity, since the starting exponent has a single residue modulo three. Their periods are $2s$ and $2t$, whose gcd is two. CRT gives an edge rotation aligning both endpoints at once. The resulting actual edge exponents agree on every common field, hence they glue to a unit modulo $H$ by generalized CRT.

All realizations of the same triple modulo $H$ differ by one single ambient rotation. On each edge there is a rotation from one realization to the other. On shared fields the exponents are units, so those rotations agree modulo their common degree $2s$, the exact multiplicative order of two modulo $2^{2s}-1$. CRT joins them to one rotation modulo $n$. Every unit modulo $H$ has period $n$ for the same reason, since the three field degrees have lcm $n$. Finally the reduction from units modulo $M$ onto units modulo $H$ is surjective with constant fiber size $\varphi(M)/\varphi(H)$, and all ambient units also have period $n$. This proves the counts.

## Integer replay

The checker enumerates the full orbit catalogues on all three fields, forms the tuples by comparing actual reduced integer exponents, and independently enumerates the ambient classical images. For each compatible tuple it rotates and glues the actual integer powers, constructs a unit modulo the full field order and verifies its restrictions back on all three fields.

| Field degree | Compatible patterns modulo $H$ | Global classical images | Additional patterns | Actual unit lifts checked |
| --- | ---: | ---: | ---: | ---: |
| 2002 | 2,881 | 1,441 | 1,440 | 2,881 |
| 2618 | 3,841 | 1,921 | 1,920 | 3,841 |
| 3094 | 4,609 | 2,305 | 2,304 | 4,609 |

[Integer checker](check-triple-prime.py) · [Replay](triple-prime-replay.txt) · [A single explicit degree-2002 exponent](CLASSICAL-SYNCHRONIZATION.md)
