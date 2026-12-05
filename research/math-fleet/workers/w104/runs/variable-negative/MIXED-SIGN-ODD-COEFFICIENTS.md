# Mixed-sign quadratic-extension powers with fixed odd coefficients

Fix positive odd integers u and v and write q=2^m. On GF(q²) consider x↦x^(uq−v), using m large enough that the exponent is positive. There is a six-input derivative fibre at difference one for every sufficiently large m, of either parity, in each of the following regimes.

* If v>u, let a be the odd part of v−u. It suffices that a>1 and gcd(a,v)=1. In particular all coprime u<v with a non-dyadic gap are covered.
* If u>v, let a be the odd part of u−v. It suffices that a=1 or that a>1 is neither a Gold number 2^i+1 nor a Kasami–Welch number 2^(2i)−2^i+1 (i≥1). No coprimality hypothesis is needed in this ordering.
* If u=v, the exponent is u(q−1). The derivative at zero output has at least q−2 ground-field inputs.

The results complement the [all-negative-odd-offset theorem](ALL-NEGATIVE-ODD-OFFSETS.md) for u=1, including its power-of-two gap cases. They are ordinary mathematical results.

## The single trace-one pair

Put s=2^ν₂(u+v), b=(u+v)/s, k=(v−u+s)/2. Write X=1/[x(x+1)] for an input with x^q=x+1. As in the [negative-offset local calculation](ALL-NON-MERSENNE-ODD-OFFSETS.md), its derivative is
     
    y=f(X)=X^k R_b(X)^s,
    R_b(X)=X^((b−1)/2) P_b(1/X),    P_b(z²+z)=z^b+(z+1)^b.

Indeed the original derivative is [x^(u+v)+(x+1)^(u+v)]/[x(x+1)]^v. The integer k=v−s(b−1)/2 is odd and nonzero, and may be negative. The polynomial R_b is squarefree with R_b(0)=1 and leading coefficient one. For b=1 take R_b=1. At X=∞ the rational function f has a pole of exact odd order v. At X=0 it has a zero or pole of order |k| according to the sign of k. The remaining ramified points are the roots of R_b, lying above y=0, with index and different exponent s. There are no further branch values since f'=X^(k−1)R_b^s. The tag lift is a single Artin–Schreier equation U²+U=1/X+η, with η of absolute trace one in GF(q).

Write E for this one-root, one-tag field over algebraically closed constants. Its full geometric Galois closure branches only over 0 and infinity. At a nonzero root of R_b the degree-s cluster has largest upper break 1/(s−1), by the local Hensel calculation in the referenced manuscript. The same proof covers rational f, since it only uses the first two nonzero local coefficients. The tagged sheet over X=0 has largest positive upper break 1/|k|, obtained from a simple reciprocal pole on the tame local cover. On all other sheets the tag equation is regular. The complete closure is a compositum of these local extensions, so all its upper breaks are at most one. If k>0 the full trace inertia at y=∞ is tame of order v.

We use two elementary facts about disjointness. An intersection of two geometric Galois closures is a quotient of both, and its upper ramification groups are images of theirs. A geometric Galois cover of the line with a sole possible branch point and largest upper break at most one is either trivial or elementary abelian: the different is at most 2(e−1), so Riemann–Hurwitz forces inertia to equal the whole group, the curve to have genus zero, and wild inertia to have trivial second lower group. Every nontrivial subfield of such an elementary extension has a quadratic subfield. With the branch at zero this is W²+W=c/y, or with the branch at infinity it is W²+W=cy, for a nonzero constant c.

## Negative ground exponent, v>u

Here k=(v−u+s)/2 is odd and at least three. The ground-field derivative, after an invertible binary Frobenius change of variable, is H₋ₐ(Z)=Z^(−a)+(Z+1)^(−a). When a>1 the ground configuration of two disjoint derivative pairs has a geometrically integral component defined over F₂. This is the two-transitive folded polynomial and two independent Artin–Schreier lifts proved in [ALL-NEGATIVE-ODD-OFFSETS.md](ALL-NEGATIVE-ODD-OFFSETS.md); that proof only uses a odd and at least three, never its Mersenne shape.

The full base splitting field at y=∞ is tame of order a, since its two poles are tame of that order. By gcd(a,v)=1, the full ground and trace closures have unramified intersection there. Only y=0 may ramify in the intersection, with upper break at most one. If the particular trace field E met the full ground closure in a nontrivial subfield, the preceding facts would put an Artin–Schreier root for c/y in E.

In the single rational X-field, c/f(X) has a pole at X=0 of odd order k≥3. The only new Artin–Schreier class killed by adjoining U is the binary span of 1/X+η, which has only a simple pole. Neither c/f(X) nor c/f(X)+1/X+η can be an Artin–Schreier difference, because its pole remains odd. This rules out the quadratic subfield. Hence E is linearly disjoint from the full ground Galois closure, and joining the two ground pairs to this one trace tag preserves geometric integrality.

## Positive ground exponent, u>v

If a=1 the restriction is a Frobenius map and its derivative is constant on all q ground-field inputs. Otherwise put H_a(Z)=Z^a+(Z+1)^a. If a is neither Gold nor Kasami–Welch, the theorem of Hernando and McGuire supplies an F₂-defined absolutely irreducible component of its off-pair curve H_a(Z₁)=H_a(Z₂), away from Z₁=Z₂ and Z₁=Z₂+1. This is the usual affine equation obtained by normalizing the common increment to one in their homogeneous APN curve. Each pair is an actual ground-field input and its translate. The whole normal closure of H_a(Z)=y is unramified at y=0, where the a−1 finite roots correspond to the distinct nonidentity ath roots of unity.

The intersection with the trace closure now has at most one possible branch point, infinity, with largest upper break at most one. If the single trace field E met the full ground closure nontrivially it would contain an Artin–Schreier root for cy. At X=∞ the pullback c f(X) has odd pole order v≥1, whereas 1/X+η is regular. Thus neither c f(X) nor c f(X)+1/X+η is an Artin–Schreier difference on the rational X-line. This rules out the intersection regardless of the sign of k and proves geometric integrality of the joint cover.

In both cases all equations have degree bounded in terms of u,v alone. Varying the constant twist η leaves the geometric genus unchanged. Hasse–Weil gives a rational point away from the finitely many poles, coincident pairs, and the exceptional inputs for every sufficiently large q. The single tag gives the two inputs U+w and U+w+1 in the quadratic extension, with w²+w=η. Their relative trace is one. The two ground pairs together give the other four distinct inputs, after undoing the ground-field Frobenius rotation.

Reference: Fernando Hernando and Gary McGuire, [Proof of a conjecture on the sequence of exceptional numbers, classifying cyclic codes and APN functions](https://arxiv.org/abs/0903.2016), Journal of Algebra 343 (2011), 78–92.
