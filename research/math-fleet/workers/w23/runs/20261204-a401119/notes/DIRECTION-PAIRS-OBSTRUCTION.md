# The direction-pair description and an obstruction to differential uniformity four

**Ordinary mathematical lemma, not a Lean verification.** Let q=2^m, let
K=GF(q)⊂L=GF(q²), and let f(x)=x^d with d>0 a unit modulo q²−1 and
d≡−1 modulo q−1. Let Q={u∈L:u^q=u+1}. For u∈Q put p(u)=f(u)+f(u+1).
This belongs to K^×, is unchanged by u↦u+1, and thus is a function on
the q/2 unordered direction pairs Q/{+1}.

## Exact parametrization of all nonbase inputs

For distinct u,v∈Q, k=u+v is in K^×. The unordered direction edge
{u,v} determines one normalized input pair {u/k,v/k}: their sum is 1
and both have relative trace 1/k. Conversely, from x∈L outside K take
k=1/(x+x^q)∈K^×, u=kx, v=k(x+1). Thus direction edges correspond
bijectively to all nonbase normalized input pairs, not merely the trace-one
slice. Because f(a z)=a⁻¹ f(z) for a∈K^×, their common derivative is

    B(u,v)=(u+v)(f(u)+f(v)).

The value B(u,v) lies in K exactly when p(u)=p(v): taking relative
trace gives Tr_{L/K}(B(u,v))=(u+v)(p(u)+p(v)). This characterizes
*all* inputs whose normalized output lands in the base field.

## Three four-point fibers from one doubled circle value

Let distinct classes {u,u+1} and {v,v+1} have the same p. Write
k=u+v and r=f(u)+f(v); k∈K\{0,1}, and r∈K\{0,p}, by injectivity.
The six edges among the four directions decompose as follows:

| direction edges | relative input trace | derivative |
|:----------------|:---------------------|:-----------|
| {u,u+1}, {v,v+1} | 1 | p |
| {u,v}, {u+1,v+1} | 1/k | k r |
| {u,v+1}, {u+1,v} | 1/(k+1) | (k+1)(r+p) |

Each row supplies four distinct actual nonbase inputs. Different rows
supply disjoint inputs, even if their output values coincide. This also
follows immediately from the inverse parametrization; hence any coincident
outputs from distinct rows yield at least eight points.

If differential uniformity is at most four, the displayed three
derivatives must therefore be distinct, and none may have any ordinary
base input pair. Every nonzero b with absolute trace T_m(1/b)=0 has a
base pair: take z²+z=1/b and note z⁻¹+(z+1)⁻¹=b. For all m there is
also the base pair {0,1} at b=1. In particular, all three derivatives
must pass T_m(1/b)=1, and must differ from 1.

Each p may have at most two direction classes under the four-bound.
Different doubled p's have disjoint sets of directions (and hence disjoint
edges). Therefore *all* three outputs from each such p are distinct
across all doubles. When m is even, B={b∈K^×:T_m(1/b)=1} has size q/2
and excludes 1. Thus

    3 · #{p with exactly two direction classes} ≤ q/2.

For odd m, replace q/2 by q/2−1 because 1 itself belongs to B and is
unavailable. In addition to the aggregate count, any one doubled p for
which kr or (k+1)(r+p) has trace-zero reciprocal already forces at least
six points, irrespective of T_m(1/p). This strengthens the prior test
that used only p.

## Normalizing the value directions

The map σ(u)=f(u)/p(u) lies in Q and satisfies σ(u+1)=σ(u)+1. It is
a permutation of Q: each u represents a distinct nonbase line K·u
in L, and d coprime to q+1 induces a permutation of lines, preserving
the one base line. In particular, in a doubled p class, writing
ℓ=σ(u)+σ(v), the three outputs are p, p k ℓ, p(k+1)(ℓ+1).
There is also the norm identity

    p(u)⁻² = (u²+u)(σ(u)²+σ(u))

because N(f(u))=N(u)⁻¹. A trace-one class u modulo +1 is identified
with its norm u²+u, an element of K with absolute trace one. This
replaces the arbitrary quadratic-extension directions by q/2 elements of
K; an orientation still matters in kℓ. This lemma alone neither
classifies all slopes nor excludes every repeated p.
