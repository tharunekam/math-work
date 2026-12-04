# Regularity, degree budgets, and the spectral range

Date: 2026-12-04 UTC. Worker: w18. This is supporting research for
`Erdos552.erdos_552.parts.ii`, not a proof or disproof of that theorem.

`W18Counting.lean` is verified, with the local receipt in
`compile-06-receipt.json`. Its nine declarations and all nine declarations in
the separate `W18Regularity.lean` also passed the independent pinned CI run
47284446108 at source commit
`f8f2642b8a5e651c6df6e51b63812c8982f8730f`. The complete receipt is
`audit/ci/run3/artifact/helper-receipt.json`. Regularity compiled with exit
code zero in 2.255 seconds, with no forbidden tokens and with only
`propext`, `Classical.choice`, and `Quot.sound` in all nine axiom checks.
Its verified source SHA256 is
`4fd722fb248c1bcbfa4016f228a37dca80bd9701f1bf33f41bb90550678c52c0`.
The Counting output hash was identical to the earlier local compilation.
The spectral arguments below are paper proofs; they have not been formalized
in Lean.

## 1. Exact combinatorial budgets

Let G be a nonempty C4-free simple graph on N vertices, with minimum degree at
least d >= 1. Write e(v)=degree(v)-d. Suppose

    N <= d(d-1)+1+r.

The verified local counting inequality implies

    degree(v)(d-1) <= N-1,
    e(v)(d-1) + sum_{u adjacent v} e(u) <= r.

Consequently every degree is at most d+floor(r/(d-1)) when d>=2. More directly,
if N <= (d+k+1)(d-1), every degree is at most d+k. In particular,

    N < d^2 and minimum degree >= d >= 2  =>  G is d-regular.

The boundary is important: this only forces regularity for r<d-1. It does
not force regularity for slack proportional to d with coefficient greater
than one.

The global verified count, after expanding degree(v)=d+e(v), gives

    sum_v e(v)(degree(v)+d-1) <= N r,
    (2d-1) sum_v e(v) <= N r.

Thus for r approximately C d, the maximum excess is at most approximately C,
while the mean excess is at most approximately C/2. The weighted form retains
the sum of the squares of the excesses and is stronger than the mean bound.
These inequalities, including natural-subtraction boundary cases, are
formalized and verified in `W18Regularity.lean`.

For the parent's zero-codegree defect graph E, the exact row count is

    degree_E(v) + sum_{u adjacent v}(degree_G(u)-1) = N-1.

If N=d(d-1)+1+r exactly, substitution gives the exact nonnegative budget

    degree_E(v) + e(v)(d-1) + sum_{u adjacent v}e(u) = r.

Summing it also identifies what remains after the excess budget is spent:

    sum_v degree_E(v) + sum_v e(v)(degree_G(v)+d-1) = N r.

The matrix identity in `W18Defect.lean` is another direct route to these
identities. The new regularity module deliberately does not duplicate the
parent's definition of E or its matrix formalization.

## 2. Where the actual root problem lies

For a proposed positive deficit c, put

    N = floor(n + sqrt(n) - c),   d = N-n,
    epsilon = sqrt(n)-c-d,       0 <= epsilon < 1,

with n sufficiently large that d is positive. A counterexample to the desired
Ramsey bound is exactly a C4-free graph of order N and minimum degree at least
d, by the Bridge criterion. Since sqrt(n)=d+c+epsilon, its slack is exactly

    r = N-d(d-1)-1
      = 2(c+epsilon+1)d + (c+epsilon)^2 - 1.

For a fixed c, the coefficient r/d is therefore asymptotically between
2c+2 and 2c+4. In particular it is already greater than two for c>0. The
regularity criterion r<d-1 does not reach this range, even for a small
positive deficit. For arbitrarily large fixed c, the needed coefficient
also becomes arbitrarily large.

The degree-band and mean-excess bounds remain valid here, but they only say
that the graph has degrees in a bounded interval above d, with the interval
width depending on c. Treating such a graph as regular would be an unjustified
extra assumption.

## 3. A conditional obstruction in the linear-slack range

Assume additionally that G actually is d-regular. The parent's identity is

    A^2 + E = (d-1) I + J,

where A and E are adjacency matrices. The defect graph is r-regular, and A
commutes with E. On vectors orthogonal to the all-ones vector,

    x^T E x = (d-1)||x||^2 - ||A x||^2 <= (d-1)||x||^2.

Hence E has no nonprincipal eigenvalue greater than d-1. If r>d-1, this
already forces E to be connected: two components would supply an eigenvector
for eigenvalue r orthogonal to the all-ones vector.

There is a concrete extra obstruction if E is bipartite. Because it is
connected and regular, its bipartition has equally many vertices. Let z take
values +1 and -1 on the two parts. Its eigenvalue -r in E is simple. Since A
commutes with E, A z = a z for a scalar a. Every coordinate of A z is an
integer and every coordinate of z is +1 or -1, so a is an integer. The matrix
identity gives

    a^2 = d-1+r.

Also a has the same parity as d, since each coordinate of A z is a sum of d
signs. Therefore, in this regime, bipartiteness of E requires d-1+r to be an
integer square, with the indicated parity of its square root.

For example, for any integers t>=1 and d>=2, take

    r=(4t-1)d,
    N=d^2+(4t-2)d+1.

Here r>d-1 but d-1+r=4td-1 is 3 modulo 4 and cannot be a square. Thus a
d-regular C4-free graph at these parameters cannot have a bipartite defect
graph. This is a genuine spectral obstruction at slack proportional to d,
with arbitrarily large coefficients. At n=N-d, the corresponding deficit
sqrt(n)-d tends to (4t-3)/2, so these parameters lie in a root-relevant range.

**Scope:** this excludes one specific structural case. It does not exclude
regular graphs with nonbipartite defect graphs, and it does not apply to the
irregular graphs allowed by the minimum-degree hypothesis. Neither regularity
nor bipartiteness of E has been established for the root problem. The
obstruction therefore does not prove a Ramsey upper bound.

## 4. Concrete complete exclusions for fixed small slack

These are stronger exclusions, but their slack is outside the required range.
Assume d>=2 and G is d-regular.

### Slack r=0

Then N=d(d-1)+1, E=0, and the nonprincipal eigenvalues of A are
+sqrt(d-1) and -sqrt(d-1). Taking the trace gives

    d + a sqrt(d-1) = 0

for an integer a. Thus sqrt(d-1)=s is an integer, and s divides d=s^2+1.
It follows that s=1 and d=2. For d>=3, equality in the elementary Moore-type
bound is impossible. In this exact-order case regularity follows from the
verified local count, since N<d^2, so no extra regularity assumption is needed.

### Slack r=1

Now N=d(d-1)+2, and E is a perfect matching with permutation matrix P.
Write m=N/2. Since A commutes with P, it preserves the +1 and -1 eigenspaces
of P, each of dimension m. On the +1 space, A has its principal eigenvalue d
and remaining eigenvalues +/-sqrt(d-2). On the -1 space its eigenvalues are
+/-sqrt(d). Therefore its two restricted traces have the form

    T_plus = d + a sqrt(d-2),
    T_minus = b sqrt(d),

where a,b are integers.

For each vertex, the graph induced on its G-neighborhood is a matching:
a vertex with two neighbors there would create a four-cycle. An unmatched
neighbor is exactly a G-neighbor with zero codegree, hence belongs also to P.
There can be at most one such neighbor, so its count is k=d mod 2. Thus every
matching edge of P is also an edge of G if d is odd, and none is if d is even.
Consequently trace(AP)=N k. Combining with trace(A)=0 gives

    T_plus = m k,   T_minus = -m k.

If d is odd, b sqrt(d)=-m forces sqrt(d)=q to be an odd integer and q divides
m. But 2m=q^4-q^2+2, so q divides 2, giving q=1 and d=1, a contradiction.

If d is even, d+a sqrt(d-2)=0. The case d=2 is immediately impossible.
Otherwise sqrt(d-2)=s is a positive integer dividing d=s^2+2, so s divides 2.
The choice s=1 gives odd d=3; the only remaining possibility is s=2, d=6.

Thus r=1 forces d=6 as a necessary condition. No existence assertion for
the exceptional parameters (N,d)=(32,6) is made here. For d>=3, the exact
order d(d-1)+2 is below d^2, so regularity again follows from the local count.

These fixed-slack arguments are rigorous paper exclusions but do not extend
to the root's r approximately (2c+2)d regime merely by changing a parameter.
The perfect-matching decomposition used for r=1 disappears for general r.

## 5. Read-only reviews completed

- Bridge's finite-witness transport and its cutoff 2n+2 were checked against
  the actual Mathlib `Iso.degree_eq` and Ramsey definitions. Empty types and
  n=0 introduce no missing mathematical hypothesis.
- Sidon's sum-graph uniqueness, exact loop deletion, and conditional uniform
  construction implication were checked. The all-orders Sidon existence
  hypothesis remains explicit and unproved.
- The odd-q conic surgery barrier in `CONSTRUCTION_BARRIERS.md` was checked
  adversarially. Its b>t block-rank argument and two-point intersection bound
  are valid under the stated classical orthogonal-polarity and preserved-old-
  edges assumptions. The conic and odd-characteristic conditions are essential
  to the stated proof. It says nothing about unrestricted edge rewiring.
