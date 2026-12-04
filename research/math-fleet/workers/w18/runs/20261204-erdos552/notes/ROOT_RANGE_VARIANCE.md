# A degree-class variance constraint in the actual root range

Date: 2026-12-04 UTC. Worker w18, Erdős 552(ii).

This is a new paper derivation from the verified counting and defect
identities. It does not assume regularity, a bipartite defect graph, or a
projective-plane completion. It is not yet a Lean formalization. All existing
verified source files remain unchanged.

## 1. General covariance inequality

Let G be a nonempty C4-free simple graph on N vertices, and suppose its
minimum degree is at least the integer d>=1. Let A be its real adjacency
matrix, E the adjacency matrix of its zero-codegree defect graph, and write

    e_v = degree_G(v)-d,
    r = N-d(d-1)-1,
    s_v = degree_E(v),
    mu = (1/N) sum_v e_v,
    S = (1/N) sum_v s_v,
    sigma^2 = (1/N) sum_v (e_v-mu)^2,
    Delta = maximum degree of G.

The verified local count implies r>=0 and the exact row identity is

    s + (d-1)e + A e = r 1.                         (1)

In particular 0<=s_v<=r. The adjacency identity is

    A^2 + E = (d-1)I + diag(e) + J.                 (2)

Define L=sqrt(Delta-1+r). Then

    (d-1+mu-L) sigma^2 <= mu S.                     (3)

The inequality is valid even when its left coefficient is nonpositive;
when that coefficient is positive it is a useful upper bound on variance.

### Proof

Put x=e-mu*1, so x is orthogonal to 1 and ||x||^2=N sigma^2. Since E is a
simple undirected graph of maximum degree at most r, the elementary inequality
2|x_v x_w|<=x_v^2+x_w^2 gives

    |x^T E x| <= r ||x||^2.

Applying (2), and using x^T J x=0, gives

    ||A x||^2
      = sum_v (degree_G(v)-1)x_v^2 - x^T E x
      <= (Delta-1+r)||x||^2.

Thus Cauchy--Schwarz gives

    |x^T A x| <= L ||x||^2.                         (4)

Take the inner product of (1) with x. Since A*1=d*1+e,

    x^T A e = x^T A x + mu*x^T A 1
            = x^T A x + mu*N sigma^2.

Also x^T e=N sigma^2, so

    x^T s = -(d-1+mu)N sigma^2 - x^T A x.           (5)

Because each e_v and s_v is nonnegative,

    x^T s = sum_v e_v s_v - mu sum_v s_v >= -mu N S.

Combining this with (4)--(5) proves (3).

No eigenvector of A was assumed orthogonal to 1. The vector x is orthogonal
by its definition, and the bound is on ||A x||; this is important for the
nonregular setting.

## 2. A concrete implication at root-relevant orders

Fix an integer k>=1. Suppose

    d >= 64(k+1)^2,
    N = d^2+2kd+1,
    delta(G) >= d,

and G is C4-free. Then

    average degree of the defect graph E >= d/(16(k+1)).       (6)

Equivalently, the number of unordered distinct-vertex pairs having no common
neighbor in G is at least

    N d/(32(k+1)).                                             (7)

Thus any counterexample graph at these orders has Omega_k(d^3) zero-codegree
pairs. The conclusion concerns the actual E, without a structural assumption
on E.

### Proof with explicit constants

Here r=(2k+1)d. The verified local excess budget gives

    e_v(d-1) <= r.

Since d>=2k+2, r<=(2k+2)(d-1), hence

    0 <= e_v <= M := 2k+2.                          (8)

Summing (1) and using symmetry of A gives the exact identity

    S = r-(2d-1)mu - (1/N)sum_v e_v^2.              (9)

The e_v are nonnegative integers, so e_v^2>=e_v. Since S>=0, (9) implies

    mu <= r/(2d) = k+1/2.                           (10)

By (8), e_v^2<=M e_v, and consequently

    mu >= (r-S)/(2d+2k+1).                          (11)

Suppose, for a contradiction, that S<d/(16(k+1)). In particular S<d/16.
Subtracting (k+1/4)(2d+2k+1) from the numerator r-S gives a quantity greater
than or equal to

    (7/16)d - (k+1/4)(2k+1)
      >= (7/16)d - 2(k+1)^2
      > 0.

The last inequality follows from d>=64(k+1)^2. Equations (10)--(11) therefore
put mu in the interval

    k+1/4 < mu <= k+1/2.                            (12)

For every integer e_v, (e_v-k)(e_v-k-1)>=0. Averaging and subtracting mu^2
shows that the variance is at least

    sigma^2 >= (mu-k)(k+1-mu) >= 3/16.              (13)

On the other hand, (8) gives Delta<=d+2k+2. Thus

    L^2 = Delta-1+r
        <= (2k+2)d+2k+1
        <= (2k+3)d
        <= d^2/16.

The last two inequalities follow from the stated lower bound on d. Hence
L<=d/4, and d-1+mu-L>=d/2. Applying (3), then (10) and the supposed small
value of S, gives

    sigma^2 <= 2mu S/d
             < 2(k+1/2)/(16(k+1))
             < 1/8.

This contradicts (13), proving (6). The handshaking identity for E gives (7).

## 3. Why this is in the required range

For the corresponding Ramsey parameter

    n_d=N-d=d^2+(2k-1)d+1,

we have

    sqrt(n_d)-d -> k-1/2.

Thus, given any proposed fixed deficit c, choosing k>c+1/2 puts N below
`n_d+sqrt(n_d)-c` for all sufficiently large d. Excluding C4-free graphs of
minimum degree d at these N would prove the desired Ramsey upper bound on
an infinite sequence.

The result above does not exclude them. It says that such graphs, if they
exist, must have a defect graph with average degree proportional to d and
with the explicit positive coefficient in (6). In particular, arguments
restricted to defect graphs of average degree O(1), or to a negligible
exceptional set carrying all missing pairs, cannot handle these parameters.

Since max_v s_v<=r=(2k+1)d, (6) also forces a positive proportion (depending
only on k) of vertices to have defect degree proportional to d. This follows
by splitting the sum at half the lower bound in (6).

## 4. A general dichotomy, and the remaining obstruction

For r=O(d) and bounded degree spread, mu=O(1) and L=O(sqrt(d)). Therefore
if S=o(d), (3) forces sigma^2=o(1). Integer-valued excesses then concentrate
on a single integer, and their mean approaches an integer. Identity (9)
further forces r/d-2mu -> 0.

Hence small average defect can occur only when the limiting slack coefficient
is twice an integer. The family r=(2k+1)d deliberately falls between those
coefficients; the finite calculation above makes that obstruction explicit.

The unresolved case is now concrete: a C4-free graph at
`N=d^2+2kd+1`, minimum degree d, bounded excess classes, and a zero-codegree
graph of average degree at least `d/(16(k+1))`. The present derivation alone
does not contradict such a graph or construct one. The subsequent note
ODD_SLACK_SHARPNESS.md strengthens the necessary bound to
`S>=d-O_k(sqrt(d))` and gives actual polarity-deletion graphs at infinitely
many orders in this family, with S/d tending to 1. These are proved
necessary conditions and constructions in the root range, not a
resolution of Erdős 552(ii).
