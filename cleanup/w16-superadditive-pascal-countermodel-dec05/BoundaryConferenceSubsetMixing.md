# One-sided conference mixing and logarithmic monochromatic anchors

Independent W16 research support. Extends BoundarySmallAnchor.md at 9fc421a28a1cc232f38b58698398319b8e363f70; no root completion, no upstream filing. The exact conference case is a standard spectral mixing consequence. The quantitative near-conference estimate below uses only the previously established same-color edge-codegree cap and signed-degree energy; it does not require regularity or uniform pair-codegree bounds.

## Finite one-sided mixing

Use signed adjacency A, zero diagonal, on n>=3 vertices. Let T be an upper bound on the common same-color exterior neighbors of every edge, s=4T+5-n>=0, q=A1, Q=sum q_i^2, and delta_ij=T-c_ij>=0. By the Goodman identity in BoundaryTraceCollisions.md, 3Q<=n(n-1)s. For i!=j the exact signed Gram identity there reads

    (A^2)_ij = -1+s-4 delta_ij-A_ij(q_i+q_j).

The diagonal is n-1. For any nonempty subset S of m vertices, let x=1_S, z=x^T A x, and L=||Ax||_2^2. Sum the Gram identity on S x S, dropping only the nonpositive deficit. Then

    L <= nm-m^2+s m(m-1)+2(m-1) sum_{i in S}|q_i|
      <= nm-m^2+s m(m-1)+2(m-1)sqrt(m Q).             (1)

The last step is Cauchy-Schwarz; it uses the global Q and remains valid even for a subset containing many exceptional vertices. A second Cauchy-Schwarz gives z^2<=m L. In particular

    |z|/m <= sqrt(n-m+s(m-1)+2(m-1)sqrt(Q/m))
           <= sqrt(n+s m+2 sqrt(m Q)).                 (2)

The first radicand is nonnegative by (1). Each color has average degree (m-1 +/- z/m)/2 in the induced graph, hence for either color there is a vertex with at least

    (m-1-sqrt(n+s m+2 sqrt(m Q)))/2                  (3)

neighbors of that color within S. At s=0, Q=0 and the exact Gram identity gives A^2=nI-J, recovering the sharper sqrt(n-m) in (2). This is a deterministic subset estimate; no independence, random anchor selection, or clique multiplicity estimate is needed.

## Uniform finite transfer via nested neighborhoods

Fix a real threshold h in [1,n], and set

    eta=1/h+sqrt(n/h^2+s/h+2 sqrt(Q)/h^(3/2)).

Assume eta<1. For every induced subset of size m>=h, (3) is at least m(1-eta)/2, since each term of the relative loss decreases with m. Let t>=1 be an integer satisfying

    n ((1-eta)/2)^t >= h.                             (4)

Starting with all n vertices, choose a vertex with at least the indicated same-color degree, and replace the reservoir by its neighbors in that color. By induction each reservoir after j<=t choices has size at least n((1-eta)/2)^j >=h. The chosen vertices are distinct (no loops) and every subsequent reservoir lies in each earlier chosen vertex's same-color neighborhood. Thus, for EACH fixed color, there is a genuine monochromatic t-clique with at least n((1-eta)/2)^t common same-color exterior neighbors.

In a red-K_r / blue-K_r avoider with t<r, every such common neighborhood has at most U=R(r-t,r)-1 vertices (by symmetry for blue). Consequently (4) implies the finite necessary inequality

    n(1-eta)^t <= 2^t U.                             (5)

This replaces the multiplicity factor C in BoundarySmallAnchor.md by deterministic nested-neighborhood selection using graph-consistent mixing.

## Logarithmic pin scale

Suppose n->infinity, 0<epsilon<=1 is fixed, s<=n^(1-epsilon), and t=floor(c log_2 n)<r for a fixed 0<c<min(1/2,epsilon/3). Take h=n/2^(t+1). Since h>=n^(1-c)/2 and Q<=n(n-1)s/3<=n^(3-epsilon)/3, we have

    n/h^2 <=4 n^(2c-1),
    s/h <=2 n^(c-epsilon),
    2 sqrt(Q)/h^(3/2) <= (2^(5/2)/sqrt(3)) n^((3c-epsilon)/2).

All exponents are strictly negative. Thus eta is polynomially small, t eta->0, and by Bernoulli's inequality (1-eta)^t>=1-t eta>=1/2 eventually. Condition (4) follows, so (5) proves

    n <= (1+o(1)) 2^t (R(r-t,r)-1).

For exact saturation s=0 the same argument applies for every fixed c<1/2. Compared with the previous sufficient sqrt(log n) clique scale under the same polynomial slack hypothesis, this gives a logarithmic clique scale; it also produces a witness in each color individually. The new method uses the negative Gram deficit only through its sign; it does not prove near-conference saturation for extremal Ramsey graphs. No unconditional parent recurrence, limit, or prize result is claimed. The classical spectral mixing principle is not itself new.

## Verification scope

check_conference_subset_mixing.js exactly tests the signed Gram bound after clearing the square root when the excess is positive, Cauchy-Schwarz, degree bounds in each color, and greedy witness validity; at s=0 it tests the exact Gram identity and sharper greedy loss. All graphs of orders 3 through 6 and selected subsets of Paley graphs of 11 prime orders and their first two vertex deletions are covered. Two identical deterministic executions are recorded in conference_subset_mixing_replay.json. The proof above supplies the general result, not the finite test. ConferenceSubsetMixing.lean isolates the two scalar inequalities only, not the entire graph proof. Native pinned verification is pending.
