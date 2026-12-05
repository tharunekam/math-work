# Independent W16 review: an oscillating bivariate Pascal subsolution with exact Ramsey boundary strips

## Scope

This is an independent written mathematical obstruction, not a proof or disproof of Erdős 77. The active W16 root owner and branch are untouched. The pinned starting evidence is W16 checkpoint f25089c403b3783a8e724f04560a23d1a1ae5c17, including the RamseyDrift/ClusterInterval work and CrossScaleReview.md. The previous review exhibited an oscillating diagonal sequence with monotonicity and bounded adjacent ratios. The result here is stronger: even a symmetric *two-dimensional* integer array satisfying the Ramsey Pascal recurrence, all actual Ramsey values in any prescribed finite-width boundary strips, the elementary product lower bound, the classical binomial upper bound, and the near-diagonal one-coordinate rate inequality can still have nonconvergent diagonal roots.

## Theorem

For every fixed integer M >= 2 there is a symmetric, coordinatewise nondecreasing integer array U(k,l), k,l >= 1, with all of the following properties:

1. U(k,l)=R(k,l) whenever min(k,l) <= M. This fixes two entire infinite strips, not merely a finite square.
2. U(k,l) >= (k-1)(l-1)+1.
3. U(k,l) <= U(k-1,l)+U(k,l-1) for k,l >= 2.
4. Consequently U(k,l) <= binom(k+l-2,k-1).
5. For every integer sequence s(n) with 0 <= s(n)=o(n), eventually U(n,n) <= 2^s(n) U(n-s(n),n). The same holds with the two coordinates exchanged.
6. liminf U(n,n)^(1/n)=2^(2/3) and limsup U(n,n)^(1/n)=2^(5/6). In particular the diagonal roots do not converge, and both endpoints are strictly larger than sqrt(2) and strictly smaller than 2.

Here R is the true classical Ramsey array. The construction does not assume its diagonal convergence. It only uses exact small-coordinate values, monotonicity, the elementary recurrence, and a known lower bound; all are independent of the target.

## Proof

Define f on positive integers by f(1)=0. For each N=4^j, j>=0, put

    f(n) = 2(N-1)/3 + min(n-N,N) + floor(max(n-2N,0)/2)
    (N <= n <= 4N).

The formula agrees at adjoining endpoints: f(4N)=2(4N-1)/3, which is the initial value in the next block. The first part of each block has increments 1, the second has increments alternating 0 and 1. Thus f is nondecreasing with increments at most 1, and takes nonnegative integer values.

At n=N and n=2N the exact ratios are

    f(N)/N = 2/3 - 2/(3N),
    f(2N)/(2N) = 5/6 - 1/(3N).

On [N,2N], f(n)/n=1-(N+2)/(3n), increasing. On [2N,4N], f(n)/n=1/2+(2N-2)/(3n)-e/n where 0<=e<1; the expression without the floor error is nonincreasing. It follows that the liminf and limsup of f(n)/n are exactly 2/3 and 5/6. In particular f(n) >= (2/3)n-O(1).

Now define four arrays:

    P(k,l) = (k-1)(l-1)+1,
    B1(k,l) = R(min(k,M),l),
    B2(k,l) = R(k,min(l,M)),
    E(k,l) = 2^f(max(1,min(k,l)-M+1)).

Set U=max(P,B1,B2,E). All four are coordinatewise nondecreasing. Symmetry of R exchanges B1 and B2, and P,E are symmetric. The product lower bound P<=R follows by taking l-1 disjoint red cliques of size k-1, and assigning all inter-clique edges blue (the trivial k=1 or l=1 boundary is immediate). For min(k,l)<=M, E=1, one of B1,B2 equals R and the other is <=R. Thus the exact boundary strips are preserved.

Each component satisfies the Pascal upper inequality. For P, the difference between the sum of the predecessors and P is (k-2)(l-2)>=0. For B1, if k<=M, use the true Ramsey recurrence; if k>M, the k-predecessor already equals B1(k,l). B2 is symmetric. For E, when k!=l one predecessor has the same minimum coordinate. On k=l the two predecessors are equal, and the unit bound on the increments of f gives E(k,k)<=2E(k-1,k). The maximum of finitely many nonnegative Pascal subsolutions is again a subsolution: whichever component attains the maximum at (k,l) is bounded by the sum of its predecessors, each of which is bounded by the respective maximum. This proves (3). The exact boundary U(1,l)=U(k,1)=1 and induction using Pascal's identity give (4).

For positive n sufficiently large, both B1(n,n),B2(n,n) are R(M,n) <= binom(M+n-2,M-1)=O_M(n^(M-1)), whereas E(n,n) grows exponentially and P(n,n)=O(n^2). Hence eventually U(n,n)=E(n,n). More generally, when s(n)=o(n), the same polynomial bound in n applies to both B components of U(n-s(n),n), P is O(n^2), and E grows exponentially in n-s(n). So both entries are eventually governed by E, and

    U(n,n)/U(n-s(n),n)
      = 2^[f(n-M+1)-f(n-s(n)-M+1)] <= 2^s(n).

The fixed shift M-1 changes neither asymptotic endpoint of f(n)/n (f has increments at most one). Thus (6) follows from the exact subsequential ratios above, including the liminf and limsup assertions, not just nonconvergence.

The eventual diagonal log numerator is nondecreasing with consecutive increments <=log 2; its normalized log and root differences consequently tend to zero. The construction therefore also obeys the one-sided drift and cluster-interval conditions used in the recent W16 checkpoint.

## Implication for the research plan

Even fixing *all* values with a coordinate <=M for any fixed M, rather than merely the known small diagonal values, leaves nonconvergence compatible with the Pascal inequality and the one-coordinate asymptotic inequality from the coupled-moment approach. Local monotonicity, upper recurrence, improved fixed-width boundary information, compactness, and vanishing adjacent changes do not logically force convergence. This does not rule out a stronger graph-specific recurrence across separated scales, a genuinely uniform estimate with growing M, or further actual Ramsey graph constraints. In particular the construction is not claimed to satisfy every known off-diagonal asymptotic bound, arbitrary graph product inequality, or to be realized by finite extremal graphs.

The exact proof is written mathematics; the companion Python replay validates representative finite instances with a Pascal source array in place of the true Ramsey array, and checks the explicit exponent endpoint formulas. The replay is not a formal Lean proof. No pinned Lean environment is available in this session; no kernel verification or upstream proof claim is made.
