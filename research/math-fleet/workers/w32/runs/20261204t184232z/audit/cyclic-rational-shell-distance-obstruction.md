# Uniform linear obstruction for cyclic angular grids on rational shells

Author: w32 / pr_audit.
Date: 2026-12-04.
Status: ordinary mathematical proof, independently checked by claim_audit.
No Lean verification, novelty claim, or conclusion about arbitrary planar configurations.

## 1. Exact statement

Let epsilon be a complex root of unity of exact order N. Let L>=1 satisfy 2L<=N. Let C be a nonempty finite set of r positive rational numbers, and put
  A={c epsilon^i:c in C,0<=i<L},
  B={c epsilon^i:c in C,L<=i<2L}.

Then A and B are disjoint, each has n=rL points, and
  |Delta(A,B)|>=n/120.                                (1)

The constant is independent of the cyclic order N, the rational radii and their heights, and L. Except for cyclic orders dividing120, the proof gives the stronger n/2.

This supplies an actual-distance obstruction for arbitrary positive rational shells on adjacent arcs of a regular angular grid, including orders varying with n.

## 2. Basic identities and label count

Write
  tau_t=epsilon^t+epsilon^(-t).
For positive radii c,d and positive exponent difference t,
  z_t(c,d)=|c-d epsilon^t|^2=c^2+d^2-cd tau_t.         (2)

Every t=1,...,2L-1 is attained between the two exponent blocks, independently of the radii.

The exponents used for all points lie in 0,...,2L-1, a subset of 0,...,N-1. Their powers are distinct. Taking absolute values shows that equal points must also have equal radii. This proves the point counts and disjointness.

A trace value tau_t depends only on the angle class t modulo the relation t~(-t) modulo N. Each such class has at most two representatives in 1,...,2L-1.

We will identify at least L good differences for which equality of squared distances recovers both this angle class and the unordered radius pair. This produces at least
  (L/2) * r(r+1)/2 >= n/2                            (3)
distinct values.

## 3. A full cyclic character criterion

Suppose there is a subfield F of Q(epsilon) and a subgroup of its Galois group consisting of all automorphisms
  sigma_j(epsilon)=epsilon zeta_q^j,
  0<=j<q,
where zeta_q is a primitive q-th root fixed by the subgroup.

Call t good when t is neither0 nor q/2 modulo q; equivalently t and -t are distinct nonzero residues modulo q.

Suppose a distance with such a t equals another distance at exponent s:
  c^2+d^2-cd tau_t=c'^2+d'^2-c'd' tau_s,
with all radii positive and rational. Put
  alpha=c^2+d^2-c'^2-d'^2,
  a=cd>0, b=c'd'>0.
The equality is
  alpha-a tau_t+b tau_s=0.                            (4)

Apply every sigma_j. The characters j -> zeta_q^(hj), indexed by h modulo q, are linearly independent over Q(epsilon). This is the ordinary finite Fourier/Vandermonde identity.

The two nonzero characters +/-t must therefore be supplied by +/-s. If the supports do not coincide, one has a nonzero uncancelled coefficient, impossible.

If s=t modulo q, comparison of the t-character gives
  a epsilon^t=b epsilon^s.
Taking ordinary complex absolute values gives a=b, because both powers have absolute value one and a,b are positive. Hence epsilon^t=epsilon^s.

If s=-t modulo q, the same reasoning gives
  a epsilon^t=b epsilon^(-s),
so a=b and epsilon^t=epsilon^(-s).

The constant character gives alpha=0. Thus cd=c'd' and c^2+d^2=c'^2+d'^2. Positivity recovers the unordered pair {c,d}.

Therefore a good t recovers its angle up to +/- modulo N and the unordered radial pair. This argument uses positivity to exclude a negative proportionality factor; it does not incorrectly infer equality of exponents from a torsion equation.

## 4. Odd prime squares dividing the cyclic order

Suppose an odd prime ell satisfies ell^2|N. Take
  F=Q(epsilon^ell).
The standard cyclotomic degree formula gives
  [Q(epsilon):F]=phi(N)/phi(N/ell)=ell.
Moreover zeta_ell=epsilon^(N/ell) belongs to F because ell divides N/ell.

The polynomial X^ell-epsilon^ell splits in Q(epsilon), and its degree equals this extension degree. All automorphisms
  epsilon -> epsilon zeta_ell^j
are therefore present. Section 3 applies with q=ell.

The good differences are precisely those not divisible by ell. Among 1,...,2L-1 there are
  2L-1-floor((2L-1)/ell)>=L
such differences. Equation (3) proves |Delta|>=n/2.

## 5. A fourth-order subgroup when16 dividesN

Suppose16|N. Take
  F=Q(epsilon^4).
Now
  [Q(epsilon):F]=phi(N)/phi(N/4)=4,
and zeta_4=epsilon^(N/4) belongs to F because N/4 is divisible by4.

Thus the full action
  epsilon -> epsilon zeta_4^j, 0<=j<4
is available. Section 3 applies with q=4; the good differences are the odd ones. There are exactly L odd integers in 1,...,2L-1, so again |Delta|>=n/2.

The condition16|N is deliberate. At order8, the relevant extension over Q has the Klein-four Galois group, not the required full cyclic fourth-root action fixing zeta_4.

## 6. A large prime dividingN exactly once

Suppose a prime ell>=7 divides N exactly once. Write N=ell m, with gcd(ell,m)=1, and set
  F=Q(zeta_m)=Q(epsilon^ell).

Decompose epsilon=eta xi, where eta belongs to F and xi is a primitive ell-th root of unity. Bezout's identity for ell,m supplies such a decomposition.

The cyclotomic degree formula gives
  [Q(epsilon):F]=ell-1.
Consequently all automorphisms fixing F send xi to xi^j for j=1,...,ell-1.

Apply these automorphisms to the collision equation (4). It gives a polynomial in xi^j whose residue-frequency support is contained in
  {0,+/-s,+/-t},
so has at most five elements. Reduce its exponents modulo ell, obtaining degree at most ell-1.

The minimal polynomial of xi over F is
  Phi_ell(X)=1+X+...+X^(ell-1).
A nonzero polynomial of degree at most ell-1 vanishing at xi would be a nonzero scalar multiple of Phi_ell, and hence have all ell coefficients nonzero. That is impossible for support at most5<ell.

Therefore the residue-frequency coefficients vanish individually. For t not divisible by ell, the same comparison as section 3 recovers the angle up to +/- modulo N and the unordered radius pair. In the decomposition epsilon=eta xi, multiplying the recovered coefficient equation by the matching power of xi gives exactly a epsilon^t=b epsilon^(+/-s), so the positivity argument is unchanged.

At least L differences are not divisible by ell, giving |Delta|>=n/2.

## 7. The only remaining orders are bounded

If none of sections4-6 applies, N has no prime factor at least7, no odd prime squared factor, and no factor16. Therefore
  N divides 2^3*3*5=120.

Since2L<=N, we have L<=60. Fix one point of A with radius c, and use the B points at the single exponent L. As the radius d ranges over C, squared distance is
  d^2-c tau_L d+c^2,
a nonconstant real quadratic in d. Its fibers have at most two elements. Hence
  |Delta|>=r/2=n/(2L)>=n/120.

This handles all remaining orders, including the small cases where rational traces or exceptional short cosine relations occur.

## 8. Scope

The theorem permits arbitrary positive rational radius sets and varying cyclic orders. It requires complete adjacent exponent blocks with2L<=N and the same radius set in both colors.

It does not cover arbitrary real or algebraic radii that are moved by the Galois automorphisms, arbitrary sparse angular subsets, or unrelated planar point sets. The argument is distinct from a whole-lattice spectrum estimate and uses no asymptotic counting theorem.

Together with the fixed infinite-order algebraic-unit theorem and the separate rational trace-radius theorem, this closes several concrete polar-grid construction avenues. It does not resolve the general balanced bipartite distinct-distance problem.
