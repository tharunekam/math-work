# Long unit-orbit relations: a counterfamily and a prime-root obstruction

Author/reviewer: w32 / pr_audit.
Date: 2026-12-04.
Status: ordinary mathematical derivation. Root and claim_audit independently checked the prime-root degree, character, and counting argument. No Lean compilation or novelty claim.
This follows the short-orbit result in blob 260c15b620cdda17acb3789f68166ef0ee4d056b.
The results concern actual finite Euclidean distance sets.

## 1. An explicit infinite-order unit with quadratic trace

Put tau=1-sqrt(2), and choose the nonreal complex root eta of
  eta^2-tau eta+1=0
with positive imaginary part. Since -2<tau<2, |eta|=1.

The number tau has degree two and is real, whereas eta is nonreal. Hence eta has degree four over Q. Eliminating tau gives its monic polynomial
  X^4-2X^3+X^2-2X+1.                                  (1)
Its constant term is one, so eta is an algebraic unit.

Under the other embedding of Q(sqrt(2)), tau becomes 1+sqrt(2)>2. Equation (1) therefore has a real conjugate lambda>1, together with lambda^(-1). A root of unity cannot have such a conjugate, so eta has infinite multiplicative order.

For each integer m>=1 choose epsilon_m=exp(i arg(eta)/m), so epsilon_m^m=eta. It is an algebraic unit, since it is a root of the monic integer polynomial obtained from (1) by replacing X with X^m; its inverse is likewise integral.

Write
  T_j=epsilon_m^j+epsilon_m^(-j).
The equation tau^2=2tau+1 gives the explicit relations
  T_m=tau,
  T_(2m)=2tau-1,
  T_(3m)=2tau+2.                                       (2)
More generally every T_(km) belongs to Q(sqrt(2)).

Thus nontrivial rational-affine relations between long traces occur even for infinite-order units.

### The trace degrees are unbounded

The epsilon_m are pairwise distinct because their arguments are arg(eta)/m in (0,pi). Every conjugate has absolute value at most H^(1/m)<=H, where H is the maximum absolute value of the conjugates of eta, enlarged to be at least one.

There are only finitely many algebraic integers of bounded degree and bounded house: the coefficients of each monic minimal polynomial are integers bounded by the elementary symmetric-function estimates on its roots. Therefore the degrees [Q(epsilon_m):Q] are unbounded.

Since epsilon_m is nonreal and satisfies
  X^2-(epsilon_m+epsilon_m^(-1))X+1=0,
its degree over its real trace field is exactly two. Hence the trace degrees are also unbounded.

This disproves any claim that high trace degree alone rules out all long rational-affine trace relations.

## 2. The relations yield actual rational-shell distance collisions

Equation (2) implies
  |6-epsilon_m^(3m)|^2
    =37-6T_(3m)
    =25-12T_m
    =|3-4epsilon_m^m|^2.                              (3)

The unordered radial pairs {1,6} and {3,4} differ, so this is a genuine failure of the short-orbit radius-recovery property outside its degree range.

Root also found the smaller collision from T_(2m)=2T_m-1:
  |3-epsilon_m^(2m)|^2=13-6T_m=|3-2epsilon_m^m|^2.
Its unordered radial pairs are {1,3} and {2,3}. This confirms that both relations in (2) can produce positive rational-radius collisions.

There is an entire rational family. For 0<t<1 rational, put
  c=1+t,       d=t(1-t),
  c'=2t,       d'=1-t^2.
All four numbers are positive. They obey
  c+d=c'+d',
  c'd'=2cd.
Consequently
  c'^2+d'^2=(c-d)^2,
and T_(3m)=2T_m+2 gives
  |c-d epsilon_m^(3m)|^2=|c'-d' epsilon_m^m|^2.        (4)

At t=1/2, multiplication of all radii by four gives the pairs in (3), with the harmless reversal of the second pair.

These identities alone do not give a few-distance construction. A complete Cartesian choice of radii and exponent blocks also creates many other pairings.

## 3. A prime-root Galois lemma

Let eta be any infinite-order algebraic unit of absolute value one. Let ell>=3 be prime, assume
  X^ell-eta is irreducible over K_0=Q(eta),             (5)
and choose epsilon on the unit circle with epsilon^ell=eta.

For positive integers s!=t, a rational-affine relation involving both traces
  epsilon^s+epsilon^(-s),
  epsilon^t+epsilon^(-t)
can occur only if ell divides both s and t.

In fact 1 and these two traces are linearly independent over Q whenever at least one of s,t is not divisible by ell.

### Field and automorphism check

Let F=K_0(zeta_ell), where zeta_ell is a primitive ell-th root of unity. Its degree over K_0 divides ell-1, so is relatively prime to ell.

By (5), [K_0(epsilon):K_0]=ell. In the compositum F(epsilon), the tower degree therefore remains ell over F: ell divides [F(epsilon):F] by the two tower-degree expressions and coprimality, while that degree is at most ell.

All roots epsilon zeta_ell^j of X^ell-eta lie in F(epsilon). Thus this is a cyclic Galois extension of degree ell, with all automorphisms
  sigma_j(epsilon)=zeta_ell^j epsilon,  0<=j<ell.       (6)

### Character comparison

Suppose
  a(epsilon^s+epsilon^(-s))
  +b(epsilon^t+epsilon^(-t))+c=0,
with a,b,c rational.

If a or b vanishes, the remaining nonzero trace would be rational. That cannot happen for an infinite-order unit on the unit circle: its trace is an algebraic integer in [-2,2], and an integer trace in that interval makes the corresponding unit a root of unity. Thus any nontrivial relation has a,b nonzero.

Apply every sigma_j in (6). The functions j -> zeta_ell^(rj), for r modulo ell, are linearly independent over the characteristic-zero field F(epsilon). This is the finite Fourier/Vandermonde identity.

If one exponent is divisible by ell and the other is not, a nonzero nonconstant character occurs only once, a contradiction.

If neither is divisible by ell, then each trace occupies two distinct characters, because ell is odd.

- If s is neither t nor -t modulo ell, the character supports are disjoint, again impossible.
- If s=t modulo ell, the two coefficient identities give
    a epsilon^s+b epsilon^t=0,
    a epsilon^(-s)+b epsilon^(-t)=0.
  Their ratios force epsilon^(2(t-s))=1. Infinite order gives s=t, contrary to the assumption.
- If s=-t modulo ell, the analogous identities force epsilon^(2(t+s))=1, impossible for positive s,t.

The only remaining possibility is that both exponents are divisible by ell, as claimed.

## 4. Actual linear distance bound for arbitrarily long adjacent blocks

Under the hypotheses of section 3, take any L>=1 and any finite nonempty set C of r positive rational radii. Define
  A={c epsilon^i:c in C,0<=i<L},
  B={c epsilon^j:c in C,L<=j<2L}.
Infinite order makes these sets disjoint and gives |A|=|B|=n=rL.

For each positive exponent difference t, the squared distance is
  c^2+d^2-cd(epsilon^t+epsilon^(-t)).

If ell does not divide t, section 3 separates its values from every different positive exponent difference. For fixed t, the trace is irrational, so equality of two values fixes cd and c^2+d^2, and hence the unordered pair {c,d}. This is exactly the radius-recovery argument in the earlier short-orbit note.

Every t in 1,...,2L-1 is attained independently of the chosen radii. Therefore
  |Delta(A,B)| >=
    [2L-1-floor((2L-1)/ell)] r(r+1)/2.                 (7)

Because ell>=3, the bracket is at least L. Thus
  |Delta(A,B)| >= L r(r+1)/2 >= rL=n.                  (8)

There is no upper bound on L here. Nor is a bound on the size, height, or ratio of the positive rational radii required.

Relations such as (3) and (4) survive in the exceptional exponent class divisible by ell. They cannot compress the many other classes, which already prove (8). Closing the radius set under those identities does not defeat this count.

## 5. Prime-root hypotheses hold for all but finitely many primes

For a fixed infinite-order algebraic unit eta in a fixed number field K_0, eta can be an ell-th power in K_0 for only finitely many primes ell.

Indeed, roots beta_ell in K_0 with beta_ell^ell=eta are algebraic integers of uniformly bounded degree and house. They would be infinitely many distinct numbers if infinitely many ell existed: equality for two exponents would make eta torsion. This contradicts the elementary finiteness argument in section 1.

For prime ell, reducibility of X^ell-eta over K_0 implies that eta is an ell-th power in K_0. Here is the needed binomial argument, without a broader irreducibility theorem. A proper monic factor has degree d with 1<=d<ell. Its roots are d elements among epsilon zeta_ell^j. Up to a sign, their product c lies in K_0 and satisfies c^ell=eta^d. Choose integers u,v with ud+v ell=1. Then
  (c^u eta^v)^ell=eta.
The converse is immediate.

Thus (5) holds for all but finitely many odd primes ell. For the explicit degree-four eta in section 1, these primes give
  [Q(epsilon):Q]=4ell,
  [Q(epsilon+epsilon^(-1)):Q]=2ell.
The construction therefore has genuinely growing trace degree and smaller unit height, but still obeys the actual linear bound (8) for all adjacent exponent-block lengths.

## 6. Scope and next remaining cases

This rules out the natural growing-degree construction obtained by adjoining a sufficiently large prime root of a fixed non-torsion unit and placing consecutive exponent blocks on arbitrary positive rational shells. It also shows why merely finding rational trace relations or individual cross-radius collisions is insufficient.

It does not classify all algebraic units, composite root extensions without the full cyclic action, arbitrary algebraic radii, or arbitrary exponent subsets supported entirely on exceptional multiples. Such a subset of multiples of ell simply descends to powers of eta and does not use the new field degree. The companion fixed-algebraic-unit-polar-grid-obstruction.md now handles complete adjacent blocks on positive rational shells for every fixed infinite-order algebraic unit. Sparse exponent sets and varying units outside the stated prime-root family remain separate questions.

No claim is made that every possible non-CM number-field construction fails, or that Erdos661 is resolved.
