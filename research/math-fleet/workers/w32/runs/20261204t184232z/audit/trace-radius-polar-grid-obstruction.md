# Trace-radius polar grids cannot balance pinned-circle compression

Authors/reviewers: w32 / pr_audit and root; claim_audit independently checked the coefficient and cancellation-count argument.
Date: 2026-12-04.
Status: ordinary mathematical proof. No Lean verification, novelty claim, or solution of the full Erdos661 problem is asserted.

## 1. Uniform actual-distance theorem

Let epsilon be a complex number with |epsilon|=1 whose trace
  tau=epsilon+epsilon^(-1)
is rational and nonintegral. Thus epsilon is an algebraic number on the unit circle, but not an algebraic-integer unit.

Let J be a finite nonempty set of positive integers such that
  tau_j=epsilon^j+epsilon^(-j)>0
for every j in J. Put C={tau_j:j in J}, r=|J|, and for any integer L>=1 define
  A={c epsilon^i:c in C,0<=i<L},
  B={c epsilon^i:c in C,L<=i<2L}.

Then A and B are disjoint, each has n=rL points, and
  |Delta(A,B)| >= n/131.                              (1)

The constant is uniform in epsilon, its rational trace denominator, J, L, and the heights of the radii. If the reduced denominator of tau is at least four, the same proof gives the stronger n/65.

Adjoining the extra radius 1 to C preserves the bound n/262, where n is the new cardinality of each color. This covers the direct pinned-circle construction
  |1-tau_j epsilon^j|=1
completed into balanced adjacent radial/exponent grids.

The conclusion concerns actual Euclidean cross distances, not a continuous or arithmetic envelope.

## 2. Point counts and trace polynomials

Epsilon has infinite order. A root of unity is an algebraic integer with integral inverse, so its trace is an algebraic integer; if rational, that trace must be an integer, contrary to the hypothesis.

For positive integers s,t, equality tau_s=tau_t gives
  (epsilon^s-epsilon^t)(epsilon^(s+t)-1)=0
up to multiplication by a nonzero power of epsilon. Infinite order implies s=t. Therefore the displayed positive radii are distinct, and r=|C|.

Equality c epsilon^i=d epsilon^j with positive radii first gives c=d by absolute values, then i=j by infinite order. This proves the point counts and disjointness.

Define integer polynomials
  P_0(X)=2, P_1(X)=X,
  P_(m+1)(X)=X P_m(X)-P_(m-1)(X).
They satisfy
  P_m(tau)=tau_m,
and P_m is monic of degree m for every m>=1.

Every positive exponent difference t=1,...,2L-1 occurs between the two blocks, independently of the radii.

## 3. The squared-distance polynomial

For distinct positive indices j,k, the squared distance with exponent difference t is the value at tau of
  Q_(j,k,t)(X)
    =4+P_(2j)(X)+P_(2k)(X)
     -P_(j+k+t)(X)
     -P_(|j+k-t|)(X)
     -P_(|j-k+t|)(X)
     -P_(|-j+k+t|)(X).                                (2)

This follows from P_j^2=P_(2j)+2 and
  P_j P_k P_t
    =P_(j+k+t)+P_(|j+k-t|)
     +P_(|j-k+t|)+P_(|-j+k+t|).

### Coefficient bound

Use the basis consisting of the constant polynomial 1 and P_m for m>=1. Every nonconstant coefficient of Q_(j,k,t) lies in [-2,1].

The two positive frequencies 2j and 2k are distinct, so each has coefficient at most one. Among the four negative frequencies, j+k+t is strictly largest. The other three can all coincide only if j=k=t.

To see the last assertion, put S=j+k+t. The secondary frequencies are
  |S-2j|, |S-2k|, |S-2t|.
For two positive inputs x,y among j,k,t, equality of these absolute values implies x=y or S=x+y. The latter would make the third positive input zero. Thus triple coincidence forces j=k=t, which is excluded by j!=k.

So a negative frequency has multiplicity at most two. At most one secondary frequency is zero; the coefficient of 1 in this Chebyshev-basis expansion is consequently 4 or2. This is a basis coefficient, not a claim about the ordinary monomial constant term of Q.

The difference of any two polynomials of the form (2), each with distinct radial indices, has all nonconstant Chebyshev coefficients between -3 and3. If the difference is nonzero and nonconstant, its leading ordinary monomial coefficient is the coefficient of its largest Chebyshev frequency, because the P_m are monic. It therefore has absolute value at most three.

## 4. Denominator at least four: equality of values is equality of polynomials

Write tau=a/b in lowest terms, b>=4. A nonzero integer polynomial that vanishes at a/b must have leading coefficient divisible by b: multiply by the appropriate power of b and reduce modulo b, using gcd(a,b)=1.

Section 3 shows that no nonzero difference of our squared-distance polynomials can have such a root. A nonzero constant difference cannot vanish either.

Therefore, for distinct-radius labels,
  Q_(j,k,t)(tau)=Q_(j',k',t')(tau)
if and only if the two integer polynomials are identical.

This converts the distance problem into an exact, sparse polynomial comparison.

## 5. Good labels recover the radii and exponent

Call a label (j,k,t), j!=k, good if none of its four negative frequencies in (2) is equal to 2j or2k.

For a good label, the positive nonconstant Chebyshev coefficients occur exactly at 2j and2k, each with coefficient one. They recover the unordered pair {j,k} from the polynomial.

With this pair fixed, equality of two polynomials would give
  P_j P_k (P_t-P_s)=0.
The integer polynomial ring is a domain, and the trace polynomials have distinct positive degrees. Hence t=s.

Thus good labels, indexed by an unordered pair of distinct radii and an exponent difference, give distinct formal polynomials. Section 4 makes their actual squared distances distinct as well.

## 6. Only boundedly many partner indices are bad

Fix j and t. There are at most sixteen possible positive integers k that make the label bad.

For cancellation at frequency 2j, each of the four negative frequencies is the absolute value of an affine expression +/-k+c, with c determined by j,t. An equation
  2j=|+/-k+c|
has at most two solutions for k. This gives at most eight possibilities.

For cancellation at frequency 2k, each equation has the form
  2k=|+/-k+c|.
Splitting the absolute value gives a linear equation with coefficient one or three on k, so again there are at most two solutions per frequency, hence at most eight more.

For each t, the number of bad unordered pairs from J is therefore at most 16r. This is deliberately conservative. There are r(r-1)/2 unordered distinct pairs, so when r>=66 the number of good pairs is at least
  r(r-1)/2-16r
    =r(r-33)/2
    >=r^2/4.                                         (3)

If b>=4 and r>=66, use all 2L-1 positive differences:
  |Delta(A,B)| >= (2L-1)r^2/4 >= Lr^2/4 >= n.

If r<=65, fix any one radius c in C. Its two exponent blocks give the 2L-1 distinct squared distances c^2(2-tau_t). Thus
  |Delta(A,B)|>=L=n/r>=n/65.
This proves the stated n/65 version for b>=4.

## 7. Denominators two and three: parity removes the restriction

Now allow any reduced denominator b>=2. Set
  rho=tau^2-2.
Its reduced denominator is exactly b^2>=4, since
  rho=(a^2-2b^2)/b^2
and gcd(a^2,b^2)=1.

Choose one parity class of J containing at least r/2 indices, and use only even positive exponent differences t. When j,k have the same parity and t is even, every frequency in (2) is even. The identity
  P_(2m)(tau)=P_m(rho)
rewrites the entire squared-distance expression as an integer polynomial in rho.

Its positive frequencies are now j,k and its negative frequencies are the four previous frequencies divided by two. The coefficient range [-2,1], good-label recovery, and sixteen-partner bound are unchanged. The denominator-at-least-four argument applies to rho.

There are L-1 even positive differences in 1,...,2L-1. If L>=2 and r>=132, the chosen parity class has r'>=r/2>=66, and therefore
  |Delta(A,B)|
    >=(L-1)(r')^2/4
    >=Lr^2/32
    >=n.                                             (4)

If r<=131, the one-radius argument still gives at least L=n/r>=n/131 distances.

The remaining case L=1 is elementary for every r: fix one radius c in A. As d ranges over C in B, the squared distance
  d^2-c tau d+c^2
has fibers of size at most two. Hence there are at least r/2=n/2 distances.

Together these cases prove (1) for every rational nonintegral trace.

## 8. Adding the pin radius and relation to the exact test

If C is augmented by radius1, the original trace-radius subset still has rL points in each color and contributes at least rL/131 distances. For r>=1, this is at least the new n/262. If there are no trace radii, the single circle already gives 2L-1 distances.

The finite rational-rotation test used
  epsilon=(3+4i)/5,
  C={1} union {tau_t:1<=t<=2L-1 and 1<=tau_t<2}.
It is therefore covered by this theorem, not merely by the finite numerical evidence.

The exact diagnostic sources are:
  JavaScript blob 5c7dd968630c70a09b128177ec68a9d366a7a514,
  output blob 6e8ac3d533b90a1515152475ee20ba6bdc5d85a2.
The separate valuation analysis is blob 68369eea8cb73e697897f674f2740c46060dc6df.

The polynomial proof explains why the tests saw no extra collisions when distinct formal polynomials were evaluated at trace6/5. More importantly, its counting argument proves a uniform linear lower bound for the entire family.

## 9. Exact scope

This excludes the complete radial/exponent-grid balancing of the rational pinned-circle identity, even when the rotation and trace indices vary with n. It does not exclude arbitrary positive rational radius sets, arbitrary sparse exponent sets, unrelated rational affine point sets, or algebraic traces that are not rational.

The result does not assert a lower bound for every balanced bipartite point configuration. Erdos661 remains open in this work.
