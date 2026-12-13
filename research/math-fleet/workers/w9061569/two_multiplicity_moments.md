# Two-multiplicity modular obstruction at fixed-offset Ramsey orders (G26)

## Statement

Fix an integer j>=0 and eta in {0,1}, and let d tend to infinity
through one parity. Put

    n=(d+j)^2+floor((d+j)/2)+eta=d^2+s,
    s=A*d+x, A=2*j+1/2,
    x=j^2+(j-epsilon)/2+eta, epsilon=(d+j) mod 2.

Assume x!=1. For all sufficiently large d, there is no simple
d-regular C4-free graph of order n having at most six distinct
adjacency eigenvalues and at most two distinct multiplicities among
the nonprincipal eigenvalues (multiplicities over R). This includes
both bands at EVERY fixed j along odd d. It also includes even d
except the upper j=0 and lower j=1 bands, where x=1 and the modular
argument does not apply. At j=0 the included bands have an explicit
sufficient threshold d>=10^6 (see below).

In particular this excludes all regular six-distinct-eigenvalue
witnesses whose five nonprincipal roots split into at most two
rational irreducible factors. The factor degrees 5, 4+1, and 3+2
are all covered, including reducible equal-multiplicity groups.
It is NOT an exclusion of arbitrary six-eigenvalue graphs, or
of unrestricted graphs or the canonical Erdős 552(ii) target.

A more general exact necessary ledger is established below for
any fixed bound on the number of distinct nonprincipal roots with
two multiplicity values, without the six-eigenvalue restriction.

This follows the verified G26 cubic-clique-hole checkpoint
7fdddf87c459d17a2df9473b71de138e81c5791b. The new argument is
a modular elimination of the two multiplicities, followed by a
fourth-moment contradiction. It does not repeat G16 isolate and
private-pair results or W103's rounded-cut results.

## 1. Exact spectral inputs

A d-regular C4-free graph component has at least 1+d(d-1)
vertices, by counting length-two walks from a vertex. For fixed j
and large d, n<2(1+d(d-1)), hence the graph is connected and d
is its simple principal eigenvalue. Let H=n-1 count nonprincipal
eigenvalues with multiplicity. For the zero-codegree leave L,

    A_G^2=(d-1)I+J-L,
    L*1=(n-1-d(d-1))*1.

On the orthogonal complement of 1, every adjacency eigenvalue
lambda has |lambda|^2<=s+2d-2=O_j(d). The exact traces of A_G,
A_G^2 and A_G^4 are 0, nd and n(2d^2-d). The latter counts
closed walks of length four; a nonbacktracking four-cycle is
excluded. Equivalently, each row of A_G^2 has one diagonal entry
d and exactly d(d-1) off-diagonal ones. Thus

    sum_nonprincipal (lambda^2-d)^2 = d(d-1)(s+d),       (1)
    sum_nonprincipal lambda^4 - H*d^2 = d(d-1)(s-d).    (2)

These are different ledgers; (1) is the nonnegative residual
energy, (2) is the signed fourth excess.

## 2. Modular separation of the multiplicity groups

If all nonprincipal eigenvalues have the same multiplicity m,
their distinct roots form a Galois-stable list, and the list trace
is an integer. Consequently m divides d. Since m>=H/5>d for
large d, this case is impossible.

Otherwise there are two groups of p and q distinct nonprincipal
eigenvalues, of multiplicities m and k, respectively. Each group
is Galois-stable: rational algebraic conjugates have equal
multiplicity in the integral characteristic polynomial. Its
monic product polynomial and power sums are therefore integral.
Let t,u be the first and second power sums of group p, and v,w
those of group q. Then

    mp+kq=H,   mt+kv=-d,   mu+kw=nd-d^2.

Define Delta=q*t-p*v and Gamma=q*u-p*w. Eliminating k gives

    m Delta=-q*d-H*v,
    m Gamma=H*(q*d-w)-q*d*(d-1).

Eliminating m now yields the exact identity

    H*[Delta*(q*d-w)+Gamma*v]
       = q*d*[(d-1)*Delta-Gamma].                       (3)

In particular H/gcd(H,qd) divides Z=(d-1)*Delta-Gamma.
Since 2H=2d^2+(4j+1)d+2(x-1), gcd(H,d) divides the
nonzero fixed integer 2(x-1). Therefore gcd(H,qd) is bounded
uniformly in d when p,q,j are fixed. Meanwhile Delta=O_j(sqrt(d))
and Gamma=O_j(d), so |Z|=O_j(d^(3/2))=o(H/gcd(H,qd)).
The integer multiple in (3) must vanish exactly.

Combining Gamma=(d-1)Delta with the three moment equations
forces the two separate exact sector identities

    u=p*d+(d-1)*t,    w=q*d+(d-1)*v.                    (4)

This is the new modular separation. It holds for any fixed p,q
when gcd(d,H) stays bounded, even if p+q>5, and without
assuming irreducibility within a multiplicity group.

## 3. One group has zero trace, the other has small multiplicity

By (4) and the eigenvalue bound, both integral traces t,v are
O_j(1). If a group of h distinct roots has nonzero integer trace z,
its sum of squared residuals is at least

    sum (lambda_i^2-d)^2 >= (d-1)^2*z^2/h

by Cauchy-Schwarz and (4). Equation (1) then bounds that group's
multiplicity by O_j(d). Both groups cannot have nonzero trace,
because their total multiplicity is H of order d^2.
Both traces cannot vanish because mt+kv=-d.

Relabel the zero-trace group as p. The other trace is v=-a with
a positive integer, and

    k=d/a, a divides d,  w=(q-a)d+a,   1<=a<=q          (5)

for sufficiently large d, using w>=0. Its multiplicity is O(d),
and m=(H-q*d/a)/p is of order d^2. By (1), each root of group p
has lambda_i^2=d+O_j(sqrt(d)); hence it is within O_j(1) of
one of +/-sqrt(d). Its exact trace zero forces equal counts
of positive and negative roots. Thus p is even.

Now p+q<=5 leaves only p=2 with q=1,2,3, or p=4 with q=1.
This conclusion depends on actual graph moments, not a
prescribed leave or regular quotient.

## 4. Two-root bulk group: all three possible outlier sizes fail

When p=2, (4) and trace zero imply the roots are exactly
+sqrt(d), -sqrt(d), so their fourth power sum is 2d^2.
Let W4 be the fourth power sum of the q other roots.
Equations (2) and (5) give

    W4 = q*d^2+a*(d-1)*(s-d).                           (6)

If q=1, its integer root e satisfies e^2=d+(d-1)e, hence
e=d or -1. It is nonprincipal, so e=-1 and a=1.
Equation (6) would give 1=d^2+(d-1)(s-d), i.e.
(d-1)(s+1)=0, impossible.

For q=2 or 3, write T=-a and W2=(q-a)d+a. For two roots
the elementary identity is

    W4=(W2^2+2*T^2*W2-T^4)/2.

For three roots, with W3 the third power sum, Newton identities
give

    W4=W2^2/2+(4/3)*T*W3-T^2*W2+T^4/6.

Since |W3|<=max|lambda_i|*W2=O_j(d^(3/2)), and 1<=a<=q<=3,
in both cases

    W4/d^2 = (q-a)^2/2+O_j(d^(-1/2)).

But (6) requires a limit q+a(A-1)>=q-a/2. For q=2, a=1,2
the gaps q-a/2-(q-a)^2/2 are 1,1. For q=3, a=1,2,3
they are 1/2,3/2,3/2. Each is strictly positive.
The required fourth moment is too large. This eliminates p=2.

## 5. Four-root bulk group: a nonzero fractional remainder

Now p=4,q=1. As above the remaining singleton root is -1,
with multiplicity k=d. Thus m=(H-d)/4. Let U4 be the integer
fourth power sum of the four distinct bulk roots. Using (2),

    U4-4d^2 = 4d(d-1)(s+1)/(n-1-d).

Put a0=2A=4j+1 (odd), b0=2x (integer) and
D=2d^2+(a0-2)d+b0-2, twice the denominator. Polynomial
division gives the EXACT identity

    4d(d-1)(a0*d+b0+2)
       = D*(2*a0*d+2*b0+4-a0^2)+R,

    R=a0*(a0^2-2*a0-4*b0)*d
          -(b0-2)*(2*b0+4-a0^2).

The coefficient of d in R is nonzero, since a0 is odd and
a0^2-2*a0-4*b0 is odd. The quotient term is integral. For
fixed j, parity and eta, 0<|R|<D for all sufficiently large d,
contradicting the integral U4. This rules out p=4 and proves
the theorem.

## 6. Explicit nearest-band threshold

At j=0 with x!=1, x in {-1/2,0,1/2}, gcd(H,d)<=3.
For d>=10^6, B=max|lambda|<=2 sqrt(d); pq<=6 implies
|Delta|<=24 sqrt(d) and |Gamma|<=24d, hence |Z|<=25 d sqrt(d).
But H/gcd(H,qd)>=(d^2-1)/12>25 d sqrt(d).
The modular separation is exact.

The residual energy is <=1.51d^3, so any nonzero-trace group
of h<=4 roots has multiplicity <=3.02 h d (using
(d-1)^2>=d^2/2). Two such groups cannot cover H.
After (5), m> d^2/(2p), so each root in the zero-trace group
has |lambda^2-d|<=4 sqrt(d), and is within 4 of a signed sqrt(d).
Since p<=4 or (before parity) p<=4, sqrt(d)>4p forces p even.
For q=2,3, W2=(q-a)d+a, B<=2 sqrt(d). The pair/triple
identities bound W4 from above by
    ((q-a)^2/2)*d^2 + 6d+19+8 sqrt(d)*(2d+3).
For d>=10^6 the error is < d^2/10, whereas (6) gives
W4>=(q-a/2)d^2 (because s>=d/2-1/2). The exact gaps above
are at least d^2/2. For p=4,q=1 the three remainders after
clearing the factor of two are
    x=-1/2: R=3(d+1)
    x=0:    R=6-d
    x=1/2:  R=5-5d.
Each is nonzero with |R|<D for d>=10^6.
Thus the displayed threshold is sufficient on the included
nearest bands (odd d either eta, even d lower eta).

## 7. Small additional irregular consequence

The preceding G26 theorem reduced irregular six-distinct-eigenvalue
witnesses at nearest bands to a quadratic principal irreducible
factor. Its two conjugates have multiplicity one. The remaining
four roots cannot all have the same multiplicity: that would be
m=(n-2)/4, and the trace equation would be T+m*t=0, where
T is the integral trace of the principal factor and t is the
integral trace of the remaining monic polynomial. Since the
principal eigenvalue is d+O(1), its other conjugate is
O(sqrt(d)) by the established nonprincipal bound, so
0<T<m for sufficiently large d. This is impossible.
In particular a single irreducible quartic nonprincipal factor
is excluded, although reducible quartics with unequal
multiplicities remain.

## 8. Verification and scope

TwoMultiplicityMoments.lean checks the exact elimination,
integer gap, sector ledger, singleton factor, pair/triple Newton
identities, polynomial division and nonzero remainder coefficient.
The full spectral proof and asymptotic estimates are mathematical,
not an end-to-end Lean proof. No new canonical solution is claimed.
The audit uses exact graph characteristic polynomials, integer
moments and finite arithmetic, with small genuine graph controls
outside the large-degree threshold. Abstract scalar ledgers are
not asserted to be graph realizations. No unrestricted Ramsey
nonexistence or novelty relative to all external literature is
claimed.
