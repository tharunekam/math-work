# Fractional polynomial phase capacities for the prime subproblem

Written finite theorem; not Lean-verified. The previous PolynomialPhaseCertificates.md
uses one polynomial per component. Here there may be overlapping certificates
of different degrees, fractional weights, and a mixture with ordinary incidence
charges. This is a structured prime theorem, not an improvement for unrestricted
prime phases.

## 1. Finite capacity theorem

Let P>=2 be an integer, D a set of distinct primes at least P, and for each p in
D choose k_p consecutive terms of a progression of step p and initial site a_p,
all in a finite integer interval I. Let f_1,...,f_t be nonzero integer
polynomials, with degrees r_i (constant nonzero polynomials are allowed). Write

    e(p,i) = 1 if p divides f_i(a_p), otherwise 0,
    L(p,i) = e(p,i) max(k_p-r_i,0).

Define ell_P(v) for an integer v by ell_P(0)=0 and, for v != 0,
ell_P(v) = floor(log_P |v|), computed by integer powers, not floating point.
The zero convention is intentional: zero sites are omitted from this charge.
Set c_i(x)=ell_P(f_i(x)).

For nonnegative real weights w_i and u_p, put

    demand(p) = u_p k_p + sum_i w_i L(p,i),
    capacity(x) = sum_{p:x in S_p} u_p + sum_i w_i c_i(x).

For every subfamily E of D with union U_E, one has the exact inequality

    sum_{p in E} demand(p) <= sum_{x in U_E} capacity(x).              (1)

Consequently if every demand(p)>=1 and every capacity(x)<=b, every subfamily
has |E|<=b|U_E|. For b=1 Hall's theorem supplies distinct representatives.
The statement with positive integral b gives b-fold capacity expansion.

Proof. For fixed i and p with e(p,i)=1, f_i(x) is divisible by p at every site
of S_p, by integer polynomial congruence. As f_i is nonzero of degree r_i,
at most r_i distinct integer sites are roots. Thus at least L(p,i) incidences
are at nonzero values. At each site x, the distinct primes charged to i all
divide the same nonzero integer f_i(x); their product divides it, and if there
are h such primes, P^h<=|f_i(x)|. Therefore at most c_i(x) incidences are
charged to i. Summing first over rows and then over sites proves the polynomial
part for each i separately. The ordinary incidence part is an exact double
count. Nonnegative weights preserve the inequalities. Restricting the row
family only decreases the site capacities, which explains why the same
certificate proves every Hall inequality.

The exact local version uses c_i(x)=#{p in D: p divides f_i(x)} if f_i(x)!=0,
and c_i(x)=0 otherwise. The logarithmic version above is independent of D.
One may also use per-polynomial upper bounds c_i=max_{x in I} c_i(x).
For a rational anchor a/b (integer a, positive integer b, gcd(a,b)=1), use
f(x)=bx-a. It has one root at most, and none if b>1. Thus noninteger anchors
can use k_p rather than k_p-1 in their demand. The actual initial integer
of the common interval may be arbitrarily large: translate to coordinates in
I=[0,H-1] first and evaluate both phases and polynomials there.

## 2. Exact obstruction to phase certificates

Take u_p=0, and fix a finite polynomial collection. Consider the linear
program minimizing sum_i c_i w_i over w_i>=0 subject to
sum_i L(p,i)w_i>=1 for each p. Its optimum, if feasible, is a valid uniform
expansion factor. If an E has |E|>b|U_E|, then U_E is nonempty and the vector

    y_p = 1/|U_E| for p in E, and 0 otherwise

is feasible for the LP dual: for each i the incidence count just proved
gives sum_p y_p L(p,i)<=c_i. Its objective is |E|/|U_E|>b.
This gives a concrete dual obstruction to any proposed fractional polynomial
cover, not just to a selected integer cover. The site-dependent LP can use
capacities c_i(x) separately; a Hall obstruction supplies the dual site
distribution assigning weight 1/|U_E| to each site of U_E.

In particular for a common-window family of comparable primes p>=P, any
deficient E of m rows of length k has, for any single rational anchor of
nonzero values bounded by P^C, at most C*m/(k-1) rows whose phases agree
with that anchor, when k>=2. A noninteger anchor improves k-1 to k. This
holds even if the anchor itself is outside the window by exponentially
large distances; the cost is the integer logarithm of its height relative
to the window, not the distance itself.

## 3. Structured polynomial saving with exceptional prime rows

Suppose p in (X/2,X], coordinates are taken in a common interval of polynomial
length H<=X^A for a fixed A, and a collection of integer rational anchors
a_i/b_i with |a_i|+b_i<=X^A has a fractional phase cover of a subset D_0:
there exist w_i>=0 with sum_{i:p|b_i a_p-a_i} w_i>=1 for each p in D_0.
Suppose sum_i w_i<=W. For X sufficiently large every nonzero anchor evaluation
has ell_{floor(X/2)} at most a constant C_A. Thus a row length
k>=1+C_A W (rounded up) is sufficient for D_0. Indeed divide all w_i by k-1
in (1). The bound uses arbitrary independent phases and is insensitive to
how the certificates overlap. It applies also with integral anchors having
height as large as X^(X^eta) if the product of their logarithmic costs and
total cover weight is still small.

Now suppose the uncovered set has M members. In a separate block of X L
consecutive slots use the sparse prime midpoint estimate from
UniformFourThirds.md, sections 2--4. For comparable distinct primes its A
and B(e,f) are bounded absolutely (sigma_-1(p)<=2; tau(gcd(p,q))<=2),
so any Hall-deficient subfamily there satisfies L^3<=C M. Thus
L=O(M^(1/3)+1) suffices for those rows. Allocate disjoint blocks to D_0 and
the exceptions, using coordinates relative to the same original interval
so that the anchor congruences and height bound are unchanged.

In particular if W=O(X^eta) and M=O(X^(1-delta)), eta<1/3, delta>0, the
sufficient common-window width for this structured prime subclass is

    O_A(X^(1+max(eta,(1-delta)/3))).

The polynomial-length assumption is self-consistent, e.g. A>=2 for the
displayed width after increasing X. The sparse estimate is an earlier
written dependency, not a Lean result. In general the required small
fractional phase cover need not exist. Ordinary incidence charges in (1)
can accommodate other low-degree rows without assigning them to a polynomial.
No universal bound on the combined LP, no new unconditional prime exponent,
and no improvement to the unrestricted prize bound is claimed.

## 4. Reproduction

The companion exact BigInt test checks (1) on actual row subsets, polynomial
root omissions, pairwise-distinct-prime product charges and positive
structured certificates, including signed translations and fractional
integer-scaled weights. It is a finite audit, not a proof of the asymptotic
dependency or a native Lean verdict.
