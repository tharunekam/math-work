# Nonuniform split-prime rotations in finite CM windows

Status: ordinary proof, not Lean and not a solution of Erdős 661.
This note examines the complete cross-distance palette for one concrete
candidate: restrict a CM integer window to an arbitrary CRT code, and use
the split-prime agreements of each difference to produce many actual
integral elements of the same relative norm. The input field, dimension,
window radius, code, and exponents may all vary.

The exact finite-window inequality is (3). The uniform covering-radius
test (10), the short-rank bound (13), and the small-prime supply bound
(15) describe three limitations. None is asserted to be a lower bound
for the actual palette in the remaining sparse regime.

## 1. Exact rotations, including the unit issue

Let K/F be CM quadratic, [F:Q]=d. Embed O_K as a lattice Lambda in C^d
using one embedding tau_j from each conjugate pair, and put

    P_R = {z : max_j |tau_j(z)| <= R},    N(R) = |Lambda intersect P_R|.

At a split F-prime p_i with residue field of size q_i, write
p_i O_K = P_i bar(P_i). Assume P_i principal, and choose an integral
generator pi_i. Its conjugate generates bar(P_i). Then

    gamma_i = pi_i / bar(pi_i)

has exactly relative norm one. Its divisor is P_i/bar(P_i). This exact
ratio, not a comparison of arbitrary generators of principal ideals,
is what avoids a totally positive unit correction.

Let a,b be distinct lattice points in P_R and w=a-b. Write
u_i = v_{P_i}(w), v_i = v_{bar(P_i)}(w), e_i = u_i+v_i. All

    w * product_i gamma_i^{t_i},    -u_i <= t_i <= v_i,                (1)

are integral, are nonzero, have exactly the same relative norm as w,
and lie in P_(2R). Indeed outside P_i and bar(P_i) the multiplier is a
unit, and at these two primes its valuations are t_i and -t_i.
At every complex embedding the multiplier has absolute value one.
Different exponent vectors give different ideals. Multiplication by
the w_K roots of unity gives that many different generators per ideal.

Thus every such norm has at least

    w_K * product_i (1+e_i)                                          (2)

actual integral representatives in the same archimedean window. This
does not assert that all norm-lift ideals are principal or that all
representations arise this way. It uses only independent explicitly
realized principal split allocations.

Choose depths k_i>=1 for a list of such p_i. A residue modulo
I = product_i (p_i O_K)^{k_i} is a pair of local digits at each i.
For two codewords c,c', let e'_i be the sum of their two agreement
valuations truncated at k_i. This definition includes e'_i=2k_i
when both residue coordinates are equal at full precision.
For masks C_A,C_B in O_K/I put

    L = min_{c in C_A,c' in C_B} product_i (1+e'_i(c,c')).

Take any disjoint nonempty A,B subset P_R intersect Lambda whose
residues obey the respective masks, and write D(A,B) for their set of
distinct Euclidean cross distances under the first complex embedding.
Squared distance is tau_1((a-b)bar(a-b)); tau_1 is injective on F.
All cross differences are nonzero, so the different squared distances
have disjoint representative sets in P_(2R) \ {0}. Therefore

    |D(A,B)| <= (N(2R)-1)/(w_K L).                                  (3)

The subtraction of 1 excludes the zero lattice point.
This is a bound on the complete palette, not one distinguished distance.
One must still show that the right-hand side is small compared to the
number of points. The rest of the note keeps that separate.

## 2. A code can defeat the simple common-denominator cancellation

For illustration, use r distinct split primes of identical norm q and
depth one. The CRT ground set has 2r coordinates over F_q.
Let C_s be the Hamming ball of words of weight at most s, 0<=s<=r.
For each pair from C_s its difference has >=2r-2s zero coordinates.
If e_i=0,1,2 counts the two local agreements, then 1+e_i >= 3^(e_i/2).
Thus L >= 3^(r-s). The density is

    delta_s = q^(-2r) * sum_{j=0}^s binom(2r,j)(q-1)^j.

The certified density-multiplicity product for the specific guaranteed
value L_0=3^(r-s) satisfies the exact bound

    delta_s L_0 <= ((q+2)^2/(3q^2))^r.                              (4)

Indeed multiply the binomial sum by 3^(-s), dominate each term by its
value with 3^(-j), and use the binomial theorem. For these balls L_0 is
also the actual minimum: choose two codewords with disjoint supports
of size s whose union is exactly s whole pairs of coordinates. This
is possible by partitioning those 2s coordinates into two s-sets.
Then exactly r-s pairs agree twice and the other s agree nowhere.

For q=2 and s=floor(r/2), the normalized product is (4/3)^r up to
polynomial factors in r. One can check the lower exponential rate
from the single binomial coefficient at j=s using Stirling's formula.
For q>=3 the bound in (4) is already less than one. If s>=r the two
balls contain words with no coordinate agreements and L=1.

This example matters because varying the primes across differences
really does escape the elementary common-ideal index cancellation.
It is nevertheless far from an ambient 4^d volume factor.

For arbitrary masks, unequal sizes, and arbitrary depths, the
independently checked code inequality is

    L sqrt(delta_A delta_B)
       <= product_{q_i=2} (3-2^(1-k_i)) <= 3^{r_2} <= 3^d,            (5)

where r_2 is the number of chosen norm-2 F-primes. At depth one an
independent sharper estimate gives (25/16)^{r_2}.
The detailed weighted-max tensor proof is in companion blob
e4bf42641163e12757839567d2e4d038416f6e9b. These bounds concern the
explicit minimum obtained from the truncated valuation code; they do
not limit additional divisibility of particular short differences.

## 3. A finite, varying-degree occupancy test

Let rho_0 and rho_I be the covering radii of Lambda and I in the
norm z -> max_j |z_j|. For either lattice one can choose a measurable
fundamental region contained in the closed ball of its covering radius.
For instance, assign each point to a nearest lattice point, breaking
ties by a fixed translation-invariant total order on the lattice
(e.g. lexicographic order in a fixed lattice basis). The set of nearest
lattice points is finite. The resulting assignment is measurable and
translation equivariant; the cell of zero is bounded, its translates
partition the space, and its volume is the lattice covolume.
This avoids assuming that ties have measure zero for a max norm.

For each residue class of I, place one such I-cell at each member of
that class in P_R. The disjoint cells lie in P_(R+rho_I). As
covol(I)=[Lambda:I]covol(Lambda), summing over a mask C gives

    #{x in Lambda intersect P_R : x mod I in C}
       <= delta_C vol(P_(R+rho_I))/covol(Lambda).                    (6)

In the other direction, the Lambda-cells centered at points in P_(2R)
cover P_(2R-rho_0) whenever 2R>=rho_0. Thus

    N(2R) >= vol(P_(2R-rho_0))/covol(Lambda).                       (7)

If |A|=|B|=n, use the geometric mean of the two bounds (6). Since
vol(P_R)=pi^d R^(2d), (6)--(7) imply for T=(N(2R)-1)/(w_K L),

    T/n >= [1/(w_K L sqrt(delta_A delta_B))]
              * ((2R-rho_0)/(R+rho_I))^(2d)
            - 1/(w_K L n).                                         (8)

No asymptotic for a field, ideal, degree or occupation count is used.
Combining (5) with (8) gives

    T/n >= w_K^(-1) *
        [ ((2R-rho_0)/(R+rho_I))^2 / 3 ]^d - 1/(w_K L n).         (9)

In particular, if

    R >= 4 rho_0 + 7 rho_I,                                        (10)

then the ratio of radii in (8) is >=7/4 and the main term in (9)
is at least (49/48)^d/w_K. The elementary bound w_K<=8d^2
makes this exceed one eventually with room for the subtracted term.
Therefore in this precisely specified, degree-uniform range the
proposed certificate (3) cannot itself establish o(n/sqrt(log n)).
This does not preclude the actual palette from being smaller than (3).

The stronger prime-supply estimate in section 5 makes (10) far from
sharp. For every fixed epsilon>0 it already suffices that the ratio
(2R-rho_0)/(R+rho_I) be >=1+epsilon eventually, as long as the
degree tends to infinity and the norm-2 prime inputs are principal.
If the code uses no norm-2 primes at all, (5) has right-hand side one.

## 4. Exact short-span constraints

The following facts apply when even (6)--(7) are too loose.

Let P be principal and split over F and suppose its absolute norm is
a rational prime ell. Put gamma=pi/bar(pi). Then

    Q(gamma)=K.                                                      (11)

To see this, let H=Q(gamma). The divisor of gamma in K has a single
pole bar(P), of order 1. At the contracted prime q of H every prime of K
above q must be a pole. Thus there is only one, its ramification index
is one (since the upstairs valuation is -1), and its residue degree is
one (its residue field has prime order). The fundamental identity
sum e f=[K:H] gives (11).

More generally, when the absolute norm of P is ell^f, the same
argument shows [K:Q(gamma)]<=f. Therefore a nonzero Q-vector space
U subset K stable under multiplication by gamma has dimension at
least [Q(gamma):Q]>=2d/f. Indeed it is a vector space over Q(gamma).

Translate the exponent box (1) to start at t_i=0 by rebasing w to one
endpoint. Its side lengths are e_i+1. Begin with the Q-span of the one
endpoint, then extend one exponent range by one step at a time. If U
was the span of the previous box, the new span is U+gamma_i U.
Unless U is invariant, its dimension grows by at least one. Hence,
if all residue degrees f_i are <=f_max, the span of the exact shell
contains a subspace of dimension at least

    min(ceil(2d/f_max), 1+sum_i e_i).                                (12)

Every point in this shell lies in P_(2R). In particular, for prime-norm
rotations and r_short = dim_Q span(Lambda intersect P_(2R)) < 2d,

    sum_i e_i <= r_short-1.                                          (13)

The corresponding allocation multiplicity from these primes is at
most w_K 2^(r_short-1). This is a structural test in genuinely sparse
windows, not a volume estimate. It does not assert a doubling rate
from rank alone: even full-span lattice convex bodies can have only
polynomial doubling.

Also, for any r-dimensional real span of lattice points in a fixed
Minkowski window P_R, the elementary packing bound is

    #{Lambda intersect P_R in this span} <= (1+2R)^r.

Indeed nonzero integral differences have absolute field norm >=1,
so their embedding sup norms are >=1. The radius-half balls of the
induced norm about the selected points have disjoint interiors and
fit in radius R+1/2. For a rational subspace its rational and real
ranks agree under the Minkowski embedding. Thus at fixed R a growing
set of n points must have short rank at least log(n)/log(1+2R).

## 5. Even one small principal split severely restricts the others

Suppose just one split principal prime P as above has absolute norm 2.
Let s_2 be the number of all absolute norm-2 prime ideals in K, including
nonprincipal ones and both P and bar(P). The element gamma has one
simple pole at bar(P), one zero at P, and absolute value one at every
archimedean embedding.

At each of the other s_2-2 primes Q of norm 2, gamma is a residue unit,
hence gamma=1 modulo Q. For every k>=0 the nonzero element

    gamma^(2^k)-1 = (gamma-1) product_{j=0}^{k-1}(gamma^(2^j)+1)

has Q-valuation at least k+1 there. Its only pole is bar(P), with
order exactly 2^k. Its absolute value at every embedding is at most 2.
Absolute norms consequently give, with all signs and denominators
explicitly retained,

    2^((s_2-2)(k+1)-2^k)
        <= |N_{K/Q}(gamma^(2^k)-1)| <= 2^(2d).

Therefore

    (s_2-2)(k+1) <= 2d+2^k  for every k>=0.                         (14)

Taking k=floor(log_2 d) (d>=1) shows s_2=O(d/log d) as d grows, with
absolute implied constant. The r_2 chosen relative split norm-2 primes
contribute two different absolute norm-2 primes each, whence

    r_2 <= s_2/2 = O(d/log d),    3^r_2 = exp(O(d/log d)).             (15)

No asymptotic prime ideal theorem, height theorem or discriminant bound
is needed. This field-side result improves (5) whenever its norm-2
rotations are actually available through principal prime generators.

For a nonzero difference w in P_(2R), integrality also gives

    sum_{i:q_i=2} e_i <= log_2 |N_{K/Q}w| <= 2d log_2(2R).           (16)

In particular if R is fixed and such a difference exists, necessarily
2R>=1. By AM--GM and (15), the product of the *actual*, untruncated
(1+e_i) over all the selected norm-2 primes is at most

    exp(O_R(d log(log d)/log d))                                    (17)

as d tends to infinity (if r_2=0 the empty product is one). To verify
the uniform estimate when r_2 is smaller, use monotonicity in r>0 of
r log(1+C d/r). This bounds the number of allocations contributed by
these particular primes; it is not an upper bound for total actual
representations when other primes or roots of unity contribute.

## 6. Remaining sparse route

The code route is now quantified at the level of the full palette and
of finite occupation, but it is not a construction at the required scale.
For (3) to help after the bounds above, a genuinely sparse family would
need an explicit sequence of fields, windows and short lifts for which
N(2R), the two mask occupancies, and nonuniform exact allocation counts
beat (8)--(17). A large orbit at a single norm, ideal allocations without
principal exact generators, a positive density of principal norm-2
primes, or an unsupported uniform lattice-volume approximation do not
provide this.

One additional exact diagnostic is available in a small-doubling regime:
if a shell W subset P_t has |W|>=w_K L, and code points Z subset P_R
are pairwise at embedding sup distance strictly greater than 2t, then
the translates z+W are disjoint, all in P_(R+t). Hence
N(R+t)>=|Z|w_K L. When t<=R and Z is large this directly limits the
ambient-count/orbit certificate. Without a separation bound, the
translates may overlap and this argument gives no general lower bound.

The source for the earlier uniform-denominator obstruction is blob
e5faf839a9d07b98f9f7ee417a4843dfc414952a in tharunekam/math-work.
The formal finite-modulus palette result does not by itself imply
a growing-field lattice-window estimate. All claims in this note
concerning CM windows are ordinary mathematical arguments.
