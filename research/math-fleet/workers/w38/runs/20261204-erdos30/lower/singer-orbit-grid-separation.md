# Consecutive Singer intervals are separated from subfield grids

Status: ordinary proof and exact finite checks. This is an orbit-specific
structural result, not the missing growing-window moment estimate.

## 1. Setup and result

Let q=s^2, with s a prime power, and let sigma be any Singer generator of
PG(2,q): its action on the v=q^2+q+1 projective points is a single cycle. Every
unit power of a fixed Singer generator is allowed, as is any projective conjugate.

Choose m distinct additive F_s-cosets in F_q, with 1<=m<=s. Let their union be S
and put

    P = F_s times S

in the affine plane. Thus |P|=mq. These are the point sets used in the
projective-incidence countermodel in `window-moment-reduction.md`.

Define

    M = s+2                              if m=1,
    M = q+(m^2-1)(s+2)                   if m>=2.

Then

    |P intersect sigma(P)| <= M.                              (1)

For every nonempty proper consecutive sigma-orbit interval I, of any length,

    |I symmetric_difference P| >= mq-M-1.                     (2)

There is also a stronger many-shift bound. If |I|=mq=L and m>=2, then

    |I intersect P|
      <= m/2 + sqrt(L(L+mM)/(m+1)).                           (3)

In particular, if m tends to infinity and m=o(s), then

    |I intersect P| = o(|P|),
    |I symmetric_difference P| = (2-o(1))|P|.

All bounds are uniform in the Singer generator and the starting point of I.
The same conclusions hold for every projective image of P. No average over
generators is taken.

A sharper positive-difference argument below also proves

    K(K-1)/2 <= m^2((N-1)(s+2) + q*ceil((N-1)/(s^2-s+1)))  (4)

for K=|P intersect I| and an orbit interval I of any length 1<=N<=v. At N=mq
this gives K=O(m^(3/2)q^(3/4)), hence K/(mq)=O(sqrt(m/s)). The corresponding
bound for a union of **arbitrary** m Baer subplanes is obtained by replacing q
in the second term by s^2+s+1; the common-line configuration is unnecessary
for that more general assertion.

## 2. A short proof of the Baer-subplane intersection bound

Here a Baer subplane means a projective image of the standard subgeometry
PG(2,F_s) inside PG(2,F_q). Two distinct such subplanes have at most s+2 common
points.

First, an ordered quadrangle (four points, no three collinear) determines its
Baer subplane uniquely. The projectivity group over F_s acts transitively on
ordered quadrangles of the standard subplane. If two projective images contain
the same ordered quadrangle, compose their defining projectivities with suitable
F_s-projectivities so that each sends the standard ordered frame to that
quadrangle. A projectivity is uniquely determined by its action on an ordered
frame, so the two images coincide.

Thus the intersection of distinct subplanes contains no quadrangle. In a
projective plane of order s, a set with no quadrangle has at most s+2 points:
if it is collinear it has at most s+1; otherwise choose a noncollinear triple
A,B,C. Every other point lies on one of the three triangle sides. Extra points
on two different sides produce a quadrangle with the opposite two triangle
vertices. Hence all extra points lie on one side, and the whole set lies in a
line together with one additional point.

For a published occurrence of the same bound, see the proof of Theorem 3.1 in
T. L. Alderson and K. E. Mellinger, *Partitions in finite geometry and related
constant composition codes*, Innovations in Incidence Geometry 8 (2008), 49-71,
https://msp.org/iig/2008/8-1/iig-v8-n1-p03-p.pdf. The argument above is included
so the precise fact needed here is explicit.

## 3. Applying the bound to the grid

Write the selected cosets as beta_i+F_s and let

    A_i = {(x,y+beta_i,1): x,y in F_s}.

The A_i are pairwise disjoint affine point sets of size q. Their projective
closures B_i are Baer subplanes, all containing the same Baer subline

    T = {(a,b,0): [a:b] in PG(1,F_s)}

of the ambient line at infinity. For distinct i,j, the whole intersection
B_i intersect B_j is exactly T.

A Singer generator fixes no nonempty proper point set. In particular it fixes
neither a Baer subplane nor an ambient line: a fixed line would contain the full
orbit of each of its points, which has v points rather than q+1.

More generally, **every nonidentity element** of a Singer group fixes no ambient
line. If sigma^d has order k, then every orbit of sigma^d on points has length k,
because sigma acts as a regular cycle. An invariant line would be a union of
those orbits, so k would divide q+1. But k also divides v=q^2+q+1 and
gcd(v,q+1)=1; hence k would be 1, a contradiction.

There is at most one pair (i,j) with sigma(B_i)=B_j. Indeed, if there were two,
their source indices and target indices would both be distinct, and taking
intersections would give sigma(T)=T. The ambient line spanned by T would then
be fixed, a contradiction.

For all the other pairs, the preceding intersection bound gives

    |sigma(A_i) intersect A_j| <= s+2.

An exceptional equal-subplane pair contributes at most q affine points. Summing
over the disjoint pieces proves (1) for m>=2. The same proof applies to every
sigma^d with d nonzero modulo v, including powers that are not themselves
generators. For m=1 no exceptional pair is possible for a generator, because it
would make the single proper subplane invariant; this gives the stated stronger
bound for one generator step. A non-generator can preserve a Baer subplane, so
the m=1 stronger bound must not be extended indiscriminately to all powers.

## 4. The small orbit boundary

A nonempty proper interval I of a cycle satisfies

    |I symmetric_difference sigma(I)| = 2.

Let d=|I symmetric_difference P|. The triangle inequality for symmetric
difference, together with bijectivity of sigma, gives

    |P symmetric_difference sigma(P)|
      <= |P symmetric_difference I|
         + |I symmetric_difference sigma(I)|
         + |sigma(I) symmetric_difference sigma(P)|
      = 2d+2.

On the other hand, the left side is 2(|P|-|P intersect sigma(P)|), which is at
least 2(mq-M). This proves (2).

For the stronger assertion, let m>=2, put L=|P|=|I|=mq, and write
K=|I intersect P|. Fix 1<=T<v. Moving an interval by h cycle steps removes at
most h points from it, so

    |I intersect sigma^h(P)| >= K-h  for 0<=h<=T.

Set w(x)=sum_(h=0)^T 1_(sigma^h(P))(x). The preceding inequality and
Cauchy-Schwarz give

    (T+1)K - T(T+1)/2
      <= sum_(x in I) w(x)
      <= sqrt(L * sum_x w(x)^2)
      <= sqrt(L * (T+1)(L+TM)).

The last step uses the pairwise intersection bound for every nonzero power:
there are T+1 diagonal terms of size L and T(T+1) ordered off-diagonal terms
of size at most M. Therefore

    K <= T/2 + sqrt(L(L+TM)/(T+1)).

Choose T=m, which is less than v. This is (3), and it implies

    K/L <= 1/(2q)
           + sqrt(1/(m+1) + mM/((m+1)L))
         = O(m^(-1/2) + sqrt(m/s)).

Both terms tend to zero if m tends to infinity and m=o(s). Finally,
|I symmetric_difference P|=2(L-K). Thus a same-size interval and the grid are
asymptotically almost disjoint, uniformly over every Singer generator. In the
regime m=q^a with 0<a<1/4, the displayed estimate gives K=O(q*sqrt(m)).

## 5. Counting exceptional differences gives a sharper general bound

Write A=s^2+s+1 and B=s^2-s+1, so v=AB. For any Baer subplane C, its stabilizer
inside the Singer group acts freely on the A points of C: no nonidentity Singer
element fixes a projective point. Consequently the stabilizer order divides A.
Its index k in the cyclic Singer group is therefore a multiple of B, in
particular k>=B.

For two Baer subplanes C,C', the exponents d with sigma^d(C)=C' form either
the empty set or a coset of this stabilizer. As residue classes modulo v, such
exponents lie in a single congruence class modulo k. There are at most
ceil((N-1)/B) such exponents among the integers 1,...,N-1. This reasoning uses
the chosen generator sigma itself, and is therefore uniform over every choice
of unit generator.

Now take Q=P intersect I, with |Q|=K, and identify the orbit interval I with
integer positions 0,...,N-1. Every ordered pair of positions with the later
point second contributes one positive difference d in {1,...,N-1}. For each
fixed d, split P into its m affine Baer pieces. Each of the m^2 piece pairs
contributes at most s+2 pairs unless sigma^d carries the full source Baer
subplane to the full target subplane. In the exceptional case at most q pairs
can occur. Sum over the differences and then over the piece pairs. The bound
on exceptional exponents gives (4). Using q as the whole exceptional
contribution, in addition to the nonexceptional bound, is a harmless overcount.

The same argument works if P is a union of m arbitrary full Baer subplanes,
even when they overlap: summing over piece pairs is still an upper bound, the
distinct-subplane intersection bound is unchanged, and an exceptional pair
contributes at most A. Thus

    K(K-1)/2
      <= m^2((N-1)(s+2) + A*ceil((N-1)/B))                 (5)

for every consecutive Singer interval of N points and every union of m Baer
subplanes. No classification of the possible stabilizers beyond their order
dividing A is assumed.

If N=mq and 1<=m<=s, then mq < (m+1)B, since
m(q-B)=m(s-1)<=s(s-1)=B-1. Thus ceil((N-1)/B)<=m+1. Both (4) and (5) yield

    K=O(m^(3/2)q^(3/4)).

In particular, an interval of mq consecutive Singer points cannot concentrate
a positive fraction of its points in any union of m Baer subplanes if
m=o(s)=o(sqrt(q)). In the rigidity range m=q^a with 0<a<1/4, the maximum
possible fraction is O(q^(a/2-1/4)). This conclusion uses the actual order of
the Singer orbit through positive integer differences; it is not a generic
projective-plane incidence assertion.

## 6. What remains unresolved

The earlier grid example explains why generic projective incidence cannot prove
the desired eighth-moment estimate. The present lemma shows that this particular
obstruction is incompatible with the small boundary of a consecutive Singer
orbit interval. It does not establish that every possible large-moment
configuration resembles a subfield grid. Such an inverse statement, or another
estimate using the consecutive-orbit structure, is still needed before this
argument yields a uniform lower-tail bound.

## 7. Exact finite reproduction

`verify_singer_orbit_grid_separation.py` constructs F_(p^2) for p=3,5,7, finds and
checks an irreducible cubic whose root has full projective order v, and labels
all projective points by that Singer cycle. For every unit exponent u modulo v,
it checks every nonzero power's Baer-piece intersections and the applicable
overlap bound, and checks every cyclic starting point for orbit intervals of
size |P| under every unit generator. It also verifies the stabilizer indices and
the coset structure of every exceptional exponent set for the indicated Baer
pieces. The many-shift estimate is verified by squaring its nonnegative sides
and comparing integers, and the sharper difference bound (4) is compared as
an integer inequality. No floating-point square roots are used. The finite
checks cover one explicitly specified Singer cycle and all of its generators;
the ordinary proof, rather than enumeration, covers arbitrary conjugate cycles
and the general full-subplane union in (5).
