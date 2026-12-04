# Erdos30: varying the odd modulus and accounting for side-pair reuse

Date: 2026-12-04. Research lane: upstream_cleanup, supporting w38.

**Status:** Ordinary proofs and exact finite tests. These are necessary constraints
on Sidon rulers, not a proof or disproof of the Erdos30 asymptotic target.
No historical novelty, Lean checking, or upstream acceptance is claimed here.

## 1. Any odd modulus above the span

Let A={0=a_0<...<a_(k-1)=D} be an integer Sidon set, k>=2. Let S be its
positive difference set, so |S|=k(k-1)/2. Fix any odd integer M>D and put
m=(M-1)/2. Define antipodal doubled and missing classes

    C_M={c in [1,m]: c and M-c both belong to S},
    H_M={h in [1,m]: neither h nor M-h belongs to S},
    r_M=|C_M|.

Writing M0=k(k-1)+1 and s=(M-M0)/2, counting gives

    |H_M|-|C_M|=s.                                    (1)

The integer s may be negative. For M=M0+2s with s>=0, there are s more
missing classes than doubled classes.

All earlier carry arguments use only the integer Sidon property, oddness,
and D<M. Thus they remain valid at this M:

- pair-sum carries P->Q satisfy sum(Q)-sum(P)=M;
- their endpoints have three or four distinct marks;
- every mark of P is smaller than every mark of Q;
- each class of C_M is either a singleton carry class or is paired with one
  other doubled class in a four-mark carry;
- r_M=2*q4_M+q3_M;
- an unordered side pair can belong to at most one carry at this fixed M.

The last assertion follows because its unique pair sum can partner only
with its sum plus or minus M. Both signs cannot occur: all pair sums are in
[0,2D], of width strictly less than 2M.

## 2. Partial concentration: a quartic profile inequality

Fix an integer w>=1 with 2w-1<=m. Define

    T_M(w)=C_M intersect {m-w+1,...,m},
    h_M(w)=|T_M(w)|,
    O(w)={1,3,...,2w-1},
    z_M(w)=|H_M intersect O(w)|.

Call a carry good if every one of its doubled classes belongs to T_M(w).
Let G_M(w) be the number of good carries. Then

    G_M(w) >= max(0, h_M(w)-floor(r_M/2)),             (2)
    G_M(w) <= |S intersect O(w)|,                     (3)
    z_M(w)+h_M(w) <= w+floor(r_M/2).                  (4)

No assumption that O(w) is disjoint from C_M is needed for these assertions.
A missing class, by definition, cannot contain a represented odd side
difference. The constraint 2w-1<=m ensures all counted odd integers are the
chosen antipodal representatives.

### Proof of (2)

The r_M doubled classes are partitioned into singleton carries and paired
classes from four-mark carries. At most r_M-h_M(w) pairs can have one class
in T_M(w) and one outside. The remaining tail classes are covered by good
carries, each covering at most two classes. Therefore

    h_M(w) <= 2*G_M(w)+(r_M-h_M(w)).

Taking the integer ceiling gives (2).

### Proof of (3), including injectivity

A good three-mark carry has complementary cross differences c and M-c with
c>=m-w+1. The difference between its two nondoubled marks is M-2c, an odd
positive integer at most 2w-1.

For a good four-mark carry, write its sorted endpoints x1<x2<y1<y2 and let

    alpha=x2-x1, beta=y1-x2, gamma=y2-y1.

The carry equation is M=alpha+2*beta+gamma. Its smaller doubled class is
beta, so goodness gives beta>=m-w+1. Hence

    alpha+gamma=M-2*beta <= 2w-1.

Exactly one of alpha,gamma is odd. Select that odd side pair.

Different good carries at the same M select different odd side differences.
Equal differences would identify their unordered endpoint pairs by the
integer Sidon property. A fixed side pair belongs to at most one carry at
fixed M, as established in Section 1. This is the required injectivity.

There are w odd integers in O(w). Since at least G_M(w) of them belong to S,
z_M(w)<=w-G_M(w). Combining this with (2) yields (4).

Dropping integer rounding gives

    2*z_M(w)+2*h_M(w) <= 2*w+r_M.                      (5)

If L_d is the indicator that d belongs to S, then
C_c=L_c*L_(M-c) and H_c=(1-L_c)*(1-L_(M-c)).
Accordingly (5) is a concrete quartic constraint in the Boolean mark
variables. Its quartic terms do not cancel in general, unlike the
positional-variance identity.

## 3. Summing over moduli without false global injectivity

Fix w. Let J be any finite family of odd M>D for which 2w-1<=(M-1)/2.
Let

    U_w = {u in S: u is odd and u<=2w-1},
    E(t) = #{v in S: v is even and v<=t}.

Then

    sum_{M in J} G_M(w)
      <= (k-2)*|U_w| + sum_{u in U_w} E(2w-1-u)
      <= (k-2)*w + w*(w-1)/2.                        (6)

Consequently,

    sum_{M in J} max(0,h_M(w)-floor(r_M/2))
      <= (k-2)*|U_w| + sum_{u in U_w} E(2w-1-u).     (7)

Only M<=2D can have carries, so one may take every admissible odd M>D.

### Proof and the exact reuse accounting

At each M choose the unique odd side pair P of each good carry, as in
Section 2. Let its length be u. Its other side Q is either:

- a double {a,a}, where a is one of at most k-2 marks outside P; or
- the unique unordered pair with an even positive difference v<=2w-1-u.

For a fixed P,Q, the only possible modulus is

    M=|sum(P)-sum(Q)|.

Thus the same pair of side pairs cannot be counted at two different moduli.
For a fixed u, the Sidon property supplies at most one odd side pair P and
at most one even side pair for each possible v. This gives the first bound
in (6). For u=2j-1, there are at most w-j possible positive even differences
v<=2w-1-u. Summing j=1,...,w gives the second bound.

A fixed odd side pair P is allowed to recur at different moduli with
different partners Q. For example the Sidon ruler

    A={0,1,4,10,18,25}, D=25, M0=31

has both carries

    {0,1}->{18,18} at M=35,
    {0,1}->{25,25} at M=49.

Both are good with w=1 and use the same odd difference 1. Thus the false
bound sum_M G_M<=|U_w| already fails on this six-mark example. Formula (6)
accounts for the reuse explicitly.

## 4. General-modulus positional identity

For completeness, put u_i=a_i-i*M/k, V=sum_i(u_i-mean(u))^2, and

    Q_M=sum_{h in H_M} h*(M-h) - sum_{c in C_M} c*(M-c).

The exact general identity is

    k*V = M*[M*(k^2-M-1)+1]/12 + Q_M.                 (8)

To derive it, the sum of squared directed cyclic differences is

    M*(M-1)*(2M-1)/6
    + M^2*(|C_M|-|H_M|) + 2*Q_M

from its residue profile. From ordered marks it is

    2*k*V + M^2*(k-1)*(2*k-1)/6.

Use (1) and simplify. At M=M0, (8) reduces to
k*V=(k-1)^3*M/12+Q_M. The extra count term must not be omitted when the
modulus changes. The same degree-two cancellation limitation applies.

## 5. What remains missing for a diameter bound

Equations (4) and (7) provide genuine restrictions on profile concentration,
but no g-dependent lower bound for their left sides has been proved here.
If doubled classes are spread across more than twice the relevant tail,
h_M(w)<=floor(r_M/2) and the summand in (7) vanishes.

There is also a direct obstacle in the perfect-difference-set case at M0.
If g=M0-D>0, all positive differences 1,...,g-1 are represented. At every
other M>D these same short differences are still represented. Therefore
for 2w-1<g the missing-odd count z_M(w) is zero, and (4) by itself gives only
a vacuous upper bound on h_M(w). The new injective side count forces
represented short differences, which that large-gap situation already has.

The summed inequality controls how often short side pairs can be used;
it does not yet force enough use to contradict a large g. A successful
continuation must establish that lower demand from actual shared
four-point supports or another global constraint. Neither finite
enumeration nor the all-modulus reformulation supplies it here.

## 6. Finite exact verification

moduli_verifier.py checks every translated integer Sidon ruler in the
ranges k=3,D<=6; k=4,D<=12; k=5,D<=20; k=6,D<=30. For each it checks all odd
D<M<=2D+1 and every admissible w, including:

- the count imbalance (1), carry partition, and fixed-M odd-side injectivity;
- the general variance identity in cleared-denominator integer form;
- (2)--(5), including the stronger full-concentration inequality;
- the cross-modulus capacity (6)--(7), with the same odd side permitted to recur;
- the explicit two-modulus reuse example.

The prior all-modulus pass checked 14552 rulers, 205310 moduli,
2158372 partial-tail inequalities, and 1352170 full-concentration instances.
The accompanying receipt records the expanded pass including summed bounds.
All computations use exact integers and finite sets.
