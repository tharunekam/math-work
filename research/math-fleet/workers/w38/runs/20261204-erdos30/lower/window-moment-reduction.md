# Growing sparse Singer arcs: an exact moment reduction and an incidence barrier

Status: ordinary mathematical arguments, with exact finite checks of the projective
countermodel. No new higher-moment estimate for Singer intervals is asserted.
The uniform repair criterion and the lower half of Erdos 30 remain open.

## 1. A long sparse arc supplies many bad shorter windows

Let D be a subset of the cyclic group Z/vZ with n elements. For an integer
1 <= L <= v define

    Z(t,L) = |D intersect {t,t+1,...,t+L-1}|,
    mu = nL/v.

Let 1 <= L <= H <= v. Suppose one cyclic arc of H residues contains at most r
marks of D. It contains H-L+1 distinct cyclic subwindows of length L, each with
at most r marks. Therefore, for every integer s >= 1 and mu >= r,

    (H-L+1)(mu-r)^(2s)
        <= sum_(t mod v) |Z(t,L)-mu|^(2s).                    (1)

Proof: take all starting points from the first through the (H-L+1)-st residue of
the long arc. These starts are distinct because H-L+1 <= v. Each associated
summand is at least (mu-r)^(2s), and all other summands are nonnegative. No
independence, equidistribution, or character-sum assumption enters this argument.

This is stronger than treating a long sparse arc as just one exceptional window.
The many bad shifts are available because the comparison uses a strictly shorter
window. They should not be inferred for a window whose length is kept equal to H.

## 2. Application in the rigidity range

For a Singer parent put n=q+1 and v=q^2+q+1. The reviewed rigidity and repair-budget
reduction supplies, if that budget holds at r=floor(q^a), a complementary arc
containing at most r marks with

    H >= (2-o(1))qr,

provided 0 < eta < a < 1/4. This invokes the separate, stated rigidity hypotheses;
it is not a new proof of them.

Fix 1 < theta < 2 and put L=floor(theta*q*r). Then

    mu = (theta+o(1))r,
    H-L+1 >= (2-theta-o(1))qr.

Suppose one could prove the following centered moment bound for some fixed s:

    (1/v) sum_t |Z_u(t,L)-mu|^(2s) <= C_s r^s,              (2)

where Z_u is the count for uD, the constant C_s is independent of q and u, and
the estimate holds for **every** unit u modulo v at these growing lengths.
Equations (1) and (2) imply

    r^(s+1) = O_s(q).                                      (3)

Consequently (2) excludes the required arcs whenever a(s+1) > 1. In particular:

| Growth exponent a | A sufficient fixed moment order |
| --- | ---: |
| Any fixed 1/5 < a < 1/4 | 8 |
| a = 1/5 | 10 |
| a = 1/8 | 16 |
| a = 1/10 | 20 |

The inequalities are strict: s must satisfy a(s+1)>1. The eighth moment is the
first even moment order that can overlap the present rigidity range. A sixth
moment would require a>1/4 and hence would not suffice here.

If the moment estimate is available only after averaging over both units and
translations, a single bad unit contributes only 1/phi(v) of the average. The same
proof then yields r^(s+1)=O_s(q*phi(v)). The simple sufficient condition becomes
a(s+1)>3, since phi(v)<=v=O(q^2). One must not silently turn an averaged estimate
into a uniform one.

The parameter L/q is of order r and tends to infinity. Fixed-window statements
with L/q held constant do not give (2). Nor do qualitative factorial-moment
asymptotics automatically give a centered moment bound: the leading terms cancel
when a centered power is expanded, so the errors must be controlled at the
smaller r^s scale.

## 3. What the exact second moment already proves

For every perfect difference set with Singer parameters, independently of its
particular construction and uniformly over all affine copies,

    sum_t Z(t,L) = nL,
    sum_t Z(t,L)(Z(t,L)-1) = L(L-1).

The first identity counts incidences. For the second, each ordered pair of
distinct offsets in the L-window has exactly one translating pair of distinct
marks, by perfect differences. Hence

    (1/v) sum_t (Z(t,L)-mu)^2 = qL(v-L)/v^2.                (4)

Combining (1) at s=1 with (4) gives the unconditional finite inequality

    (H-L+1)((q+1)L/v-r)^2 <= qL(v-L)/v,

whenever (q+1)L/v >= r. For H >= (2-o(1))qr, r=o(q), and
L=floor(theta*q*r), it follows that

    r^2 <= (theta/((2-theta)(theta-1)^2)+o(1))q.

Choosing theta=3/2 gives r^2<=(12+o(1))q. The best fixed theta in (1,2) is the
golden ratio phi=(1+sqrt(5))/2, giving r^2<=(phi^5+o(1))q.
Thus half-density arcs of this form are impossible when r/sqrt(q) tends to
infinity. This removes the logarithm from the earlier elementary Fourier
obstruction, but its range is still disjoint from r=o(q^(1/4)/log(q)). It does
not by itself contradict the repair criterion in the rigidity range.

## 4. Projective incidence alone does not provide the missing moments

Let q=s^2 be a square prime power and view F_s as the subfield of F_q. Choose m
distinct additive F_s-cosets in F_q, and let S be their union. In the affine part
of PG(2,q), form the point set

    P = F_s times S,       |P|=mq.

Assume 1 <= m <= s. Count its intersections with every projective line:

* For each slope a outside F_s, every affine line y=ax+b has exactly m points of
  P. Indeed, the map x -> ax modulo F_s is a bijection from F_s onto F_q/F_s,
  so exactly m choices of x land in the selected cosets. There are q(q-s) such
  lines.
* For slopes a in F_s, a line has s points precisely when b belongs to S, and
  otherwise has none. This supplies mq lines of size s and s(q-ms) empty lines.
* The s vertical lines with x in F_s have ms points each. The other q-s vertical
  lines are empty.
* The line at infinity is empty.

If equal intersection sizes occur in this list, their multiplicities are added.
The empty-line count is

    s(q-ms)+(q-s)+1 >= q(s-m).

For m=o(s) this is asymptotic to q^(3/2), in particular much larger than qr if
m is comparable to r=o(s). Thus even a large collection of deficient lines can
coexist with the standard projective-plane incidence identities. These point
sets are not asserted to be consecutive Singer-orbit intervals.

Every point set of size L in PG(2,q), including P, has the same first two line
intersection moments as (4): each point lies on q+1 lines and each pair lies on
one line. Their variance therefore gives no distinction. Their higher moments
can be much larger than the missing Singer-window estimate would allow.

To see this quantitatively, put L=mq and mu=(q+1)L/v=m(1-1/v). If m<=s/2, then
s-mu>=s/2. The mq lines meeting P in s points alone give, for every integer
j>=1,

    (1/v) sum_lines | |P intersect line| - mu |^(2j)
      >= (mq/v)(s-mu)^(2j)
      >= m*q^(j-1) / 2^(2j+1),                            (5)

where v<=2q^2 was used. For j=2 this is at least mq/32. Relative to a putative
O(m^2) fourth-moment bound, the ratio is at least q/(32m), which is unbounded.

Therefore a proof of (2) must use substantive structure of the consecutive
Singer orbit, beyond the general axioms and incidence counts of a projective
plane. Formula (5) is an obstruction to a proposed proof method, not a
counterexample to a Singer-window estimate.

## 5. Exact finite reproduction

`verify_projective_moment_barrier.py` constructs F_(p^2) exactly for p=3,5,7,
using a nonsquare d and the basis 1,alpha with alpha^2=d. It enumerates every
projective line for all m from 1 through floor(p/2), and checks the full histogram
above, both exact incidence moments, the central variance, and the fourth-moment
lower bound. All arithmetic and all reported moments use integers or rational
numbers. Its stdout and receipt are separate files; no floating-point experiment
is used as evidence for any statement here.
