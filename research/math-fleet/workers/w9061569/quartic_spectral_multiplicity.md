# Full regular quartic exclusion by bulk/outlier multiplicities (G25)

## Theorem

For all sufficiently large integers d, a simple d-regular C4-free
graph at either nearest-square order

    N=d^2+floor(d/2)+eta, eta in {0,1},

has at least SIX distinct adjacency eigenvalues, with no hypothesis
on triangle density or leave components. The previous triangle-free
and five-percent results are preserved as finite theorems. The
present full-density result is asymptotic (no explicit universal
degree threshold for the entire theorem). This is still only a
spectrally restricted graph family, not an unrestricted Ramsey proof.

A new finite precursor holds for d>=10^8: if a regular nearest-band
graph has a monic integral nonprincipal quartic and has a triangle,
then EVERY vertex has at least d-14 sqrt(d) incident triangle edges.
If the graph has at most five distinct eigenvalues, its triangle
degrees are also uniform by quartic_even_branch.md.

## General slope and saturation

Use A,L,F,T,P,s,l,q_v,q,H_v,H as in quartic_even_branch.md. In
particular l=d+s, s=N-1-d^2, and H_v=(AL^2)_vv=(LAL)_vv is the
twice-edge count of the original graph induced on N_L(v).
Thus 0<=H_v<=2d sqrt(d) for d>=10^8.

Write the monic integral nonprincipal quartic as
f=W^2+a X W+b W+c X+e, W=X^2+X-(d-1). Its exact equation
F^2-aAF-bF+cA+eI=hJ is derived in the earlier quartic notes.
Put

    k=a+2, B=b+a+1, mu=h-a-1, t=mu-(b+c),
    D=-(a+1)(d-1)-e.

Rewriting with L gives

    L^2=k AL+B L+(t-mu)A+mu J+D I.                (1)

All coefficients are integers. The diagonal gives
D=l-mu-k(d-q_v) for every v, hence either k=0 or q_v=q is uniform.
The average formula D=l-mu-k(d-q) always holds.

For every original edge uv, (AL)_uv=0: each other neighbor z of u
has common original neighbor u with v. Consequently L^2 on original
triangle edges equals t and on original nontriangle edges equals
t+B. If there is a triangle, t>=0. Also

    H_v=d t+(d-q_v)B.

Let O be ordered pairs outside diagonal,A,L. Its size is
N(d^2-d-q). For O put X=(AL)_uv, Y=(L^2)_uv, xbar,ybar their means.
Both X,Y are nonnegative integers, and Y=mu+kX by (1).
The diagonal of AL is d-q_v, its sum on the L support is N H,
and on the A support it vanishes. Summing gives

    xbar=(d l-d+q-H)/(d^2-d-q),
    0<=ybar<=l^2/(d^2-d-q).

For d>=10^8, the bounds l in [1.4999d,1.5d], H<=d^2/5000,
and 0<=q<=d imply

    1.49<=xbar<=1.51, 0<=ybar<=2.251.

Some X<=1 and some X>=2 because X is integral and its mean lies
strictly between 1 and 2. For k>=0, nonnegative Y at the former
pair gives mu+k>=0; for k<=0 the latter gives mu+2k>=0.
Thus ybar>=.49|k|. It follows that |k|<=4. The lattice condition

    mu+1.5 k <= ybar+.04 <=2.291 <2.5

implies 2mu+3k<=4, since the left side is an integer.
Also |mu|<=9, from mu=ybar-k xbar and |k|<=4.

The row and edge ledgers from (1) are

    l^2=B l+mu(N-d-1)+d t+l+k(d l-d+q),
    (s+q)B=l^2-l-H-mu(N-d-1)-k(d l-d+q).           (2)

Here the second follows by eliminating d t with H=d t+(d-q)B.
The last two subtracted terms satisfy

    Z=mu(N-d-1)+k(d l-d+q)
      =(mu+1.5k)d^2+mu(s-d)+k[d(s-d/2)-d+q]
      <=2d^2+19d,

because 0<=s<=d/2, s>=d/2-1.5, |mu|<=9 and |k|<=4.
Thus

    (s+q)B >= (1.4999^2-2-.0002)d^2-20.5d
             > .2475d^2,
    s+q<=1.5d, hence B>=.165d>=d/7.

The pointwise ledger, t>=0, and H_v<=2d sqrt(d) give

    d-q_v<=14 sqrt(d), 0<=t<=2 sqrt(d).             (3)

This general slope argument greatly strengthens the earlier
zero-slope/zero-intercept signed affine argument: it works for all
triangle densities and arbitrary integral quartic coefficients.
It uses only the nonnegative leave products AL and L^2.

## Asymptotic spectral separation

Suppose, for contradiction, there are counterexamples to the theorem
for unbounded d. By the earlier triangle-free quartic theorem,
we may assume they contain triangles. The graph is connected as
shown in quartic_even_branch.md. Choose the monic nonprincipal
squarefree polynomial, padding by powers of X to degree four.
Its coefficients are integers (complete irreducible factors of the
integral characteristic polynomial, excluding X-d). This choice
makes f(0)=0 if there are fewer than four nonprincipal distinct
eigenvalues.

After passing to a subsequence, fix the integers k,mu and the
band parameter x=d/2-s in {0,1/2,1,3/2}.
By (3), q/d -> 1, and equation (2) implies

    B/d -> c0=(9/4-mu-3k/2)/(3/2)>0.

Put z=mu+3k/2. The mean constraints give z>=|k|/2 and z<=2;
z is an integer for even k, half an odd integer for odd k.
Therefore the possibilities for c0 are

    k=0:        c0 in {3/2,5/6,1/6},
    |k|=1:      c0 in {7/6,1/2},
    |k|=2:      c0 in {5/6,1/6},
    |k|=3:      c0=1/2,
    |k|=4:      c0=1/6.

For any nonprincipal eigenvalue lambda of A, let
w=d-1-lambda^2 be its eigenvalue in L. We have |lambda|<=sqrt(2.5d)
from A^2=(d-1)I+J-L and ||L||<=l. From (1),

    w(w-B-k lambda)=D+(t-mu)lambda=O(d).           (4)

Because B/d->c0>0, uniformly every nonprincipal eigenvalue is
either bulk (w=O(1)) or outlier (w=B+k lambda+O(1)=c0 d+o(d)).
Indeed the two factors on the left of (4) differ in magnitude
by B+k lambda of order d, so one factor has magnitude O(d) from
below, and the other O(1) from above.

Let M count outlier multiplicity. Since tr(L^2)=N l and the
principal contribution l^2 and bulk contribution O(N) are O(d^2),

    M=(3/(2c0^2)+o(1)) d.                          (5)

In particular outliers exist and c0<=1, since w<=d-1. The list
has no c0=1, so c0<1. Trace A=0 and M=O(d) require both bulk
signs, with each sign having multiplicity (1/2+o(1))N.

The exact scalar f can also be written as
w^2-k lambda w-B w-(t-mu)lambda-D with w=d-1-lambda^2;
this follows by expanding W=lambda-w. Hence the monic normalized
quartics d^-2 f(sqrt(d) X) converge coefficientwise to

    (1-X^2)(1-c0-X^2).

This polynomial has four distinct simple real roots
+/-1 and +/-sqrt(1-c0). Small disjoint intervals about them
have opposite endpoint signs; the same holds for the normalized
quartics for all large d, so each interval contains exactly one
root (degree four). Also f(0) cannot vanish for large d, because
the limit at zero is 1-c0>0. Our padding choice therefore implies
all four roots are actual distinct nonprincipal eigenvalues.
There are exactly two bulk roots, one of each sign, and two
outlier roots.

The two bulk roots have multiplicities of order N whereas the
outlier roots have multiplicities O(d). Conjugate roots of any
rational irreducible characteristic-polynomial factor have equal
multiplicity. Thus the product of the two bulk linear factors is
a complete monic integral polynomial of degree two. Their sum is
O(1/sqrt(d)) (both squares are d+O(1), opposite signs), so the
integral sum is exactly zero for large d. Hence their common L
eigenvalue w=theta is an integer of bounded magnitude.

Subtract (4) for the two opposite bulk roots. This gives
t-mu=-k theta, and the remaining bulk equation is
theta^2-B theta-D=0. Since D/d->3/2, passing to a subsequence
with constant theta yields theta=-(3/2)/c0. Therefore c0=5/6 is
impossible (theta=-9/5 is not integral); the surviving theta
values are -r with r=3 or 9. We have exact identities

    t=mu+k r,   r^2+r B=l-mu-k(d-q).               (6)

For k=0 the only surviving parameters are mu=2,r=9,t=2.
Then (1) is strongly regular and the exact row/eigenvalue
identities give 8l^2+74l=18(N-1), contradicted by the band gap
(102-24x)d+8x^2-56x >=66d-84>0, as in the finite even-branch
proof. This also independently handles k=0 in the asymptotic proof.

## Exact remaining parameter table

Now k!=0, so q_v=q is a uniform even integer and delta=d-q
is a nonnegative integer. The relation t=mu+k r>=0 leaves
only the following (k,mu,r):

    (1,0,3), (3,-3,3), (-1,3,3), (2,-1,9), (4,-4,9).

The first three correspond to c0=1/2, the last two to c0=1/6.
Eliminating B from (6) and the row identity in (2) gives

    k delta(l+r) =
      r mu(N-1)+r k d(l+r)-(mu+r(r-1))l-(r-1)l^2.

Using l=3d/2-x, N-1=d^2+d/2-x, and the limiting relation
4r mu+6r k=9(r-1), this simplifies EXACTLY to

    k delta(3d/2+r-x) = d A0+C,
    A0=(r-3)mu/2+r k(r-x)-3r(r-1)/2+3(r-1)x,
    C=(r-1)x(r-mu-x).                              (7)

Thus delta converges to D0=A0/(3k/2). It is integral, so if D0
is not integral no such sequence exists. If D0 is integral then
delta=D0 eventually, and (7) requires C-k D0(r-x)=0 exactly.
The complete table (columns x=0,1/2,1,3/2) is:

    k,mu,r       D0 values           residual C-k D0(r-x)
    1,0,3        0,1,2,3             0,0,0,0
    3,-3,3       4,11/3,10/3,3       -36,-22,-10,0
    -1,3,3       12,9,6,3            36,22,10,0
    2,-1,9       17,18,19,20         -306,-268,-232,-198
    4,-4,9       34,33,32,31         -1224,-1072,-928,-792

Hence only six rows survive: four for k=1, and x=3/2 only
for k=3 or k=-1. All have r=3.

## Six impossible multiplicities

Equation (4) factors EXACTLY as

    (w+r)(w-B-r-k lambda)=0

by (6). Thus the bulk roots square to U=d-1+r, while the outlier
roots satisfy lambda^2+k lambda-v=0 with v=d-1-B-r.
Let M be the total outlier multiplicity, and Y the sum of outlier
eigenvalues with multiplicity. Put D1=U-v. Trace A=0 gives bulk
sum -d-Y. Using tr(A^2)=Nd and tr(A^3)=Nq,

    D1 M+kY=C0=d^2+(r-1)N-U,
    (k^2-D1)Y-k v M=C1=Nq-d^3+Ud.

Eliminating Y yields

    (D1^2-k^2 U)M = k C1-(k^2-D1)C0.             (8)

For the six surviving rows, substitute the exact N,delta,B
from (6)-(7) and use U=d+2. The resulting table is

    k, x     delta  v           M=integer part + remainder/denominator
    1, 0     0      d/2-1       6d-18 - 12(d-42)/(d^2+8d+28)
    1, 1/2   1      d/2-1/2     6d-16 + 264/(d^2+6d+17)
    1, 1     2      d/2         6d-14 + 8(d+13)/(d^2+4d+8)
    1, 3/2   3      d/2+1/2     6d-12 + 12/(d+1)
    3, 3/2   3      d/2+3/2     6d+84 + 468(7d+13)/(d^2-34d-71)
   -1, 3/2   3      d/2-1/2     6d-12 - 36(d-5)/(d^2+6d+17)

These are exact rational identities, not approximations. Each
nonzero remainder ratio is strictly between -1 and 1 for
d>=10000. Therefore M cannot be an integer in ANY of the six
remaining cases, regardless of whether individual eigenvalues
are rational or irrational. This is a contradiction to the assumed
unbounded sequence.

The theorem follows for both nearest-square bands.

## Verification and limitations

The new proof uses graph-specific nonnegative product counts,
irreducible-factor multiplicity separation, and integral spectral
moments. The main graph/spectral extraction and asymptotic root
separation remain mathematical; the separate module
QuarticSpectralMultiplicity.lean formalizes the scalar slope,
row elimination, exact residual and six outlier-moment identities
and their integer remainder contradictions. Kernel acceptance
requires the actual pinned compiler receipt.

We do not claim an explicit numerical threshold for the full
six-eigenvalue theorem, although the saturation precursor is
finite at d>=10^8 and the final integer-gap rows work at d>=10000.
Irregular positive-density witnesses, all witnesses with at
least six distinct eigenvalues, and all fixed offsets beyond
the nearest band remain open. No universal forbidden orders
for each c are obtained; no canonical prize proof or submission
is claimed. Earlier W103 dependency and all existing credits
are preserved.
