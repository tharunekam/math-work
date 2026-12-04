# Independent finite local review of the 4/3 degree-six cover

The certified degree-six field and its 18 independent global squareclass
generators come from ../../general/norm43_field.gp. This review checks
the local reduction of those 262,144 masks. The five bad primes leave
ten masks; the necessary original-LCM conditions at 2 and 3 leave
exactly **197633**. This is one candidate cover. It already contains a
genuine overlapping LCM point and the disjoint integral points on it
remain undetermined.

## Finite images

Let $h=27y/x$. The homogeneous field-valued polynomials $A_2(v,w)$
and $B_4(v,w)$ in the field source have even degrees 2 and 4. An
admissible twist $d$ must have $A_2/d,B_4/d$ squares at every place
on the projective direction $(v:w)=(27y:x)$. Changing representatives
multiplies these two quotients by a square and a fourth power. At each
rational prime all directions have a representative $(v:1)$ with $v$
integral or $(1:w)$ with $w$ divisible by the prime. The latter chart
includes the projective point at infinity. This also handles cancellation
of common factors of 27 and the rational denominator before normalization.

The form coefficients are algebraic integers: $\theta$ is integral,
$\sqrt{-5}$ is integral, and the displayed coefficients are polynomials
in them with integer coefficients. Thus a change of a chart parameter
by $p^j$ changes either form by an element of valuation at least $ej$
at an ideal of ramification index $e$. If the computed valuation is
below $ej$, its parity is fixed, and the leading unit has fixed
residue. At an odd prime this unit residue determines the squareclass
together with valuation parity. At 2 the initial sieve uses parity
only. In a cylinder where both factors are thereby fixed to distinct
values for an ideal, rejection is necessary. If at least one value is
fixed at every ideal, its tuple is admitted. Otherwise the cylinder
is split into all $p$ children. Admission is conservative: the
complementary factor can still impose constraints.

review_local_images.gp uses breadth-first subdivision and direct
local-power tests on normalized units. The independent recursion
matches every basis-column entry and every allowed tuple at every
bad prime. The deepest visited levels at $2,3,5,7,181$ were
$2,10,1,2,1$ respectively. The receipt gives all accepted, rejected
and subdivided counts at each depth; no outstanding branch was discarded.
An independent reflected Gray-code walk visits all $2^{18}$ distinct
masks and reproduces the successive counts.

| Prime | Allowed local images | Remaining global masks |
|---:|---:|---:|
| 2 | 1 | 131,072 |
| 3 | 5 | 2,560 |
| 5 | 2 | 640 |
| 7 | 4 | 18 |
| 181 | 5 | 10 |

The 90 good-prime rows in the original file remove no further masks.
For each true integral plane point at a good prime, if $x\not\equiv0$
its direction occurs by the direct reduction of $3F(y)=4F(x)$. If
$x\equiv0$, $y\not\equiv0$, the projective direction is infinity and
the two leading coefficients are 1. If both vanish modulo $p$, then
$F(x)/x$ and $F(y)/y$ are units congruent to 4. The equation forces
$y/x\equiv4/3$, hence $h\equiv36$, as included. These plane-lift
restrictions do not assert a test for every rational point on the
quotient without an integral plane lift.

## The dyadic precision and original LCM

Over an ideal above 2, a perturbation of a nonzero $z$ by something
of valuation $>v(z)+2e$ preserves its full squareclass. Indeed the
ratio is $1+u$ with $v(u)>2e$, and Hensel applied to $s^2-(1+u)$
at $s=1$ gives a root. At odd primes $v(u)>0$ suffices. The source
uses strict inequalities. For the direct dyadic charts the input
precision is $ej$. For the restricted coordinate $h=27t$, with
$t=y/x$ a local integer, it is $e(j+v_p(27))$. Dividing by the fixed
twist does not alter the ratio of nearby values. A ball can only be
rejected if a fully stable factor fails the square test; otherwise
unsettled cases are subdivided or conservatively retained.

review_precision.gp checks these balls independently. At unrestricted
dyadic precision it rejects the masks 66669 and 163936, each after
depth four. For the original length-five LCM, the $p$-adic defect labels
at a maximal owner offset $i=-2,-1,0,1,2$ are
$v_p((i+2)!(2-i)!)$. This follows by comparing every nonowner's valuation
with its index difference from the owner. At 2 the five labels are
$3,1,2,1,3$; a later-minus-earlier defect valuation of $+2$ forces
$x$ odd and $y\equiv2\bmod4$. At 3 the labels are $1,1,0,1,1$;
difference $-1$ forces $x$ a unit and $y\equiv0\bmod3$.
Every interval contains a multiple of 4 and a multiple of 3,
justifying the stated owner congruences.

Direct enumeration of $3F(y)=4F(x)$ modulo $2^9$ and $3^5$ under
these necessary congruences gives 128 and 33 possible values of
$t=y/x$, respectively. Testing all corresponding balls leaves masks
$32780,65650,197633$ at 2 and $0,99425,163936,197633$ at 3.
Their intersection is $197633$.

## Fourteen exact known lifts

Direct integer arithmetic enumerates the rational slopes $p/q$ in the
stated control box $|p|\le200$, $1\le q\le100$, plus infinity, for
which the homogeneous genus-two sextic is a nonnegative rational
square. There are 14. For each assigned mask, review_lifts.gp obtains
one field square root $R$. control-roots.json records all six rational
coordinates, the field basis and the field quadratic coefficients.
verify_lifts.py independently multiplies polynomials over $\mathbb Q$,
reduces by the certified monic sextic, and verifies for every control
$$
              R^2\prod_{i\in\mathrm{mask}}u_i=A_2(27p,q).
$$
The 18 global basis elements are independent modulo squares, so
existence of one such root determines the mask uniquely. In particular,
$t=18/17$ lies on mask 197633 and comes from centers $x=17,y=18$.
The interval starts are 14 and 15, and both original LCMs equal
232560. This is an overlapping control.

With PARI/GP 2.17.2 and Python 3, reproduce using

    python3 run_local_review.py --gp /path/to/gp | cmp - local-review.json
    python3 verify_lifts.py --gp /path/to/gp | cmp - control-roots.json
    python3 verify_lifts.py --receipt control-roots.json
    sha256sum -c COVER_REVIEW_SHA256SUMS

The third command is standalone and needs only the Python standard
library. The first two access the adjacent frozen general/ sources
and receipts. The local output does not rely on a rank computation.
