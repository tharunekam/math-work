# A uniform finite search for integer slopes in the six-mark cubic chart

The target asks for six distinct positive integer inputs at which (1+ax)(1+bx)(1+cx) is square with distinct positive integers a,b,c. This note concerns the restricted construction where the six points admit a common signed ordinate interpolant of degree three. The preceding root derivation and computations established its normalization and a cutoff conditional on one specified slope. The new bound below allows all three integer slopes to vary. There is no exhaustive claim about all possible sextuples of marks.

## Eliminating the interpolation parameter

Write the six positive marks as x_1<...<x_6=t and put G(X)=∏(X−x_i). Let e_i be their elementary symmetric functions. Normalize R(X)=X³+uX²+hX+V by requiring the degree of R²−G to be at most 3. This gives u=−e_1/2 and h=(4e_2−e_1²)/8. Set D=V²−e_6. In this chart D>0 and

(R²−G)/D=1+A X+B X²+C X³=(1+aX)(1+bX)(1+cX).

Let q=e_3+2uh, r=h²−e_4, s=e_5. Coefficient comparison gives
D(A,B,C)=(2hV+s, 2uV+r, 2V+q).
Consequently the following linear relation is independent of V and D.

* l1=u q−r
* l2=s−h q
* l3=h r−u s
* l1 A+l2 B+l3 C=0

Assume a<b<c, so a is the smallest slope. Then B/C=1/a+1/b+1/c≤3/a and A/C≤3/a². If l3≠0, the largest possible a is bounded above by the positive root of |l3|a²−3|l2|a−3|l1|=0. If l3=0 and l2≠0, then B≥aA since B−aA=bc−a²≥0. Hence a≤|l1|/|l2|. If only l1 is nonzero the equation would force A=0. If all three vanish, r=uq and therefore B=uC<0. These alternatives give a finite search over a for every fixed sextuple. A same-sign nonzero coefficient vector also immediately excludes positive A,B,C.

For each candidate a, evaluating G at −1/a gives P=∏(1+a x_i) a rational square and
V=1/a³−u/a²+h/a±√P/a³.
For integer marks P is an integer and its square root must be integral. D also must be a rational square. Indeed, at a mark one has R(x_i)=±√D times its integer ordinate, and all ordinates are nonzero. For the two resulting values of V, direct coefficient comparison recovers A,B,C. Exact quadratic factoring then decides whether b,c are distinct positive integers exceeding a. The final check evaluates all six products in the original equation.

## Uniform sixth-mark bound

Fix the first five distinct positive integer marks and put S=x_1+...+x_5. Every eligible sixth mark satisfies t<max(8S,128), regardless of the slopes. To prove this, suppose t≥8S and use E_j for the elementary functions of the first five marks. From E_j≤S^j/j! and e_j=E_j+tE_{j−1} we obtain the following explicit comparisons.

* |u|=(S+t)/2≤9t/16.
* 8h=−t²+2St+4E_2−S² gives t²/11<−h≤t²/7. In detail, −h≥47t²/512 and −h≤65t²/512.
* 0<q=E_3+tE_2+2uh<t³/5, since its upper coefficient is at most 1/(6·8³)+1/(2·8²)+9/56.
* t⁴/128<r≤t⁴/49, since its lower coefficient exceeds 1/121−1/(24·8⁴)−1/(6·8³).
* 0<s≤t⁵[1/(120·8⁵)+1/(24·8⁴)]<t⁵/90000.

These show |l3|>t⁶/1600 by subtracting |u|s from |h|r. They also show |l2|<t⁵/32 and |l1|<t⁴/7. Distinct positive integer slopes give B/C≤1+1/2+1/3<2 and A/C≤1/2+1/3+1/6=1. Hence the plane equation requires t⁶/1600<t⁵/16+t⁴/7. At t≥128 the right side divided by t⁶ is at most 1/(16·128)+1/(7·128²)<1/1600, a contradiction.

## Independent positive calibration

For the genuine integer coefficients (a,b,c)=(1,4,34), the lines L1=42X−12 and L2=42X−57 give these six distinct positive rational inputs and signed ordinates.

| Input | Signed ordinate | Line |
|---|---|---|
| 11 | 450 | L1 |
| 1/2 | 9 | L1 |
| 13/68 | −135/34 | L1 |
| 7/2 | 90 | L2 |
| 29/4 | 495/2 | L2 |
| 16/17 | −297/17 | L2 |

Let F=(1+X)(1+4X)(1+34X). The identity
(F−L1L2)²−(F−L1²)(F−L2²)=(L1−L2)²F
gives R=(F−L1L2)/136 and D=(45/136)². The exact verifier checks every polynomial coefficient, every signed ordinate, and all three square-root branches. The ordinates calibrate the rational chart. Only one of the six marks is an integer in the displayed coordinates.

All four choices of branch pole also fail the necessary spacing condition for rebasing these specific marks. After fixing a pole, every real projective transformation using that pole is affine in z=x or z=1/(x−pole). A further affine transformation z=O+H x' giving positive integer marks and positive integer slopes requires all marks to lie strictly beyond all three finite roots on one side. Also |H| divides every difference of the six rational marks in integer ratio, while the root distances from the new origin are |H|/a_i. Their span is strictly smaller than |H|. Thus the rational gcd of the mark differences must exceed the finite-root span. For the two charts passing ordering, these numbers are 3/68 versus 33/34 and 17/49500 versus 68/15. The verifier records all four.

## Coverage

The initial exact scan covers every ordered-choice-of-five combination with 1≤x_1<...<x_5≤10, every compatible sixth integer mark above x_5, and all positive distinct integer slopes in this cubic chart. The primary bounds make this domain finite. All 52,886 eligible sextuples and 175,835 candidate smallest slopes were checked with no skips. Five V branches satisfied the positive square-D test. No full positive split passed. This is a bounded first-five result, separate from the conditional formulae for unrestricted first-five data.
