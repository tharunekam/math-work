# Exact root solutions on centered index lines

Write Tₙ=n(n+1)/2. For reduced odd integers 0<u<v≤100, consider the honest simultaneous-triangular condition D(Tₙ)=Tⱼ on the line v(2j+1)=u(2n+1). These are restrictions on actual solutions to A087597, independent of the registered H2 construction. There are 1,003 such lines. For 960 of them the exact list of all nonnegative index pairs is obtained with no upper bound on n or j.

| Centred ratio u/v | All (n,j) on the indicated line |
|---|---|
| 1/3 | (1,0), (4,1) |
| 1/7 | (3,0) |
| 3/13 | (6,1) |
| 7/15 | (7,3) |
| 5/17 | (8,2) |
| 3/19 | (9,1) |
| 1/21 | (10,0) |
| 1/23 | (11,0) |
| 3/25 | (12,1) |
| 11/29 | (14,5) |
| 23/37 | (18,11) |
| 9/49 | (122,22) |
| 13/61 | (30,6) |
| 11/67 | (33,5) |
| 1/73 | (36,0) |

The other 945 resolved lines have no solutions. The 43 cyclic lines are identified separately in centered_lines.txt; the table makes no claim of completeness on those lines. A ratio with exactly one even term cannot be a proportion between the odd centered indices at all.

## Exact finite-word criterion

For u,v odd and coprime, put P=u², Q=v². Every positive solution on the line has m=Tₙ>0 and

    K(m)=QD(m)−Pm=(P−Q)/8.

Conversely, if a positive word m attains this target and (8m+1)/v² is the square of an odd integer w, then n=(vw−1)/2, j=(uw−1)/2 give the exact two triangular indices. Every solution on the line occurs this way, because v divides 2n+1 and u divides 2j+1. The target K is integral since odd squares are 1 modulo 8.

The transition for the next digit a from (b,K) is (a,10K+Q|b−a|−Pa). A state with K>P cannot subsequently return to [−Q,P], since its child has K'≥10K−9P>P. A state with K<−Q similarly has K'≤10K+9Q<−Q. The final K belongs to that interval. Thus the full language of actual finite words is captured by staying inside [−Q,P], starting at positive first digits b with K=−Pb and accepting every state with K=(P−Q)/8.

Trim vertices unreachable from the initial digits or unable to reach acceptance. For 885 lines nothing remains. For 75 lines the remaining graph is acyclic, and so every path is exhaustible. Independent dynamic counts and path enumeration give 127 candidate input words in total, up to 114 digits. An exact integer square-root test and direct recomputation of both triangular numbers and the digit transform give the 16 pairs displayed above. For the 43 remaining lines a reachable cycle can feed acceptance, yielding infinitely many digit words before triangularity is checked. These must be analyzed separately.

## Bounded discrepancies for simultaneous triangular numbers

For any fixed positive rational square P/Q=(u/v)², and any simultaneous triangular pair m=Tₙ, D(m)=Tⱼ, the identity

    (v(2j+1)−u(2n+1))(v(2j+1)+u(2n+1))
      = 8(QD(m)−Pm)+Q−P

shows that bounded QD(m)−Pm forces the centered indices to be exactly proportional for all sufficiently large n: the right side is bounded and the second factor grows without bound. This applies with any fixed additive bound. Thus any ratio with an even numerator or denominator, and every one of the 960 completely resolved odd ratios, can occur with bounded additive discrepancy on only finitely many simultaneous triangular inputs. The same argument works whenever the discrepancy is o(√m).

Reproduce the finite acceptance classification with `python centered_lines.py 100 centered_lines.json`. The JSON records the acyclic, empty, and unresolved cases individually. This is a restriction on possible infinite families, not a proof that A087597 itself is finite or infinite.
