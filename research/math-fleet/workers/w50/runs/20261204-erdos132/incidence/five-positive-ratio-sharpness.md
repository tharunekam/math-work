# Five sites support every two-field ratio

Let K be any real subfield and x any positive real outside K. Select a positive rational q with 1 < r = qx < 2. Put p = (1,0), u = (1−r)/2 and v = √(r−u²). The five sites 0, −p, p, Q=(u,v), −Q are distinct since v>0.

| Squared length | Unordered multiplicity | Pairs |
| --- | --- | --- |
| 1 | 2 | 0 with either of ±p |
| 2 | 2 | −p with Q and p with −Q |
| 4 | 1 | −p with p |
| r | 2 | 0 with either of ±Q |
| 2r | 2 | p with Q and −p with −Q |
| 4r | 1 | Q with −Q |

Here ‖Q‖²=r and 2u=1−r. The two cross values are 1+r±2u. Every pair at one of the first three squared lengths is fixed if r changes anywhere in (1,2). All remaining squares change by one positive multiplier. The ground-field ratios r/x, 2r/x and 4r/x are q, 2q and 4q.

In particular x=√2, K=ℚ and q=1 produce a five-site model where x² belongs to K and the other algebraic conjugate −√2 is negative. Taking x transcendental produces a model with no quadratic relation over K. Thus six is the sharp uniform threshold for both the algebraic-degree and positive-conjugate restrictions for arbitrary two-class coefficients. A second, positive Euclidean realisation still exists for these five points by varying r continuously. The narrower dyadic-class condition has only powers of four available, while this example uses both residues represented by 1 and 2 modulo 3.

The source `FivePositiveRatio.lean` gives the exact five-by-five coefficient tables, injectivity, arbitrary positive multiplier theorem, and the continuous change formula. This is a parameterized reduction via squared Euclidean coordinates. It does not require an assumption about the algebraic degree of x.
