# Exact sparse-half energy from the regular weighting to uniform

Let q=(1,3,3,1,3,4,4,3,4,4,3,1,1), let U be uniform on the thirteen registered vertices, and let w(t)=(1-t)q/35+tU for 0<=t<=1. For a half s of total mass 1/2 dominated by w(t), count each original edge once in E(s). The exact minimum is

    (14872 - 1534 t - 1088 t²) / 828100     for 0 <= t <= 13/48
    (13858 + 2314 t - 1472 t²) / 828100     for 13/48 <= t <= 1.

The unique least value along the full parameter segment is 5/288 at t=13/48. Here the weighting is (q+1)/48. One optimal half takes precisely the full capacities at vertices 1,2,6,8,10,11 and takes zero elsewhere. Its mass is 24/48, and the original edge numerator is 40 on denominator 48². The largest value along the segment is 22/1225 at the regular weighting t=0. On the second polynomial the interior maximum is 105/5888 at t=1157/1472. At t=1 the formula recovers 3/169.

For each t the independent mass is exactly (1-t)12/35+t·5/13. The maximum at either endpoint bounds the mass of every fixed independent set there, and interpolation bounds it at t. Each of the four five-vertex maximal independent sets is an original neighborhood, so the same fixed set realizes both endpoint bounds and the stated formula throughout. In particular the independence mass at the energy minimum is 17/48.

## Lower bound over all real halves

On a segment exchanging mass between two interior coordinates, unordered edge energy is a concave quadratic or an affine function. One endpoint has energy no greater. Repeated transfers put all coordinates except possibly one at a bound. This includes parameters where a minimizing half has every coordinate at a bound. Such a half is still represented by taking one of its coordinates as pivot with a zero or full residual.

Put H_i(t)=26q_i+(70-26q_i)t. On denominator 910 these are the capacities and half mass is 455. For each pivot p and mask S not containing p, set X_i=H_i for i in S, X_i=0 elsewhere except at p, and X_p=455-sum over S of H_i. Its exact feasible interval is cut out by 0<=X_p<=H_p on [0,1]. The sum of X_i X_j over the 28 original edges gives its integer-coefficient quadratic. Out of the 53,248 original choices, 18,582 have nonempty closed feasible interval, with 877 distinct cost polynomials.

The first minimizing selector has pivot 1 and mask 3396, and the second has pivot 0 and mask 3398. Their original feasibility intervals are precisely [0,13/48] and [13/48,1]. Their polynomials agree at the shared endpoint. To prove the lower bound, intersect each feasible policy interval with each of these two intervals. There are 33,068 nonempty comparisons, including singleton intersections. The verifier checks each polynomial difference at both rational endpoints. For a difference A+Bt+Ct² with C>0 and vertex -B/(2C) strictly inside, it also checks 4AC-B²>=0. The latter test is needed 638 times. All sign tests use exact integer arithmetic. This proves comparison on each entire real interval.

The first polynomial decreases strictly. The second is strictly concave, with its maximum and endpoints as recorded above. Comparing those rational values proves the global extrema and the stated uniqueness.

Run `node check_regular_segment.mjs regular-center.json` after replaying `check_regular_center.mjs` from the registered graph source. The complete calculation uses no sampling. The certificate records the integer policies, exact closed intervals, breakpoint half, and extrema. This is an exact real and computational proof. Its full native Lean interpretation remains distinct from the main W113 regional verification.
