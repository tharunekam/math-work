# A source-price-only proof of the fourteen-vertex support floor

Use the stationary hypotheses, quartile boxes and water-filling proof in SEVEN_SIX_QUARTILES.md. No directional classification is required in this proof. Add the arbitrary-support surplus from PREFIX_SURPLUS.md to each of the two source prices, with \(Z<1/2\).

For an upper A mass x, an upper B mass y, and a valid upper bound S on the A source cost, put \(h=\min(1,y-1)\). For any \(\lambda\ge0\), the A gain is at least
\[
 \lambda a/2-a x\lambda^2/2-S(\lambda h-\lambda^2/2)_+.
\]
Use the larger of zero and the exact maxima on the two intervals separated by \(2h\). Below \(2h\), maximize \(\lambda(a/2-Sh)-(ax-S)\lambda^2/2\). If \(ax=S\) the interval's endpoints suffice, and otherwise clamp the critical point to the interval. Above \(2h\), the maximizing value is \(\max(2h,1/(2x))\). Independently use the B analogue. All quantities are rational for the certificates below.

At thirteen positive vertices the larger-mass side has at least six vertices, since its mass exceeds 27/10 and every at-most-five-vertex side has mass below 8/3. Both sides have at least five vertices by the earlier support reduction. Thus the three size patterns below suffice. At fourteen vertices the same test also excludes a six-vertex larger side. For each pattern iterate all nonnegative pairs of counts of weights at least 1/4 whose sum is at most the total support minus nine. The initial bounds on either side are 1 for the largest weight and 3/4 for all later weights, with the indicated quartile restrictions. Use \((A-1)(B-1)>1/2\) to supply conditional lower side masses. The two price penalties are bounded by water-filling and RETAINED_SOURCE_VARIANCE.md. Only for counts (3,1) at sizes (7,6),(8,5) is a mass subdivision needed: partition B into intervals of length 1/3 beginning at 1, truncated at the known upper end. The verifier enumerates all cases and validates the final endpoint.

| Larger and smaller sizes | Empty cells | Price cells | Minimum lower score |
| --- | ---: | ---: | ---: |
| 6, 7 | 9 | 6 | 1966500841970299/1962146002924800 |
| 7, 6 | 9 | 9 | 733925126/733671575 |
| 8, 5 | 6 | 11 | 445596142363/443193206400 |
| 6, 8 | 11 | 10 | 671453572471/670131787392 |

Run node verify_thirteen_prefix_surplus.mjs. All tests use exact reduced fractions. This gives a second proof of the fourteen-vertex floor and eliminates one of the four remaining fourteen-vertex size patterns.
