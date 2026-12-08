# Removing the matching hypothesis for arbitrary digit multiplicities

Consider a finite set of n≥5 distinct Euclidean points at a conjugation-stable F25 place inducing Frobenius. Choose a normalized integral chart with s occupied digits and write t=n−s. For each row of the table below, **every** configuration with the indicated t and with s between the stated minimum and 25 has at least two rare distances. The input digits may contain arbitrary numbers of sites.

| Extra sites t | Minimum s with elementary equal-distance bound | Minimum s with the sharp small unit-distance table |
|---:|---:|---:|
| 9 | 8 | 6 |
| 10 | 8 | 6 |
| 11 | 9 | 7 |
| 12 | 11 | 8 |
| 13 | 11 | 8 |
| 14 | 12 | 9 |
| 15 | 14 | 10 |
| 16 | 14 | 10 |
| 17 | 15 | 11 |
| 18 | 17 | 13 |
| 19 | 17 | 12 |
| 20 | 18 | 14 |
| 21 | 20 | 17 |
| 22 | 20 | 20 |
| 23 | 22 | 22 |
| 24 | 25 | 25 |

In particular, all 25 occupied digits with 9≤t≤24 satisfy the conclusion, covering n=34 through 49. The matching enumeration at t=9 and t=10 uses exactly the --rectangles procedure in MATCHED-ELEVEN-THROUGH-TWENTY-FIVE.md. Its full output, together with the earlier t≥11 results, is in matched-joint-orders.json.

## Internal incidence and distance diversity

Write m_1,...,m_p for the sizes of the digits containing at least two sites. Then Σ(m_i−1)=t and p≤s. Internal squared lengths have positive valuation, so no internal distance can appear on a cross-digit pair.

Let u(m) bound the number of edges of one positive length on m planar sites. An elementary bound follows from counting common neighbors. Two distinct centers have at most two common sites at a prescribed positive distance. Thus for an m-site graph with e edges of that length, Σ_v binom(deg(v),2)≤2 binom(m,2). For a fixed degree sum 2e the left side is minimized when the integer degrees differ by at most one; replacing a pair a,b≥a+2 by a+1,b−1 decreases it. The checker takes the largest e for which this balanced sum is at most m(m−1). The sharper column uses the known exact values for m≤21 and the same elementary bound thereafter. Alexeev, Mixon and Parshall give the finite extremal values and their provenances in Table 1. [The Erdős unit distance problem for small point sets](https://arxiv.org/html/2412.11914v2)

Every internal hue therefore occurs at most U=Σ u(m_i) times. Put E=Σ binom(m_i,2). Three independent tests dispose of a proposed nonmatching profile under the assumption that only the diameter is rare.

1. If U≤n then all internals must have the single diameter length. Four mutually equidistant sites are impossible, and a triangle of diameter edges cannot coexist with another disjoint diameter edge. For t≥3 this forces every m_i=2: a digit of size three alone contributes only two extras, whereas any other repeated digit provides a disjoint edge. Those all-matching profiles have their dedicated chart and cyclic-order treatment.
2. If the largest nontrivial digit contains m sites, its internal spectrum contains at least d true distances, where lower bounds for m in the ranges 2–3, 4–5, 6–7, 8–9, 10–12, 13, and at least 14 are respectively 1, 2, 3, 4, 5, 6, and 7. At most one of these internal hues may be rare. Even allowing one occurrence for that hue, the entire internal supply must satisfy E≥1+(d−1)(n+1). This follows from the planar maxima for sets with at most one through six distinct distances, namely 3,5,7,9,12,13. [Erdős and Fishburn, Theorem 1](https://doi.org/10.1016/0012-365X(95)00153-N) and [Wei on the six-distance maximum](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i4p38/pdf/).
3. For any digit of size 5≤m_i≤10, the unconditional small-cardinality Erdős 132 theorem supplies two distinct locally rare distances, each occurring at most m_i times inside that digit. The contribution from all other digits to either of these hues is at most U−u(m_i), and the cross-digit contribution is zero. If m_i+U−u(m_i)≤n, both local hues are globally rare.

The program enumerates the ordinary integer partitions of t in nondecreasing order, adds one to every part to recover the nontrivial digit sizes, excludes the already solved all-pair arrangement, and applies these tests for every allowed s. The number s−p of singletons requires no additional case distinction. Each successful row is a sufficient range. Cases below the table bounds may succumb to other geometric arguments.

Run `node arbitrary-digit-multiplicities.mjs`. The companion receipt preserves both choices of u and reports the last not-excluded nonmatching support and any residual profile at s=25. The few-distance and unit-distance classifications enter as ordinary published results; this complete reduction has not been verified in Lean.
