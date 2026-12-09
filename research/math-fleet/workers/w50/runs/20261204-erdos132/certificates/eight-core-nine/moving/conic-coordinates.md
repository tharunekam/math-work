# Rational coordinates for the nine remaining moving six-distance patterns

Read the twelve flexible six-color lex bases in the pinned [catalogue](https://github.com/alonamit1729/planar-distance-sets/blob/8c970143bd3ad3daa185e199a86cc5b365028025/seven-distances/fourteen/solutions8.json). The three square cases have separate coordinates. For each of the other nine patterns put x₀=1 and denote the normalized squared lengths by x₁,…,x₅. The conic determines two variables p,q; the three remaining length variables are uniquely prescribed by linear equations. The following choices give the real parameter used in [conic-charts.js](conic-charts.js).

| Catalogue row | p | q | u |
| --- | --- | --- | --- |
| 137 | x₄ | x₅ | q/(p−1/7) |
| 368 | x₄ | x₅ | p−q |
| 788 | x₄ | x₅ | p−3q |
| 858 | x₂ | x₅ | p−q/3 |
| 913 | x₄ | x₅ | p−q/3 |
| 1134 | x₄ | x₅ | p−q/3 |
| 1156 | x₃ | x₄ | p−q |
| 1235 | x₄ | x₅ | p−4q/3 |
| 1263 | x₄ | x₅ | p−q |

In the last eight cases, substitution into the lex conic leaves a *linear* equation in q with nonzero constant coefficient. Thus q is a fixed polynomial of degree two in u, and p follows from its definition. There are no missed parameter values. The function lengths returns these polynomials and the remaining three lengths with a common denominator cleared. For 137 the conic is 49p²−48pq−14p+12q²+1=0. Lines through (1/7,0) give p=(49+12u²)/(7(49−48u+12u²)) and q=48u²/(7(49−48u+12u²)). At p=1/7 the possibilities q=0 and q=4/7 violate positivity or distinctness, since in the latter case x₂=q. The denominator is strictly positive on the real line.

For each parameter the resulting sites have affine-linear coordinates for the fixed quadratic form 3x²+y². The implementation searches for a compact basis and then verifies all 28 length identities polynomially plus all five ratios to x₀. The constructed x₀ is a positive constant in the eight parabolic rows. In row 137 it is a positive multiple of 49−48u+12u². Consequently every physical normalized length word is represented, including at a degenerate basis choice: proportionality of the complete squared-distance matrices identifies two finite real Euclidean configurations up to similarity. No claim about continuity of a reconstruction through a vanishing pivot is needed.

For rational generic observers the runnable exact [driver](grade.js) is `node grade.js ROW /absolute/path/to/seven-distances/certificates/L8.json`. Finite exception and histogram files are named using catalogue row numbers. An exception is an entire algebraic number field, representing all real embeddings simultaneously by the reduction and characteristic-zero injectivity proof.
