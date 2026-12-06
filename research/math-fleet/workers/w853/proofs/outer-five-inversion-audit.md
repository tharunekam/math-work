# Exact legal adjacent-inversion checks for A085807

For an n-by-n zero-diagonal symmetric Toeplitz matrix, place a permutation of 1 through n−1 at the positive distances. If the placement is natural except for the outer K labels, correcting any inverted pair of labels at two adjacent outer distance positions weakly decreases the permanent for 2≤K≤5 and n≥K+1. Each correction strictly decreases it except at n=4, where the complete list of distance labels [3,2,1] yields the same permanent after changing to [3,1,2]. This includes arbitrary starting orders of the outer labels.

The vertex reduction and strictness argument are given in e0cba884d24209c6e5550288d751f652f7297276. Difference now means the difference between the two starting and ending permuted corner blocks. Everything outside the corner is fixed and natural. The same residual vertex extrapolation and p=0 lower bound therefore apply. K=2 is also covered by 5eacff29f56b2b61eb00e0c446eb4fd480e06038. The n=4 tie occurs only for a nonidentity ending order and does not affect strict minimality of the identity. The direct small-size loop checks every n=K+1,…,2K+1. Above that range the p=0 residual has positive Newton constant and a positive interior derangement exists.

Stage 6b40abc49f278c97bb9c87e651101efe2d7ae8ee as corner-vertices.js and a2aea46e048f86e866e284cd6a25546ba32c502b as adjacent-corner.js. Execute node adjacent-corner.js 3, node adjacent-corner.js 4, and node adjacent-corner.js 5 j 4 for 0≤j≤3. Zero and negative counts include every finite difference through the polynomial's full degree. The fields p0 are minimum p=0 constant forward differences over the relevant edges.

{"k":3,"part":0,"parts":1,"edges":6,"polys":840,"coeff":9744,"zero":5352,"neg":0,"first":[],"p0":"28656","smallNegative":[],"smallEqual":[{"n":4,"p":"210","j":1,"d":"0"}]}
{"k":4,"part":0,"parts":1,"edges":36,"polys":10260,"coeff":154980,"zero":74916,"neg":0,"first":[],"p0":"25850676","smallNegative":[],"smallEqual":[]}
{"k":5,"part":0,"parts":4,"edges":60,"polys":30360,"coeff":564960,"zero":246960,"neg":0,"first":[],"p0":"125675275416","smallNegative":[],"smallEqual":[]}
{"k":5,"part":1,"parts":4,"edges":60,"polys":30360,"coeff":564960,"zero":246960,"neg":0,"first":[],"p0":"85347006592","smallNegative":[],"smallEqual":[]}
{"k":5,"part":2,"parts":4,"edges":60,"polys":30360,"coeff":564960,"zero":246960,"neg":0,"first":[],"p0":"83943055620","smallNegative":[],"smallEqual":[]}
{"k":5,"part":3,"parts":4,"edges":60,"polys":30360,"coeff":564960,"zero":246960,"neg":0,"first":[],"p0":"78009970112","smallNegative":[],"smallEqual":[]}

A separate complete direct subset permanent DP, f01d01d788e74fdeddb5f2d4d4ca79ae41cf1e03, checks every ordering of all legal labels and every inverted adjacent pair for each 3≤n≤10. Save as legal-adjacent.js; run node legal-adjacent.js n. All computed values are exact binary64 integers: any proper subset of size k has value ≤k!(n−1)^k≤9!·9^9<2^53. Full nonnegative sums stayed below 2^53 in each case as recorded in max (if a true full sum had reached 2^53 then it could not round below 2^53). The finite result does not settle the general conjecture.

{"n":3,"orders":2,"comparisons":1,"negatives":0,"ties":0,"min":4,"max":8,"first":null}
{"n":4,"orders":6,"comparisons":6,"negatives":0,"ties":1,"min":0,"max":256,"first":null}
{"n":5,"orders":24,"comparisons":36,"negatives":0,"ties":0,"min":360,"max":9978,"first":null}
{"n":6,"orders":120,"comparisons":240,"negatives":0,"ties":0,"min":6961,"max":600052,"first":null}
{"n":7,"orders":720,"comparisons":1800,"negatives":0,"ties":0,"min":162716,"max":49036950,"first":null}
{"n":8,"orders":5040,"comparisons":15120,"negatives":0,"ties":0,"min":5695476,"max":5286564352,"first":null}
{"n":9,"orders":40320,"comparisons":141120,"negatives":0,"ties":0,"min":267763736,"max":725724599636,"first":null}
{"n":10,"orders":362880,"comparisons":1451520,"negatives":0,"ties":0,"min":16439909892,"max":123644111680896,"first":null}
