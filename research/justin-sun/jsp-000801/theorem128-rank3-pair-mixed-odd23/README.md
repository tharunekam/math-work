# Rank-three mixed relations (K,2,3), odd K from 1 through 11

Scope: a dimension-six distinct positive odd set with a dissociated six-basis containing a ratio-three pair, short-row rank exactly three, and a collapsed row (K,2,3,0,0) up to signs and complementary permutations. Conclusion: at most 37 elements, without a height cutoff. All six hosted replay jobs passed.

After signed normalization let the basis coordinates be (a,3a,b,c,d,e), with K a+2 b+3 c=0. Use the integer-scaled map
C(x)=(2(x0+3x1)-K*x2,2*x3-3*x2,2*x4,2*x5).
Evaluation of C(x) at (a,c,d,e) equals twice the original evaluation. The map has rank four and kernel spanned by the two known relations. A third independent short row projects to a nonzero line whose primitive generator q has even coordinate sum (the four evaluation coordinates are odd). The image of the entire short box is exactly
(2t-Ku,2v-3u,2w,2h), |t|<=12 and |u|,|v|,|w|,|h|<=3.
Every t in [-12,12] has a short lift x0+3*x1. Normalize q by gcd and sign, and sign/permutation of the final two coordinates. The independent inventory checker inversely enumerates primitive q with coordinate bounds (24+3K,15,6,6); for multiplier g, check g*q2 and g*q3 even, and g*q0+K*u and g*q1+3*u even with respective absolute bounds 24 and 6. This is equivalent to an integer lift. The complementary rows have t=0. K must be odd by parity and cannot exceed 12.

Two search implementations adapt the exact quotient/graph and direction-aware triple constraints in PR191/185. They skip the previously verified families, including all even (k,1,3) and odd (k,1,2), complementary rows, proportional triples and extra short pairs. Distinct new families can overlap; do not sum these as disjoint spaces. Replay with bash replay.sh K. Independent mathematical review and Lean certification remain outstanding.

## Results

All 17246 family-pattern instances were checked: 547 degenerate, 1864 previously covered, 14314 graph exclusions and 521 triple-hypergraph exclusions. Zero survivors. Source and output hashes are in RECEIPT.json. The whole conjecture remains open.
