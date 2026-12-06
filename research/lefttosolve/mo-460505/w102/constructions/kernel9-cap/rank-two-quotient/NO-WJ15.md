# Exclusion of the last W_J=15 profile in the elementary-nine model

Conditional on the regular ternary translation geometry (2187,3,27) and the residual elementary-nine normal form (beta,gamma)=(0,0). The earlier chart-profile and rank-one projection results reduce W_J=15 to A=3,B=2. We now exclude that entire case. This does not exclude W_J=6 or establish the unrestricted existence statement.

Use SIMULTANEOUS-SPECIAL-CHART-PACKING.md at 201dbfe05dd6de90945b6de9a588bf39bd87efd2 and the exact independent replay at d3f18badaf01ec9457d8e6414149a4dc80523134. The 36 surviving colored tuples have a free rank-one host orbit disjoint from H. The full labeled census has the following additional invariant, checked independently by adding an assertion at each retained tuple: its special chart F is always the minor stabilized chart (the chart containing one size-three host orbit), never the major stabilized chart (containing two). In fact the two major stabilized r labels agree, although we do not need this last restriction.

## The direction forced by the remaining E-key

Write projective multiplicative F9*/{+/-1} as the cyclic group Z/4, in additive index notation; the index of a product is a sum. Use the square-character convention in the simultaneous chart packing note. All three stabilized host orbits have the same fixed short q in J. For a stabilized orbit of subgroup w and chart t, its E-key is [wt] with r=0, and q=[w^2 t]. In the major chart the two distinct subgroup choices solve 2w=q-t_major modulo 4, so their two projective u-keys have indices differing by 2, i.e. occupy both members of one parity class. The distinct large charts t_major and t_minor have indices differing by 2. In the minor chart the subgroup equation 2w=q-t_minor therefore has the opposite parity of w, and the parity of u=wt is opposite as well (the t indices have the same parity). The third stabilized orbit consumes one of these two remaining u-keys. Exactly one projective u-key, call it z, has r=0 still available. It has the same parity as the third stabilized u-key z0 in the minor chart.

For the free rank-one host disjoint from H, the r-functional ell on its E-intersection graph must be nonzero and must have kernel exactly the line z, by the E-key partition argument. Since the free rank-one host lies in the minor chart t, we obtain [z^2/t]=[z0^2/t]=q. Indeed z and z0 have indices differing by 2, so their squared projective directions agree. In the repeated r-cell of the normalized exterior orbit labels, varying u along ker ell yields the three values of a quadratic with leading coefficient z^2/t. Two of the labels are equal and the third differs from them by a nonzero scalar multiple of z^2/t: write the values as A+Bj+Cj^2, j in F3, and translate j so that the two equal labels are at +1,-1, forcing B=0. Hence the distinct repeated-cell labels differ along q, not along q'.

The previous simultaneous-chart relaxation deliberately permitted either axis direction in that repeated cell. The new condition forces the horizontal axis (q is the horizontal fixed short in those verifier coordinates). The normalized repeated label is zero in that cell. Its other label must therefore be 3 or 6, in the verifier's encoding of F9 by (real,imaginary) -> 3*real+imaginary.

## Exact elimination

Apply only this additional necessary direction filter to the disjoint-H patterns of the earlier independent census. It retains 1,404 of the 2,808 exact normalized disjoint-H graph/cap patterns, 27 of the 54 local signatures, and 589 three-cell line-count keys instead of 857. The through-H patterns remain unchanged (5,184 patterns, 36 signatures, 294 keys). Exhaustively re-run the entire labeled weight/host-line census. There are zero remaining colored tuples. No symmetry reduction of the tuples, arbitrary search cutoff, or floating-point step is used.

Two independent exact implementations agree. Python uses the explicit field-character cap criterion, field graph formulas, and combinations of line placements. JavaScript expands all chart points to obtain forbidden collinearities and uses line-subset bitmasks. The unfiltered JavaScript replay confirms the 36 tuples and the minor-chart restriction. The filtered replay confirms zero tuples.

Run node verify-wj15-elimination.mjs in this directory (or provide the exact published verify-simultaneous-special-chart.mjs path). The wrapper verifies the pinned SHA-256, generates the two exact variants with verified hashes, runs both, propagates failures, and cleans its temporary files. Executed with Node v22.16.0, exit zero:
    {"patterns":[5184,2808],"indices":[294,857],"count":36,"hist":{"1,2":18,"0,2":18},"types":{"2":36}}
    {"patterns":[5184,1404],"indices":[294,589],"count":0,"hist":{},"types":{}}

The independent Python 3.13.5 execution, exit zero, gave:
    patterns {'through': 5184, 'disjoint': 1404}
    signature counts {'through': 36, 'disjoint': 27}
    index sizes {'through': 294, 'disjoint': 589}
    {} {} {}
Its SHA256 is 64b4d638e652062d432b0cb54bbbbad21f04e15ebe8af186f74c5010dbc80245; Git blob fc318cf1c482b433e1e8cd07b3c7694f8ee32dff. The wrapper SHA256 is 8d3f098fd4ed54de3cbe85f73c86c48e5587269ad8219bbb1f73225cff904f6d; Git blob 81cb60f18b18eea048409b00e4e3b9838c79d8d8.

Thus W_J=6 is the only possible common fixed J-section weight in the remaining elementary-nine action. The remaining cases A=0,B=1 or 2 and A=3,B=1 or 2 with W_J=6 still require proof work. No Lean kernel or unrestricted root verdict is claimed. The separate constructive reservations remain untouched.
