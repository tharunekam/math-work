# Simultaneous special-chart packing leaves only 36 colored profiles

Conditional on the regular ternary translation geometry (2187,3,27), residual (beta,gamma)=(0,0), A=3, B=2, W_J=15. Inputs include RANK-ONE-SPECIAL-CHART-PACKING.md (875664ca2df955a7bc78b598f57690c28cf5f13e) and its independent verifier 2367d05f26a0799bdeb9b85fdc9001306d4cda05. This is not the registered root proof.

The prior necessary cell relaxation retained 1,080 colored tuples. We now simultaneously impose the actual special-chart cap and all the required J-host fiber-line incidences. The exact finite relaxation retains just 36 colored tuples, 18 for each large special chart. All have precisely two q-colored and two q'-colored free J-host orbits, and the free rank-one orbit is disjoint from H. No through-H rank-one orbit survives.

## Exact graph labels

The special chart F is large. Identify the two fixed J shorts with the coordinate axes of F9=F3[i], i^2=-1, and choose its representative t of square character. This is possible without loss of generality: multiplying h and t by a nonsquare if necessary (with the corresponding scaling of u) interchanges the character classes and the axes; multiplying h by a square permutes the two axis directions. Equivalently the square-character convention chooses which pair of projective chart directions we name large. For any large t, the factor 1/t in the orbit label c=h+u^2/t is a square, and can be absorbed by a rescaling of u, so the following exact labels may use t=1. The field addition and multiplication are over F3. A label is (c,d) with r=d; its nine points have (h,r,u)=(c-u^2,d,u).

If the free rank-one host meets H at (D,1,0,0) outside J, its exterior graph, for u on an affine F3-line, can be written after shifting u and translating all c labels by a constant as
    (c,d)=(B j+C j^2+D d,d), j,d in F3,
where C is a nonzero square and B is outside the F3-span of C. The latter assertion follows because otherwise one cell has repeated c labels, which would mean two distinct exterior points in the same K-orbit and violate freeness of a host meeting H. More explicitly, the exterior affine two-space projects onto an affine line in u with nonzero direction z; after moving its base u to zero the h coordinate is affine-linear in j,d, so C=z^2/t and the slope in d is D. The single constant translation of c does not change the cap or local line realizability. The graph has nine distinct labels R. Exactly three of them are selected short labels. Moreover the short (D,1,0,0) at infinity requires that distinct selected labels never have equal c-Dd.

If the rank-one host is disjoint from H, its exterior graph is
    (c,d)=(L(u)+u^2,ell(u)), u in F9,
up to constant shifts and an affine change of u. Here L is any F3-linear endomorphism and ell any nonzero F3-linear functional. The proof in the previous note established ell!=0, exactly one repeated label, and that this label is short. The offset of r can be removed by a change of variable u because ell is surjective; the remaining constant c can be removed by translation. Normalize the repeated label's c coordinate to zero. The graph has eight distinct labels R, exactly three of which are selected short labels. One of the three is repeated, and the other two are in different r cells from the repeated label's cell (not necessarily different from each other).

## Exact same-chart cap test

The four selected labels S in F form a cap together with the two J axes. A same-cell pair of distinct labels must have nonsquare c-difference: if it is a square, choosing two points of one orbit and one of the other yields a collinear triple. For three distinct labels with d1+d2+d3=0, collinearity of some associated points is equivalent to c1+c2+c3 being a square or zero. Indeed for u1+u2+u3=0, u1^2+u2^2+u3^2=-(u1-u2)^2, and -1 is a square in F9. These conditions exhaust all possible collinear triples (one, two, or three orbit labels; a single orbit has no collinear triple). They also ensure compatibility with the two J axes. In the through-H case additionally require the outside-J short with slope D, as above. Other cross-chart and fixed-short conditions may be dropped for this relaxation.

There are exactly 5,184 distinct normalized (R,S) patterns for a through-H graph, and 2,808 (R,S,repeated label) patterns for a disjoint-H graph. The first implementation enumerates the explicit formulas and uses the square-character tests. An independent implementation constructs all 243 actual affine chart points, records the orbit-label sets of every collinear triple by the third point -x-y, and records all infinity directions from equal-u differences; it then enumerates every four-label subset of the 27 labels. The counts agree.

## Local exact packing and the full finite relaxation

In each of the three r cells choose the required a horizontal and b vertical affine lines from the three lines of each direction. The numbers ma,mb of lines carrying a short are determined by the stabilized hosts and the omitted-chart choices of the four free J-host orbits. The graph R contributes one host incidence at every distinct label in that cell, except the repeated label contributes two. Each chosen line contributes one incidence at its three labels. Reject every pair of overlapping nonshort footprints, including between R and the selected lines, and require precisely ma,mb active lines. Because S has at most two labels per cell and their difference is nonsquare, every line of either J direction contains at most one short. At a selected short with partial degree e, the minimum allowed integral weight is max(0,ceil((e-1)/3))=floor((e+1)/3) for e>=0. Sum these minima over the cell and require no more than its known weight f. Also require that positive f implies a nonempty selected short set in that cell.

For each simultaneous (R,S,repeat) pattern, keep all local feasible (a,b,ma,mb) combinations and their minimum weights in each cell. This is a safe relaxation: it permits independent line intercept choices across cells, ignores remaining cross-chart cap restrictions and imposes no additional rank-two plane realization. There are 36 distinct simultaneous local signatures for the through-H patterns and 54 for the disjoint-H patterns, with respectively 294 and 857 distinct three-cell keys. Use these tables against every earlier labeled weight-feasible tuple and every permitted omitted-chart vector. Retain the prior cell intervals in all four charts, so other charts still require counts 4,4,2,2. This leaves exactly 36 colored tuples, all disjoint-H, each with j=2; none of the through-H tuples passes. In particular W(q)=9, W(q')=6 and the remaining total H-short weight 3 belongs to one outside-J short. No actual construction is certified.

## Independent replay

Python 3.13.5 (explicit field character, line combinations) and Node v22.16.0 (actual point collinearities, bitmask line subsets) both exited zero. Python exact output:
    patterns {'through': 5184, 'disjoint': 2808}
    signature counts {'through': 36, 'disjoint': 54}
    index sizes {'through': 294, 'disjoint': 857}
    {'new': 36} {(1, 2): 18, (0, 2): 18} {('disjoint',): 36}
Independent JavaScript stdout:
    {"patterns":[5184,2808],"indices":[294,857],"count":36,"hist":{"1,2":18,"0,2":18},"types":{"2":36}}
Python SHA256 3e682dc354edde82194f85acaf9701a2375854bf56f6bfb4f263faaeb1e471e4, Git blob f17be4df4bf4f780c0f4f21832031f8c76ae9fd1.
JavaScript SHA256 9410f6a5956f8691ec60fb46f983c7261540f52d808df996b5e3806595fc8f11, Git blob 7b251ecaa9fb291b4cf53893d9ad6542cedb2e3c.

No constructive reservation, Lean-kernel status or unrestricted existence conclusion changes.
