# Weight-37 solids cannot have three disjoint hosts

Scope: regular elementary-abelian ternary translation witnesses at (2187,3,27), not unrestricted MO 460505. Inputs: CAP-SECTIONS.md, WEIGHT-37-SOLID-OVOID.md, WEIGHT-37-QUADRATIC-FOOTPRINT-COLORING.md, WEIGHT-37-NO-EXTERNAL-CROSSING.md (83c7c21f425c26b7385f403504ba0cc251959a5b), NO-WEIGHT-38-TANGENT-MARGINALS.md.

**Theorem.** The type b=15,c=91,d=3 for a weight-37 four-space U is impossible. Hence any weight-37 solid has fourteen secant crossing hosts, exactly two nonshort singleton-intersection hosts (their internal directions have opposite quadratic signs), and no disjoint host.

## Collinearity of the exceptional points

Suppose there are fifteen crossing secants and three disjoint hosts H1,H2,H3. All thirty nonshort points of U are consumed by the crossing secants, so every singleton host meets U at a short. Choose a vector complement Q of U, dimension 3. Each disjoint host is the graph of a linear map f_i: Q -> U. For each projective direction q of Q, fix a nonzero representative. In the exterior affine slice with coordinate q, the three disjoint hosts contribute three points t_i=f_i(q), with multiplicity. Let M be exterior weight, h the crossing plane count and L the actual singleton line count. Then 81+3M=9h+3L+3, so L=M+26-3h.

For ANY nonzero linear functional on U, count all host contributions to each of its three affine bins. The left side is 27 plus three times the bin weight. A crossing affine plane contributes 0,3 or9 points, and a singleton line either contributes one to every bin or contributes 3 to one bin. Therefore the three disjoint-host point counts are congruent modulo 3 across the bins. They are either (1,1,1) or a permutation of (3,0,0). In either case the functional annihilates t1+t2+t3. All functionals together give t1+t2+t3=0.

Consequently f1+f2+f3=0. Put D=f2-f1. In each slice the exceptional points are either the three distinct points f1(q), f1(q)+D(q), f1(q)-D(q) of one affine line, or coincide at f1(q). The intersection of any two disjoint-from-U hosts has dimension ker(D), at most one. Thus rank(D)>=2, and at most one of the thirteen slices has coincident points. The third host is contained in H1+H2, of dimension 5 or 6. We will bound each slice separately.

## Ordinary distinct slices: pair capacity and marginals

If t is a positive-weight exterior point, let r_t be the number of disjoint hosts through it and k_t the number of crossing hosts through it. Every other host through t consumes at least one of the ten internal shorts, and a crossing host consumes two. Distinct hosts consume disjoint labels, so the missing label count is 9-3w(t)+r_t-k_t. In a distinct slice r_t<=1, hence w(t)<=3. The six collision clauses from SATURATED-SOLID-EXTERIOR.md for two exterior shorts t,u require at least six missing labels in total unless a common crossing host waives two; in that case k_t+k_u>=2. Thus 3(w(t)+w(u))<=12+r_t+r_u<=14, giving pair weight sum <=4.

The earlier five-space incidence bound gives e+2M<=29, with e the positive exterior support size (n(E)>=10+e, n(E)<=113-2W(E)-a and W(E)=37+M). The support is an affine cap with nonshort pair differences. It therefore lies in the relaxed weight census of WEIGHT-37-NO-EXTERNAL-CROSSING.md (empty support allowed).

Regard the three distinct exceptional points as a single *formal* affine line P with no additional incidence: this preserves point counts exactly. If its direction is short, include it in the corresponding ordinary singleton count, and the ordinary tangent inequality is h<=9-3M+T. Here T is the sum of the ten minimum tangent-bin weights. This implies M<=6 and 2h+3M<=18 by the published relaxed census.

Otherwise its direction delta is nonshort and lies in four tangent planes. For each internal short s let B_s(j) be the exterior weight in affine tangent bin j, E_s(j) equal one if P lies in that bin and zero otherwise, and E_s=sum_j E_s(j). Let L_s(j) be the number of actual singleton lines parallel to s in that bin, with total L_s. Direct counting (all crossing planes have secant directions) gives
    3 B_s(j)=M-L_s-E_s+3 L_s(j)+3 E_s(j).
It follows L_s+E_s>=M-3 min_j(B_s(j)-E_s(j)). Write T' for the sum of these minima. Sum using sum E_s=4 and sum L_s=M+26-3h to get
    h<=10-3M+T'.
Since T'<=T, the relaxed census excludes M>=7 (for M=7..11 max T=10,12,13,15,15; larger weights absent). For M=0, T'=-4. For M=1..5, max T=0,0,2,4,6 respectively. Thus 2h+3M<=18 except possibly M=6,h=1, which requires T'=T=9.

## Exact exclusion of M=6,h=1

Two implementations verify that every positive support of weight 6 with T=9 is an unweighted six-point cap. Fixing zero gives 4560 such caps. The independent physical-coordinate program enumerates every assignment of positive weights at most three with pair sums at most four and total six, and confirms this assertion, rather than assuming the unweighted case.

The prior cap automorphism census establishes transitivity on all 60 nonshort physical vectors; translations allow any formal nonshort line P to be normalized to the line generated by 1100 (little-endian labels 0,4,8; the independent big-endian implementation uses 0011 with the same numeric labels). Equality T'=T means that for each of the four tangent planes containing its direction the bin of P is strictly above its minimum. The independent program translates every fixed-zero support, deduplicates, and finds exactly 636 possible supports for the fixed P: 144 meet it in one point, 492 in two, none in zero. Therefore the other implementation can further translate by a point of P in the support to fix zero, leaving exactly 376 cases (48 one-hit,328 two-hit).

Equality holds in every tangent inequality, so the real singleton lines parallel to s in bin j must number exactly
    L_s(j)=B_s(j)-E_s(j)-min_l(B_s(l)-E_s(l)).
For each support, require every affine point x to have multiplicity 1+3*[x is in support]-[x is on P] from actual lines and the single crossing plane. Enumerate the 270 affine singleton lines parallel to one of the ten shorts (27 per direction) and the 405 affine secant planes (45 directions,9 cosets). A crossing plane contains at most two positive exterior shorts because it already contains two internal shorts. Select distinct rows with exact point multiplicities, exact 30 tangent-bin quotas, and one plane. This relaxation does not require any additional interslice compatibility or identification of zero-weight shorts. It is a necessary exact multicover problem.

The first replay uses little-endian arithmetic, a fixed-zero normalization, bitsets of candidate rows, and inclusion/exclusion on a row in a least-available column. It excludes all 376 cases, with zero deferred under its one-million-node per-case cap. The independent replay uses physical tuples, big-endian arithmetic, all 636 fixed-line supports without a fixed support point, and branches over every combination of rows that meets the demand of a least-available column. It excludes all 636 cases in 3,663,842 recursive solve nodes, without a resource cutoff. Thus the exceptional M=6,h=1 is impossible even for a relaxed local cover. Every distinct slice satisfies 2h+3M<=18.

## Coincident slice

At most one slice has three coincident exceptional points t. They must form a short, since nonshorts belong to one host, and w(t)>=1. The missing-label inequality gives w(t)<=4, all other weights <=3. The same six collision clauses give pair weight sums <=4 between other points and <=5 between t and another point. Reduce the weight at t by one (remove it from positive support if it becomes zero), obtaining M'=M-1 and an ordinary weighted cap satisfying pair sums <=4, individual weights <=3, and e'+2M'<=29. The point contribution of the exceptional hosts to each tangent bin is three if the bin contains t, zero otherwise. The exact tangent equations now give
    L_s>= M-1-3 min_j(B_s(j)-[t is in bin j]).
Summing using L=M+26-3h yields h<=12-3M+T'=9-3M'+T', where T' is the ordinary tangent score of the adjusted weighted cap. The already verified relaxed census therefore gives 2h+3M'<=18, or 2h+3M<=21. A separate local weighted enumeration also directly found maximum 21; no new census is needed for this part.

## Global contradiction

Every crossing host is counted in exactly one of thirteen slices, so sum h=15. Their weights sum to 108-37=71. The left side of the summed inequalities is 2*15+3*71=243. The right side is at most 12*18+21=237 (or 13*18=234 with no coincident slice). Contradiction. This excludes the fifteen-secant/three-disjoint-host type in full, leaving only the fourteen-secant/two-singleton type.

## Verification and status

Local commands g++ -O3 -std=c++20 followed by the resulting executables exited zero.
- phantom_cover.cpp: Git blob df76a52798b31290515fe6a7636e8439925c1746, SHA-256 ef749867ef91f440ae00a0718d19bca8d27225987cf8bef3d6df4492a2e82436. Output: total 376 feasible 0 excluded 376 deferred 0; hits 1 48; hits 2 328.
- phantom_independent.cpp: Git blob cf85be2fb6acb846118560dc33db815a83bae8fc, SHA-256 e0a0f28fadc7c44dd6483dd0ffb180d226c6d6f4d2481823fb523e8031bd65a5. Output: support 6 4560; hits 1 144; hits 2 492; fixed-line 636 excluded 636 feasible 0 nodes 3663842.

These exact source hashes identify the executed files. No Lean-kernel acceptance or root solution is claimed. No constructive reservation is changed.
