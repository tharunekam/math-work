# Complete signed outside-host domain census for the two Q=428 sections

## Scope

Continue [Q428-OUTSIDE-TWO-PROJECTIVE-CLASSES.md](Q428-OUTSIDE-TWO-PROJECTIVE-CLASSES.md), [Q428-OUTSIDE-AFFINE-ROSTER.md](Q428-OUTSIDE-AFFINE-ROSTER.md), and [WEIGHT12-QUOTIENT-TANGENTS.md](WEIGHT12-QUOTIENT-TANGENTS.md). Work only in the conditional regular ternary translation host model for MO 460505, with the remaining anchor-outside histogram (h1,h2,h3,h4)=(9,1,23,4). Use the two authoritative section representatives, not a new signed-Bose branch. The census below includes every possible individual crossing host of a genuine extension, under the stated physical and pair filters. It does **not** assert that the domains are jointly feasible or that the registered root is solved.

Let R be the six-dimensional hyperplane of the 19 inside positive points S. Split V=R+F3*p with p the weight-12 anchor. Write every outside positive point as [p+r], r in R. Let K be the four A and all five inside T, so |K|=9. The six contained pair hosts and 48 forced inside pairs own 150 distinct nonshort points X0 in PG(R).

## 1. All nine universal inside neighbours

Each A has twelve residual hosts giving 36 distinct neighbours, hence every other nonanchor positive. Each of the two extra inside T has nine crossing residual hosts with two outside positives each, using all 18 outside T. A mixed-host T has one contained host, six crossing two-inside hosts and two crossing one-inside hosts; the latter eight supply 6*2+2*3=18 distinct outside neighbours. Therefore every outside positive has all nine members of K as residual neighbours. This strengthens the earlier projection filter based on the six distinguished centres.

For a selected outside point r and s in K, the two points [p+r+s] and [p+r-s] are nonshorts on the used residual secant; neither may belong to an anchor host. In affine coordinates define
    F={0} union {s,-s : s in S},
    M(r)={r+s,r-s : s in K}.
The 39 positions F consist of p and the two nonshorts on each anchor secant p--s. All 18 positions M(r) are distinct. Any selected r must satisfy [r] not in S union X0 (the anchor secant p--[p+r] uses [r] as a nonshort in R) and M(r) disjoint F. Enumerating the 390 signed vectors above the earlier 195 projective candidates leaves 278 and 280 vectors respectively, closed under negation: 139 and 140 projections. This necessary condition is independent of which 37 anchor lines ultimately occur.

## 2. Signed pair graph and compulsory labels

For two distinct selected outside vectors r,t the cap forbids t=-r or [r-t] in S. The anchor quotient secant theorem also forbids [r+t] in K: [t] would be a third projected mark on a used secant between [r] and s in K. No endpoint of M(r) may be the short t.

If a physical nonshort occurs in both M(r) and M(t), say r+eps*a=t+delta*b with a,b in K and eps,delta in {1,-1}, its unique residual host contains r,t,a,b. The case a=b is already excluded by the cap. A crossing host contains at most two inside shorts; all collisions for this pair must therefore have one and the same unordered label {a,b}, and that label must be one of the 48 forced crossing pairs, not a contained pair. Its complete affine cell r+span(a,b) must avoid F. If any condition fails the pair is impossible. Otherwise the pair is marked with its compulsory label. Conversely, any genuine two-inside host with both inside points in K produces such a collision: the quadrangle identity gives t-r=+/-a+/-b with both coefficients nonzero.

Hence a genuine selected set of 18 vectors induces exactly 24 compulsory edges, one per K-K crossing label (14 A--T and ten T--T). No two distinct selected edges may have the same compulsory label. At a selected vector r, let m be its degree in this compulsory graph, k its number of crossing two-inside hosts with exactly one K member, l its number of one-inside hosts, and z its number of zero-inside hosts. Every crossing pair label contains at least one member of K, and every one-inside host contains a mixed-host T in K. The nine mandatory K neighbours and the nine residual hosts through r give
    2m+k+l=9,  m+k+l+z=9,
so **z=m**. Also 9+k inside neighbours plus at most 17 outside neighbours must cover the 27 distinct residual neighbours, so k>=1. These are exact local degree restrictions in addition to the previous global 138-used-pair and difference budgets.

## 3. Every crossing host domain

If a candidate affine cell C is a host with specified outside shorts P and inside shorts I, it must avoid F, and for every r in P and s in K minus I it must avoid both r+s and r-s. The latter nonshorts belong to a distinct mandatory residual host through r, since this host does not contain s. Call this the physical cell test.

* Two inside: for each of the 48 fixed labels a,b, enumerate r,t in the same coset of span(a,b) with t-r=+/-a+/-b, both coefficients nonzero. Require their pair graph edge, compatible compulsory label if present, and the physical cell test. The quadrangle determines this cell uniquely.
* One inside: for each of the three mixed-host T b, enumerate distinct r,t,u in the signed pool with r+t+u=+/-b. The equality follows from the unique four-column dependence and height one on the three outside columns; all three outside coefficients have the same sign. The affine cell is r+span(b,t-r). Require all three pair graph edges with no compulsory label, and the physical cell test with I={b}. There must ultimately be exactly two selected hosts of each of these three types.
* Zero inside: the four outside heights force two positive and two negative coefficients in their quadrangle dependency, so they are an affine parallelogram with a unique opposite-pair equal sum. Enumerate all four distinct points with such a sum, all six pair graph edges unforced, and the physical cell test with I empty. A distinct equal-sum quadruple in characteristic three cannot have three collinear points: the equal sum would make its fourth point repeat the third. Its nine-point affine span is uniquely determined. There must ultimately be twelve selected hosts of this type.

The vector-displacement Python generator and the whole-coset JavaScript generator agree byte-for-byte on the complete candidate graph, compulsory labels, all 48 pair domains and all three triple domains in both cases. For the zero-inside domain, JavaScript enumerates opposite-pair equal sums, while independent C++ enumerates all 11,011 two-dimensional subspaces of R, their 891,891 affine cosets and all four-subsets, testing the cap directly without using equal sums. Their sorted quadruple lists agree byte-for-byte. Single-centre domain support checks do not remove further vectors; they are not a joint feasibility test.

| Quantity | Class I (last mark 299) | Class II (last mark 388) |
|---|---:|---:|
| Signed candidates | 278 | 280 |
| Projective candidates | 139 | 140 |
| Compatible signed pairs | 32448 | 33014 |
| Pairs with compulsory K-K label | 5250 | 5312 |
| Two-inside options (48 labels summed) | 9726 | 9842 |
| Least two-inside domain | 160 | 170 |
| One-inside options for mixed T=368 | 4154 | 4418 |
| One-inside options for mixed T=52 | 4236 | 4290 |
| One-inside options for mixed T=115 | 4366 | 4150 |
| Zero-inside options | 174678 | 191332 |

## 4. Exact next finite host-layer formulation

The above domains can be used without any unproved heuristic truncation. Here is an exact integer feasibility formulation for this **conditional host layer** (it is not yet solved). For each section separately use a binary outside-positive variable x_r for every candidate vector and select 18. Select one binary host option per fixed pair label, two per mixed-T triple label, and twelve zero-inside options. Select 37 anchor-line variables from the projective lines of R avoiding X0, lifting each line L to the full host span(p,L). Require the selected lines to be disjoint in R and to contain every inside positive projection and each selected outside projection. Require each selected residual option's designated outside positives to be selected and each selected outside positive to be designated in exactly nine residual options. The contained six hosts are fixed.

For every projective point v of V, impose that the sum of incidence indicators of all selected hosts equals 1+3w(v), with w=12 at p, the known inside weights at S, w=3*x_r at [p+r], and w=0 elsewhere. Every affine host option supplies its nine affine positions and four projective points on its direction line in R. Anchor options supply p and all lifts of their projective line. The equations enforce unique nonshort coverage and prevent unlisted positive incidences, given the selected-positive anchor coverage and the designated residual degree equations. The known inside designated residual degrees follow from the fixed roster and label counts.

To make the formulation exact rather than just a positive-layer relaxation, introduce zero-weight short indicators z_v (one per physical projective point other than p and the fixed positives), with z_v=0 unless v belongs to a selected anchor host and v is not selected positive. Write u_v for the fixed or selected positive indicator, including u_p=1. Impose u_v+z_v<=1 and, for each selected anchor host, exactly three short points other than p (use the conditional linear count on its 12 other positions). Impose sum_(v on each projective line)(u_v+z_v)<=2, with z_p=0. These are ordinary finite binary constraints; in particular they include the global cap, not only pair tests. Zero-weight shorts are covered once by the multiplicity equations. Every residual host contains precisely its four designated positive shorts: any other positive incidence would exceed its multiplicity after its prescribed anchor and residual incidences, and no zero-weight short can lie on a residual host. A shared projective line of two selected hosts would contain a nonshort by the cap, contradicting unique coverage. Thus any solution gives the full conditional host packing, and every genuine host packing gives a solution. A host packing still needs the independent nonvector-plane and all-triangle-hull conditions to solve the registered theorem.

The exact signed pair graph, compulsory colours and local degree equality z=m may be added as redundant strong constraints. Jointly enforce the 48 pair choices and the three triple-label and twelve quadruple choices; do not confuse the above individual-domain census with a verified geometry. A numerical exploratory projected-union MILP had no infeasibility certificate and is not part of this result.

## 5. Independent reproduction and hashes

Run from an empty work directory containing the four named sources (Python requires NumPy). All commands below actually completed successfully in the local replay with Node v22.16.0, Python 3.13.5, and g++ 14.2.0.

    python verify-q428-physical-primary.py > primary.log
    node verify-q428-physical-frontier.js > independent.log
    cmp outside-frontier-0.json independent-frontier-0.json
    cmp outside-frontier-1.json independent-frontier-1.json
    python zero-inside-input.py
    g++ -O3 -std=c++17 verify-q428-zero-inside.cpp -o verify-zero
    ./verify-zero zero-input-0.txt independent-zero-0.json
    ./verify-zero zero-input-1.txt independent-zero-1.json
    cmp independent-zero-0.json zero-inside-0.json
    cmp independent-zero-1.json zero-inside-1.json

Generated file SHA256:
    f58c4d65459f976526411e2c5b5917888fa3439abb511ec905acc49ce6746e2d  outside-frontier-0.json and independent-frontier-0.json
    a6f1c73b0a5074cbeaa78c61bf146d0bc3cbab730d11d8f29c793c430228034b  outside-frontier-1.json and independent-frontier-1.json
    542abed01c157e7747beb62c93f90f127b4d2f5ca988fb969a2c0c079aa52da3  zero-inside-0.json and independent-zero-0.json
    d84397fab866bf0f4699ce286509da83344ae8b7db947691087f37d900e69981  zero-inside-1.json and independent-zero-1.json

Executed source SHA256 and immutable read-back commits:
    45bb6ef307afe6d0633fd3d5fdecc499102e660519a839d938678d38b457db3f  verify-q428-physical-primary.py (f1f1149662cb5eb9bfda04c293614fa98fb5ddea)
    51cf2398374bc8c31289a9bb1bbc3cf803c2a3154015ccd1d9e0c10b5d074832  verify-q428-physical-frontier.js (bf3a6dc4a4d104872ef4f8eba25e8f9a71367e4f)
    2f693beed99f81e6d9ebee34c7659d8eade183bf198c6f39375c32d53b47ef69  verify-q428-zero-inside.cpp (3fee6569f484e8cd097b51f4d0af0915ccf16875)
    e4f7f899818cb6a4a3e19a8d290c668d1b945b1241002ad96df47bffa12a4e04  zero-inside-input.py (8ac565b6993e3486d4bce63cb037238998dd3dcd)

All four source files were read back through authenticated Contents and matched the executed Git blob and exact text. The authoritative two-class section data are used directly; the previous local normalized-section census is not duplicated. The central registry read at revision 4301 still had the matching expired generation 16 and guarded renewal 47776755017 queued. Constructive successor 47651743814 had three successful scientific waves and its fourth queued; the older census run 47505631486 completed successfully. No overlapping reservations, competing registry writes or extra hosted requests were introduced. Official problem desk status remained inaccessible. This is conditional mathematical progress only, not Lean-kernel acceptance or a complete root submission.
