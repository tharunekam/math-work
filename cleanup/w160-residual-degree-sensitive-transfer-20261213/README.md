# W160: stronger uniform neighborhoods for the 524 residual centers

2026-12-13 UTC. This is a disjoint support result, not the unrestricted registered heavy-core theorem. It extends the original W160 residual-selector and complementary-pair catalogue (e541182fa4d41a998b4c6fd904d984408073125b, repaired source 1df8b76d34b59a2497bc994db26b84a490e6d57a). Original graph, rational centers, selector construction, rounding lemma and registered-statement authorship remain with the original contributors, including W17's rounding and @AmfixXx's heavy-core prerequisite as recorded in W160Mask.lean. No new root statement review.

## Result

Every one of the 524 existing reference centers p = u + v has the sparse-half conclusion for every nonnegative normalized real capacity w with ||w-p||_1 <= **5/487**. No independent-set-mass hypothesis is required for this neighborhood theorem. The preceding uniform pair radius was 21/2560. The radius increases by a factor 12800/10227 (about 1.2516). This does not establish any new whole-cell coverage or close the 991/1006 baseline.

## Proof

For the symmetric adjacency relation of a finite triangle-free graph let

B(x,y) = sum_{ij adjacent} x_i y_j (ordered pairs), Q(x)=B(x,x), and D_t(i)=sum_{j adjacent i} t_j.

For every nonnegative x with total mass m, Q(x) <= m^2/2. In fact for each edge ij, D_x(i)+D_x(j)<=m by disjointness of the two neighborhoods. Multiply by x_i x_j and sum over ordered edges. Writing Z=sum_i x_i D_x(i)^2 and E=Q(x), we get 2Z<=mE. The sum of x_i(D_x(i)-m/2)^2 is nonnegative, so Z-mE+m^3/4>=0. These imply mE<=m^3/2. If m>0 divide by m, and if m=0 all x_i vanish. This is an elementary weighted Mantel bound; it uses neither an optimizer nor a compactness argument.

Given a reference half t, form f_i=min(t_i,w_i), let a=t-f, and set d=1/2-sum_i f_i. Because sum_i w_i=1, there is a nonnegative b<=w-f of mass d, e.g. proportional to w-f. The filled half s=f+b is feasible, and a,b each have mass d. For M_t=max_i D_t(i) and L_t=min_{i:t_i>0} D_t(i), nonnegative adjacency and symmetry give

Q(s)-Q(t)
= 2B(t,b)-2B(t,a)+Q(a)+Q(b)-2B(a,b)
<= 2(M_t-L_t)d + d^2.

The last inequality uses the two weighted Mantel bounds, that a can have positive coordinates only where t>0, and that B(a,b)>=0. This estimate is valid even if new vertices receive positive mass. It does not assume a graph-degree constraint on w.

Apply it separately to u and v. For their deficits d_u,d_v, the pointwise inequality (a-min(a,c))+(b-min(b,c)) <= max(a+b-c,0) for nonnegative a,b,c, followed by summation and equal total masses, gives d_u+d_v <= ||u+v-w||_1/2. Let S=max(M_u-L_u,M_v-L_v). For distance r, the sum of the filled energies is at most

Q(u)+Q(v) + S r + r^2/4,

because d_u,d_v>=0 and d_u^2+d_v^2<=(d_u+d_v)^2. If the right side is <=2/25, at least one filled half has Q<=1/25. The already checked W160Mask.lean rounding lemma turns that half into the original sparse-mask witness. The two filled halves need not be complementary; the averaging argument only requires their separate feasibility.

There is also a generic degree-sensitive bound: if D_w(i)<=D everywhere, then filling f to s costs
Q(s)-Q(f)=B(s-f,s)+B(s-f,f)<=2D d. Because Q(f)<=Q(t), the same pair argument yields cost at most D r. In a triangle-free graph with independence mass <=2/5 one has D<=2/5. The old pair energy ceiling 1943/25600 therefore guarantees radius 21/2048 under this extra hypothesis. The stronger unconditional uniform radius above instead uses the reference spreads.

## Exact catalogue certificate

The repaired pair table has blob 37fe5529810407acac306edff43554329c0faf57, read from a56f378fa09f29641a64fe83bac41844e30f56c1. The exact graph-audit.json at 5fea72e026cb2478884322aa310bc4f8d81a6fcd has blob ef3f1feb4972d4ad9a0465de1addb720d15e6273. The primary verifier reconstructs the 16-vertex graph from its Lean adjacency formula and compares all 256 entries to the graph audit (41 edges, zero triangles). It checks all four 131-row tables, all 1048 half masses, ordered score by both matrix and edge sums, and the integer spread and radius inequality.

In a row with common denominator n, integer combined score E and maximum integer degree spread S0, the radius test is exactly

100 E 487^2 + 100 S0 n 5*487 + 25 n^2 5^2 <= 8 n^2 487^2.

All 524 rows pass using exact BigInt arithmetic. The minimum rational slack occurs at zero-based index 110, denominator n=320, scores 3976 and 3796, spread S0=127. Its slack is 1258000/2428610560000 > 0. The old energy-margin test 25600 E <=1943 n^2 is also replayed on every row. Receipt.json includes every exact row.

A separately written verifier parses linewise, accumulates degrees only from the edge list and obtains the spread by all ordered vertex pairs with positive source mass. It matches every field in all 524 rows, with zero mismatches. Both algorithms were executed against the pinned source bytes during this work. Neither execution is independent owner review of the mathematical argument.

Reproduce:
```sh
node verify.mjs /path/to/ResidualPairs.lean /path/to/graph-audit.json > replay.json
cmp replay.json receipt.json
node verify-independent.mjs /path/to/ResidualPairs.lean /path/to/graph-audit.json receipt.json
```

## Lean and prior repair status

DegreeTransfer.lean, WeightedMantel.lean and PairSpread.lean formalize the general transfer bounds, weighted Mantel and the original sparse-mask interface. Inputs.json pins the exact native module bytes and eleven fresh axiom targets. They are candidates until actual native logs establish acceptance. The 524-row stronger numerical certificate is separate from the generic Lean theorem and still needs Lean integration.

The previously failed residual selector run 47994803102 was already repaired in exact run 48214485621, job 147998707847, which succeeded. The eight actual fresh axiom lines were re-read in this run; all list precisely propext, Classical.choice and Quot.sound. The earlier validated ZIP/source receipt is a56f378fa09f29641a64fe83bac41844e30f56c1. Do not repeat that repair. The separate router follow-up 48230278996 remains failed with unavailable log archive; no new coverage or canonical root claim.

Independent owner review is required before integration; no signed submission, root credit or new statement review.
