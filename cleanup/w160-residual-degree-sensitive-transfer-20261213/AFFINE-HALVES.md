# W160: affine sparse-half interpolation supersedes the deficit-chain bottleneck

Scoped support for the W160 original residual pair catalogue; original graph, reference halves, rounding and registered target authorship remain with their contributors (README.md). No whole-cell or root claim.

## Mathematical theorem

For any symmetric adjacency matrix define the ordered bilinear energy B and Q(t)=B(t,t). Let u,v be nonnegative halves of mass 1/2 bounded by capacities x,y respectively. At parameter s in [0,1], (1-s)u+sv is a feasible half for (1-s)x+sy, since the coordinate inequalities and mass are affine. Its energy equals (1-s)^2 E+s^2 F+2s(1-s)C, with E=Q(u), F=Q(v), C=B(u,v). For a bound L=1/25 the exact necessary and sufficient scalar criterion is E,F<=L and either C<=L or (C-L)^2<=(L-E)(L-F).

Indeed with a=L-E, b=L-F, c=C-L, x'=1-s, y'=s the slack is a*x'^2+b*y'^2-2c*x'*y'. If c<=0 it is nonnegative. If c>0 and c^2<=ab, then a>0 and multiplying the slack by a gives (a*x'-c*y')^2+(ab-c^2)*y'^2>=0. Conversely if c>0 and c^2>ab, when a>0 take x':y'=c:a to get negative slack; when a=0 take y'/x' sufficiently small positive (or choose x'=1 and y'=c/(b+1) before normalization). Homogeneity allows normalization x'+y'=1. This is a criterion for the specified interpolated half, not for existence of any half at every parameter. The prior deficit criterion is not necessary. The original rounding lemma still connects a real sparse half to the original sparse-mask interface.

For a reference t and a different normalized capacity w, form f=min(t,w), F0=sum f, and set u=f+((1/2-F0)/(1-F0))*(w-f). All coordinates are nonnegative, u<=w, and sum u=1/2; F0<=1/2 makes the denominator positive. Both endpoint fills and the bilinear energies are verified exactly. No optimization or approximate sampling is used in the positive certificates.

## Results (exact BigInt executions)

* Entire 524-center catalogue: all 137026 unordered pairs tested against their own two original halves (four choices). 114080 segments certified by direct affine interpolation; 22946 fail this restricted own-half test. This is not a claim of nonexistence of other sparse halves on those segments.
* All 792 previously stalled chains have an exact rational point outside **all 1042 usable deficit regions**, checked by 825264 direct strict integer inequalities. At the right exit a supporting affine cut is obtained from positive coordinates, with zero coordinates included if their right derivative is positive. Regions containing the exit have strictly positive right derivative at equality. For a region outside the exit with negative cut slope, its first possible subsequent entry is bounded below by the root of the cut. Take the midpoint of the exit and the minimum of these roots and 1. The direct checks prove it is uncovered by the deficit family, regardless of the chain search. The gap is relative to those regions, not the original sparse-half condition.
* For 772 of those 792 segments, endpoint fills from the four reference halves of the two centers suffice for the complete segment. An independently implemented matrix/slack checker verified all 772 positive witnesses (the primary verifier checks the quadratic maximum via the vertex formula). For the remaining 20, allowing fills from other catalogue references at both endpoints supplies a witness in every case. All 792 former stalls therefore have complete direct affine certificates.
* Among those 792 positive witnesses, 28 are not in the own-half census; hence **at least 114108 distinct segments** (83.27% of all unordered catalogue segments) are certified. Older chain certificates may increase this lower bound, but are not added without deduplication. This does not prove coverage of the convex hull or additional whole cells; in dimensions >=2 pairwise sparse-half choices need not be compatible. The verified baseline remains 991/1006.

## Reproducibility

Pinned inputs at 203d7bed90c3f0dafe26c04605f86086744c0cec: ResidualPairs.lean blob 37fe5529810407acac306edff43554329c0faf57; separate-deficits.json dda0761a74d5029a40fbfbc0f4470223a3513fcd; chain-segments.json ac4a81b58b3bc1aedef86854ceb9ac07fd8dc70c. Graph audit at 5fea72e026cb2478884322aa310bc4f8d81a6fcd, blob ef3f1feb4972d4ad9a0465de1addb720d15e6273. Both exact algorithms executed in this run from immutable fetched sources. Committed readback: verify-affine-fill.mjs fd7a1b5949ccf8052ae37774730aef46ecc509b2, affine-fill.json 3a1a454c25e8e5918a777b93e366dce73a555300, verify-affine-census.mjs a4a03757afd4b4bcae3ce34cd54f3c431c76eaf3, affine-census.json 806f128058ed9efbb238a71101d24e60938b87eb. Census mask is in lexicographic order j<k; 0 indicates failure of the restricted own-half test, digits 1+2*a+b encode the selected left/right half indices a,b in {0,1}. The full census is not independently repeated; its 772 previously positive fill witnesses were independently checked by a different energy criterion. Standalone Node replay is scheduled in the existing hosted workflow.

    node verify-affine-fill.mjs ResidualPairs.lean separate-deficits.json chain-segments.json > replay-fill.json
    cmp replay-fill.json affine-fill.json
    node verify-affine-census.mjs ResidualPairs.lean affine-fill.json graph-audit.json > replay-census.json
    cmp replay-census.json affine-census.json

## Native receipt and next steps

Run 49099413012, job 151033859525, exact head 203d7bed90c3f0dafe26c04605f86086744c0cec: success. All 21 actual compiler reports inspected, each exactly [propext, Classical.choice, Quot.sound], including individual_union_iff, finite_chain_cover, deficit_interval and individual_chain_certificate. Hosted replay reproduced 440 individual chains, 1324 intervals and 2648 endpoint checks. Artifact 16670176392, 1304513 bytes, SHA256 49b68fac5b80428260e7f205735abe9537b7a6e7bcc03e49aa30c5aa5bc12239 matches upload log and artifact metadata; ZIP not independently extracted.

AffineHalf.lean (blob 4b6e57c57faafebeafe3b490cf341b7e345c6078) contains six new generic Lean candidates for the scalar slack, energy expansion and affine sparse half. These are not accepted until exact native replay and permitted axiom reports. The numerical census remains separate from native Lean verification. Independent owner review and actual whole-cell integration are required; no new submission or statement review.

For full cells, use a common selection of endpoint halves at all cell vertices, then bound the resulting quadratic form over barycentric coordinates, e.g. if every pairwise cross energy <=1/25 then all mixtures work. Arbitrary pairwise choices or even the two-variable copositivity test alone are insufficient for this higher-dimensional step.
