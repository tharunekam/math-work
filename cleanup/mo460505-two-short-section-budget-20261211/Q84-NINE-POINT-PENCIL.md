# q84: general nine-point pencil classification and three further exclusions

Conditional support for W102's regular elementary-abelian ternary translation model, original construction and ownership W102 and prior contributors. This continues Q84-MIXED-QUOTIENT.md at 58a12cb85e80cbc2b4f71ada8aa589cfe1710e92. No unrestricted root claim.

**Result:** three of the five remaining arithmetic rows are excluded by the following analytic reduction and exact C++ censuses. Two of the original 164 remain: (i) U=4, Fs=Ft=9, xs=xt=0, ys=yt=6, three distinct neither-labelled residual charts, ell=0, odd support 13; (ii) U=5, Fs=3,Ft=12, xt=0,yt=9, all three residual units at a mixed chart, ell=1, odd support 15. The three new exclusions are not yet independently replayed in a second implementation.

## 1. Every nine-point distinct 3-divisible set is a pencil of three punctured lines

The standard ternary self-orthogonality argument in COMMON-HOST-DIVISIBILITY.md gives representative rank r<=floor(9/2)=4. Rank <=2 is impossible for nine distinct projective points. In rank three, every projective line meeting the set in two points meets it in three or more (divisibility), so a collinear triple exists.

For rank four, suppose there is no collinear triple. A cap in PG(2,3) has at most four points: if it had five, each of the four lines through any one of its five points would contain exactly one of the other points. Hence every line meets the five-set in zero or two points. Counting on the four lines through a point outside the five-set gives an even total, contradicting five. Larger caps contain a five-cap. Therefore each hyperplane in PG(3,3) meets the nine-set in at most four points, and any hyperplane containing a secant line meets it in exactly three by divisibility. There are four hyperplanes through that line, and they partition the points outside the line. Their intersections account for only four of the seven remaining points, a contradiction. All these hyperplane divisibility statements on the representative span follow by extending linear functionals to the ambient vector space.

Choose three collinear points, with omitted fourth point p. Their quadratic moment is -Q(p). The whole set is divisible, hence has moment zero, so the other six points have moment Q(p). Lemma B of Q84-DEFECT-PENCIL.md proves that these six points are two punctured lines through p, excluding p. Together the nine-set is three distinct punctured lines through p. This is an analytic classification independent of the censuses.

## 2. The two pure split-residual rows

In the two symmetric U=4, Fs=Ft=9 rows with six normal singletons S and three pure double-deficit charts A of the other label carrying one residual unit each, the defect multisets are 1_S+1_A and 3*1_A. Thus the nine-set S union A is a three-ray pencil by Section 1, though the labels may be distributed arbitrarily across the rays. The incidence histogram is (24,6,84,7,0,0,0); O=S union A union B, where B consists of four neither-labelled points, disjoint from the nine-set. Since ell=0, Y is the union of fifteen disjoint dual lines, |Y|=60, and |Y intersect H_x|=15+3v(x) for every point x. At p the required centre slice is 24 if p in B, else 15 or 21. At the nine ray points exactly six slices must be 18 and three 24; all B slices must be 24. No prior assumption on which ray is which is needed.

The exact direct census q84_pure_pencil.cpp is the prior mixed-pencil census with the named nine-point test replaced by the arbitrary six-singleton test. It checks every binom(112,4)=6,210,820 B at each pencil rank. Counts (rank, size-60 supports, centre passes, all named passes) are (3,2615652,660474,0) and (4,2049219,326592,0). Thus both pure split-residual rows are excluded. The earlier quotient census with ordered singleton rays alone does not establish this result; the new direct census is essential.

## 3. The pure multiplicity-four concentrated residual row

In the U=5, Fs=3,Ft=12 row with residual e(z)=3 at a pure t chart of deficit one, v(z)=4, ell=0, the other eight singleton points are T and the five high points B have multiplicity three. The defect multiset f_t is 1_T+4*1_z. Removing 3 copies of z preserves divisibility, so T union {z} is a nine-point distinct divisible set, hence a pencil by Section 1. Normalize its centre p=e0 and the ray directions to e1,e2,e1+e2 or e1,e2,e3 with z=e1: choose z as the representative of its quotient direction, rescale the other basis vector in the dependent case and extend to a basis. These normalizations preserve the entire punctured rays. The odd support O=T union B excludes z and contains thirteen points. Again |Y|=60 and the slice identity applies. At p the required slice is 24 if p in B, else 15 or21. At z the slice is 27, at all eight T points 18, and at all B points 24.

Enumerate every B of size five in the complement of the nine-point pencil (including p). The exact direct census checks all binom(112,5)=134,153,712 possibilities at each rank.

| Rank | Size 60 | Centre passes | z slice passes | All named pass |
|---|---:|---:|---:|---:|
|3|41879592|7341030|0|0|
|4|39030012|6626772|69012|0|

This excludes the concentrated multiplicity-four pure residual row. The computation is a necessary-relaxation exclusion, not a construction.

## 4. Durable evidence

- q84_pure_pencil.cpp at 1a377021212bd6963b19f96d24ffb0f0d8f2c5d9, git blob 06b410fa0ec952132d897b4dc16d493d1a131516, SHA-256 c42195bedfa1c956e9bfd4ea0801c4cb3e48166d3072be03e3afdbb38ba8ab22.
- q84_v4_pencil.cpp at 6dec293d2300a77eec34c9012e439a2f15fb09bf, git blob afc455f3c1aa77c01b7cf9597d339031948da3f3, SHA-256 0496201b0ff99523c673c658019ba631e1a52bd3bacbec9ac11e8b580f90f6b0.

Both were compiled and executed locally with g++ -O3 -mpopcnt, exit zero. Exact remote readbacks match local git hash-object. Independent second implementation, hosted reproduction and Lean formalization of these three further exclusions remain required. The earlier mixed split-residual certificate Q84MixedQuotient.lean is separately being checked by native run 49052354978, and does not establish Sections 2 and 3. No self-review, filing, or change of constructive reservations.

### Mixed-quotient native repair

Run 49052354978, job 150884152159: the committed direct C++, independent JS and compact quotient census all passed in the hosted dependency step. The Lean compile failed on record field indentation at lines 40 and 46, causing four downstream decide failures and sorryAx reports. No Lean acceptance claimed. Exact source repair 8b8d93f73d3108365854b3519f1c3269076c825f, blob a47f7a2a38ef6967f220fd64c6fe3d5c05efd455, aligns fields to the opening record field. Corrected exact-head run 49052738193 in_progress; no new compiler verdict yet. No duplicate workflow dispatch.
