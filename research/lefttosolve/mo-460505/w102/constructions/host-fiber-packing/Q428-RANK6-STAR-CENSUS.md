# Exact signed-support census: only the star pattern survives outside the anchor

## Scope and result

Use the hypotheses and theorem of [Q428-SIGNED-SUPPORT-RANK.md](Q428-SIGNED-SUPPORT-RANK.md), published at 2e3e8141281500831245d34bfc44d2a9d21b2c69. In the conditional ternary translation model take w(p)=12 and the nonanchor histogram (h1,h2,h3,h4)=(9,1,23,4). Let A be the four weight-four points, L the nine weight-one points, y the weight-two point, T the 23 weight-three points, and U=span(A,L,y). The prior theorem gives dim U=6. This note treats only the case p outside U. Then U has five points of T and exactly six contained hosts, one for each pair of A, with exactly two A-points per host.

**Theorem.** All three complementary A-pair host pairs must be disjoint. The three all-positive-mod-three hosts (two A and two L) have their A-pairs forming a star on the four A labels. The other three A-pair hosts each contain one L and one T; none contains y. In U there are exactly two further T points outside the contained hosts. All five T points in U are pairwise joined in the residual packing, and the two further T points each join y in that packing. These statements are necessary conditions only, not a construction.

An exhaustive finite census across 27 patterns and 748,404 isotropic subspaces verifies the theorem and the more precise filter counts below. Two different generation algorithms were executed. The independent JavaScript verifier [verify-q428-rank6-census.js](verify-q428-rank6-census.js) was published at 1a5d47ad06591e0ea7e2efec0a49e147a641e7e6 and read back byte-for-byte (blob 1306f6a65b0308e3b97495dbaf74f8d0f96032f7). It enumerates every pattern, not merely permutation representatives.

## 1. Exhaustive roster reduction

Every L lies in an A-pair host, since its three residual hosts cover all four A-neighbors. A non-A point in two of the six A-pair hosts must belong to complementary A pairs: otherwise the two hosts would have two shorts in common. Thus a complementary host pair either shares exactly one non-A point (joined) or is disjoint. The three complementary pairs use twelve non-A slots in total. If s pairs are joined, these slots contain 12-s distinct non-A points, nine of which must be L. So there are exactly 3-s non-L points in the slots.

All-positive quadrangles, consisting entirely of A and L, pairwise intersect by the signed-support rank-six theorem. Every disjoint complementary pair therefore needs at least one non-L point. There are 3-s disjoint pairs, and a non-L point cannot occur in different complementary pairs. Consequently each disjoint pair has exactly one non-L point, on one of its hosts; all joined pairs consist entirely of L in the non-A slots. No non-L point is shared. A host containing y and otherwise A,L would have signed dependency norm -1 and would be disjoint from every all-positive quadrangle by the rank-six theorem. Yet any host in a disjoint complementary pair shares an A with every host from each other complementary pair, one of which is all-positive. This is impossible. Hence all non-L slots are T.

Label A by 0..3, L by 4..12 and y by 13. The complementary groups, in order, are ((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2)). Each group has three L labels. State 0 denotes joined: both hosts all-positive, the first L label shared, one other L in each. State 1 denotes disjoint with first host all-positive (first two L), second host mixed (third L and T). State 2 reverses the all-positive and mixed hosts. Thus all 3^3=27 patterns are exhaustive, with arbitrary relabeling of L and T permitted.

## 2. Exact signed linear code normal form

Let X be a full-rank six-by-fourteen matrix of representative support points in U. Put D=diag(1,...,1,-1). The quadratic identity is XDX^t=0. Write C=D row(X), interpreted as a six-dimensional totally isotropic subspace of the signed form on F3^14. The relation space ker X is C-perp for this signed form, with radical C. Its quotient by C is a split two-dimensional plane, as in the prior theorem.

An all-positive quadrangle has a dependency vector d of signed norm 1, so all such vectors project to the same nonisotropic projective direction in this quotient. Choose their signs so their images are equal. Then d_i dot_D d_j=1, even when the hosts are distinct. Distinct hosts share exactly one support point, so their dependency coefficients at the shared point are equal. Hence we may choose signs of all fourteen physical representative columns so every all-positive relation vector is exactly its four-point indicator. This sign normalization does not change the signed quadratic identity, cap or any span. It is consistent for every point appearing in multiple all-positive hosts because the equalities are pairwise.

For each roster let d_0,...,d_(r-1) be those indicator vectors. There are r=3+s of them. The r-1 differences d_i-d_0 are independent: each pure host has a unique L label not in another pure host. Their span W is totally isotropic and belongs to C, and C is perpendicular to d_0. Conversely every possible support code C satisfying these necessary constraints is obtained by taking a maximal totally isotropic subspace of

    (W-perp intersect d_0-perp)/W.

This is nondegenerate of dimension 14-2(r-1)-1=9-2s, since d_0 has norm 1. Its maximal isotropic dimension is m=4-s, as can be seen by hyperbolic splitting (the explicit verified splittings have m pairs and one anisotropic coordinate). Every choice lifts uniquely to C containing W, and any row basis of C times D gives the physical X columns up to invertible change of six-dimensional coordinates. Thus enumerating these subspaces is exhaustive for the relaxed code constraints; no additional sign choices or projective isomorphism assumptions are needed.

### Primary enumeration: graph matrices

Choose a hyperbolic basis e_i,f_i (e_i dot f_j=delta_ij, each half totally isotropic) and an orthogonal anisotropic z with norm delta. For any maximal isotropic subspace M let R=M intersect F, F=span(f_i). Enumerate R once in reduced row echelon form. If dim R=k, choose a basis of F extending R and the dual basis of E=span(e_i). In R-perp/R, M/R is transverse to F/R. Projection onto the n=m-k remaining e coordinates is an isomorphism: a vector with zero e projection has norm delta times its z coordinate squared, so has zero z coordinate and lies in F/R; transversality then forces it to vanish.

Consequently M/R is the row space of (I,B,c), where c in F3^n and B+B^t+delta c c^t=0. Choose all upper off-diagonal B entries freely; the lower entries and diagonals are determined. This produces exactly 3^(n(n+1)/2) choices per R. RREF enumerates each subspace R once, and the transverse graph is unique. The C++ implementation performs this construction twice using opposite hyperbolic basis selection orders.

### Independent enumeration: hyperbolic line splitting

The separate JavaScript implementation uses a different recursive enumeration. Split off a fixed hyperbolic pair e,f from a form of dimension 2m+1. If M contains e, it is span(e,B), where B is maximal isotropic in the smaller orthogonal form. Otherwise M intersect e-perp has dimension m-1 and projects isomorphically onto a maximal isotropic B in the smaller form: the intersection cannot contain e, and projection preserves the form. It is the graph of a linear functional lambda on B, generated by b_i+lambda_i e. A vector extending it outside e-perp is uniquely normalized to f+u+alpha e modulo that graph. Orthogonality imposes u dot b_i=-lambda_i; u is taken modulo B. The solutions modulo B form an affine line with exactly three choices, since B-perp/B is one-dimensional in the smaller odd form. For each, alpha=-norm(u)/2 is uniquely fixed by isotropy. This lists every M not containing e once. The recursion therefore gives N_m=(1+3^m)N_(m-1), N_0=1.

Both exact algorithms enumerate 4,40,1120,91840 subspaces respectively for m=1,2,3,4. Across the 27 patterns the count is 4+6*40+12*1120+8*91840=748404. These are subspaces in the prescribed signed-support coordinates, not isomorphism classes.

## 3. Physical filters and results

For each C reconstruct X from a basis and canonicalize the fourteen projective columns. Reject zero, duplicate or collinear triples. The ternary projective line of two representatives a,b contains exactly their two endpoints and the points a+b and a-b. The C++ and JavaScript checks independently reconstruct physical 13-point planes by all 27 linear combinations of three independent marks.

For each of the six pair hosts its span is forced by the first three known marks (two A and one L); a pure host must contain exactly its four specified support marks, a mixed host exactly its three specified support marks. Two host spans must meet exactly in their prescribed common support mark, or be disjoint, because all nonshorts have unique coverage. Their non-L T points, if any, are distinct. These checks give the following complete counts per pattern type.

| Pattern class | Number of patterns | Codes per pattern | Caps | Host spans compatible | A-secants compatible | A-secants and mixed completions | 19-mark extension |
|---|---:|---:|---:|---:|---:|---:|---:|
| s=3 | 1 | 4 | 0 | 0 | 0 | 0 | 0 |
| s=2 | 6 | 40 | 0 | 0 | 0 | 0 | 0 |
| s=1 | 12 | 1120 | 0 | 0 | 0 | 0 | 0 |
| s=0, pure A-pairs triangle | 4 | 91840 | 3072 | 0 | 0 | 0 | 0 |
| s=0, pure A-pairs star | 4 | 91840 | 10368 | 2560 | 1792 | 1792 | 768 |

For the last columns, every A-positive pair is a used residual pair. Unless contained in one of the six hosts, it determines a distinct outside host, as two different such pairs in one host would give three distinct marks in U spanning the host, contrary to its being outside U. The two nonshort secant points of each outside pair must avoid all six contained host spans and all other outside pair endpoints. This is the A-secant filter. A mixed host's fourth mark has four possible quadrangle completions (all coefficients nonzero on the first three); all are checked for cap and the same necessary A-secant conditions. There is no presumption that a compatible completion solves the geometry.

## 4. All forced T pairs in the full 19-mark section

In the surviving s=0 star class, each L occurs on exactly one contained host. Its other two residual hosts must contain its two remaining A neighbors, individually, so it cannot be joined to another mark of U in an outside host: such a host has at most two marks in U.

There are 18 T points outside U. Each of the two extra T marks in U (not in a contained host) has nine residual hosts, all outside U, with at least two outside positive marks each. Distinct neighbors force exactly two outside marks in every such host, using all 18 outside T. It must therefore join nine distinct other positive marks in U. None can be L. Exactly nine choices remain: four A, y, the three contained-host T and the other extra T. It joins all of them.

The y mark, not contained in any host of U, has six residual hosts. Its four A neighbors and the two extra T neighbors therefore use them all as six distinct outside-host pairs. It has no other residual neighbor in U.

Each of the three T marks on a mixed contained host has eight outside residual hosts. Since only 18 outside marks exist, at least six of these eight hosts contain two marks in U (otherwise more than 18 outside incidences would be required). The available inside neighbors are exactly the two A not on its contained host, the two extra T and the two other mixed-host T: L and y cannot give additional outside-host pairs, as just proved. All six are therefore used. Thus all ten T-pairs in U and both extra-T-to-y pairs are forced outside residual pairs.

For each surviving signed-support code the final filter checks all mixed T completions and all unordered pairs of further projective T candidates in PG(5,3). Each candidate must preserve the cap, avoid contained spans, and pass the forced secant endpoint test for its pairs with A, the three mixed-host T and y. The extra-extra pair is tested separately for the cap and endpoint noncollision. The three mixed-host T-pairs are checked as well. This exhausts these finite necessary conditions. The 768 surviving codes per star pattern admit at least one such 19-mark extension; the code is counted once, not once per extension. They are not realizations of the full host layer.

## 5. Verification and limits

The C++ source was executed in the current container using g++ -O3 -std=c++17, first with its default basis selection and then with reverse selection. Both exited zero and their stdout files were byte-identical. The exact C++ source SHA-256 is f7f08877e50fefccb4772a0c48e29886043b4834a350203898119c1604cca943 and stdout SHA-256 is 1cf13ded82864f0618b79584243d9d4490760c7188955c87bf4a30a38adf03e7. The independent JavaScript line-splitting enumeration gave the same count for every pattern at every filter and was committed and read back exactly. Its assertions test every row count, each pattern's cap and host filters and the full 19-mark survivor count. Both physical filters use exact ternary arithmetic.

The anchor-inside-support case p in U is not excluded or covered by this census; it remains an independent mathematical target. The 3072 surviving codes across four star patterns are necessary-condition objects only. No Lean acceptance, unrestricted root proof or upstream submission is claimed. Existing signed construction reservations and central guarded renewal are not modified.
