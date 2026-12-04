# Internal review of the mixed-loss derivation

The root agent independently reviewed the ordinary proof in
`MIXED_FOUR_SET_LOSS.md` and `MIXED_SCALAR_RECURRENCE.md` on 2026-12-04.
This is an internal mathematical review, not a Lean certificate or external
peer review.

The review checked the two normalized local configurations, the completion
of missing root tournament arcs, the four earlier-defect multiplicities,
and injectivity of charging a surviving marked four-set to its second-layer
defect incidence. A separate Boolean enumeration agreed with all four
transitive completions and the unique cyclic completion.

For the scalar argument, it checked the exact two-step path count and the
identity for F, all three falling-factorial normalization coefficients,
the finite error 1/(18m), the sum-of-squares sign range, and the explicit
coefficient difference in the three-step loss comparison. It also checked
the positive error65/[216(m-3)], the sign thresholdm>=78, and uniform
iteration at a fixed cutoff before taking either limit. The final
low-dimensional suffix is controlled by monotonicity; it is not covered by
an unjustified asymptotic approximation.

One wording issue was corrected before publication: the displayed O(m^3)
and O(m) expansions require d=2m/3+O(1). A mere ratio limit gives the
corresponding little-o bounds. The exact finite proof uses neither
concentration assumption.

The resulting ordinary geodesic bound is (6841/23328)^(1/3). The graph
counting and asymptotic derivation have not been fully formalized in Lean.
This does not prove the requested density1/2 theorem and does not improve
the published edge-density upper bound. No priority or novelty claim is
made.

## Dominant-source extension

The root agent also reviewed `SOURCE_FOUR_SET_EXTENSION.md`, including
both lower-root tournament types, uniqueness of a dominating source,
the discrete-convexity lower bound J(d), and the combined earlier-defect
coefficients before normalization. The balanced-sequence cube expansion
in the J estimate and the finite error11/(64m) were checked independently.
The root reran the exact finite classifier and arithmetic checker: all
7168 tag/top configurations,187 charging examples, and5150 rational
scalar values passed. These finite checks support the written argument;
they do not replace its arbitrary-size proof obligations.

The scalar recurrence constants were checked by exact algebra: the lower
bound55/6372, three-step loss55/9558, finite error109/[288(m-3)],
threshold60519/880, and contraction constant3721/12744. Fixed-cutoff
iteration uses the same monotone suffix argument as before. The resulting
ordinary rate is approximately0.6634140054. The new scalar identities
were written as separate Lean obligations for the next checker run.
The full combinatorial and limiting argument is still not formalized.

## Joint cycle/cut extension

The root independently derived the exact cycle-variance identity and cut
imbalance Cauchy bound, optimized the constrained cut quadratic, and
checked both branches of h and their matching derivatives. The treatment
of convex max(0,L) for c>=2 and c=1, and the separate c=0 balanced-degree
argument, correctly retains arbitrary local/root degree sequences.
The d=0,1,2 cases and the m>=4 scope were also checked.

The previous contamination coefficients still apply after marking the two
four-set types jointly; no additional quartet type or repeated source is
counted. Convexity gives the displayed finite error, and both R1 and R2
are bounded by11/64 on their stated intervals. The root independently
expanded the low SOS and high polynomial factorization and checked the
constants8849/960336,560239/1920672, and2286951/35396.
The independent finite checker was rerun with the reported tournament,
Jensen, scalar, finite-dimensional, and187charging checks all passing.

The resulting ordinary rate is approximately0.6631931691. Separate
JointScalar.lean obligations certify only its polynomial identities and
scalar estimates; arbitrary graph-counting and asymptotic bridges remain
unformalized. This remains a research result, not a solution of Erdős86.

## Two broader restricted half-rate theorems

The root reviewed the exact count-invariance definition, matching
macrosteps, symmetric-part exponential estimate, the sole terminal
coefficient, factorial normalization, sublinear-class limit, and
starting-pair class splitting in COUNT_INVARIANT_HALF_BARRIER.md.
No approximation of arbitrary graphs by these models is supplied.

The root derived ODD_FACE_SPECTRAL_HALF_BARRIER.md; the independent
geodesics agent then checked the distance-two cancellation and row sums,
unsigned rank norm/product, reciprocal-rank sum bound4, both PSD block
bounds, cap2 for exceptional ranks, and the averaged bulk/endcap limit.
The global even-face condition is uniform over antipodal pairs; the
averaged-rank condition is explicitly relative to a chosen pair.
The classical signed ingredient is credited to Huang2019, whose primary
paper the root read. These are ordinary proofs pending Lean formalization.

## Averaged route and next-layer compatibility

The root reviewed the even-length spectral-Jensen walk bound, repeated-
coordinate subtraction, oriented normalization, finite-face monotonicity,
and diagonal compactness in AVERAGE_VS_MAX_ROUTE.md. It added explicit
n>=1 to the density setup. The invariant-law statement is a reformulation,
not a proof of the missing half-rate inequality.

The complete mixed-arm degree bound was independently derived by counting
IIM and IMM triples. The missing-arm correction, sharp constructions,
selected bipartite moment inequality, general link triangle correction,
and regular-radius-two deficit were reviewed. These exact finite results
identify a compatibility obstruction beyond one-root degree and star
conditions. They are still ordinary combinatorics pending Lean bridges.

## 2026-12-04T20:22Z: signed-cube finite Euclidean continuation

The root reviewed the proposed OddSigningL2 continuation. Symmetric signs make each signed coordinate flip self-adjoint under the finite sum pairing. The verified identity S²=nI therefore gives Σ(Sf)²=nΣf²; finite Cauchy–Schwarz yields the bilinear square bound. For edge signs 2·1_H−1 the full signed sum is4e−n2^n, using the exact canonical directed-edge/degree identity. The square bound and nonnegative square root give e≤(n+√n)2^n/4, including n=0. All face sign-product assumptions remain explicit. This is a restricted-class theorem; no implication from C4-freeness to odd signing is asserted. Packet9 is queued for Lean verification, not yet accepted.

## 2026-12-04T20:31Z: even-face perturbation and affine quotient obstruction

The root checked the proposed even-face extension: the paired off-diagonal terms vanish on odd faces and are bounded by the sum of the two endpoint squares on even faces. Reindexing by the opposite-corner involution yields the weighted bound Σ(Sf)²≤Σ_v(n+2E_v)f(v)², where E_v counts unordered incident even faces. A uniform E_v≤E gives the L2 norm bound and e≤(n+√(n+2E))2^n/4. No C4-free-to-small-even-count implication is asserted. The frozen packet10 is queued, not yet verified.

The root also checked the affine quotient/DHJ reduction and opened the published Polymath2012 paper, Theorem1.4 and its combinatorial-line definition. A line in the ordered adjacency support gives the four pairs (x,y),(x+t,y),(x,y+t),(x+t,y+t). The nonempty variable support t is disjoint from the support of x+y, and diagonal-freeness makes x+y nonzero, so the four vertices form an affine two-plane and the four edges a C4. Hence the ordered support is line-free in[4]^m and has density tending to zero. The extension to a spanning distinct direction set D requires n/2^m bounded below. It does not apply to the identity quotient or arbitrary cube graphs.

## 2026-12-04T20:34Z: sublinear blocks and invariant-law limits

The root supplied and independently checked the sharper coordinate-exposure moment argument for parity-coupled blocks. When a coordinate joins a same-block window with zero, one or at least two previous coordinates, the ambiguity count increases by0,2,1 respectively. Its conditional exponential multiplier is at most1+3r(L−1)/T. Stopping with M unassigned coordinates costs at most4^M and gives E2^R≤4^M(N/M)^[3(s−1)(L−1)]. Taking L=floor√(N/s), M=sL proves the half-rate whenever s=o(N). It does not require square-freeness, and no decomposition of arbitrary cube graphs is provided. The updated finite checker passed all full/truncated moment tests.

The root reviewed the invariant-law counterexample: iid fair vertex gauges of an odd signing followed by iid Bernoulli(p) vertex deletion remain square-free and invariant under cube isometries. Disjoint endpoint sets give translation mixing; root density parameter (p/2) times the root mark is nevertheless random. The root-edge joint probability p³/4 exceeds the product p⁴/4. Thus full-group ergodicity alone cannot supply coordinate dissociation. The example remains below half density. The elementary exchangeable root-star moment and endpoint reversibility identities in the note are valid without a representation theorem.

## 2026-12-04T20:39Z: sparse interactions, quotient size, and normalization checks

The root reviewed the sparse dependency extension: iid window colors followed by independent uniform tie ordering produce exactly a uniform coordinate permutation. In the expansion of E2^R, a chosen witness for each marked coordinate makes an undirected graph with rank at least half the number of marked coordinates. Its color-equality probability is therefore at most q^(-|U|/2), yielding the product bound. Average dependency o(√N) makes the overhead subexponential. This is a maximum-path result; the edge-density assertion for these parity-coupled models already follows by toggling any outside dependency coordinate.

The root checked the odd quotient trace proof: conjugation of a monomial by generator j gives sign(−1)^(|A|−1_{j∈A}); all nontrivial monomial traces vanish except possibly the full odd-dimensional monomial. Frobenius orthogonality yields q²≥2^n for even n and≥2^(n−1) for odd n. A zero label-sum monomial is diagonal±1, so its square excludes kernel weights2or3mod4. These are necessary representation restrictions, not a density bound.

The Q6 fixed-count energy obstruction was checked mathematically: d²≥9d−20 for every integer degree gives energy≥1096 at132edges on64vertices. The released square-free witness attains it. Odd-face incidence counts force a3=210 and energy1104, so the exact odd-face and minimum-energy requirements are incompatible at that edge count. Its D=−4 does not obstruct the weaker asymptotic defect objective.

Packet11 fixes only the two run10 elaboration errors before adding five average-face corollaries. Their mathematical proof is direct: apply the weighted bound to the constant vector, then finite Cauchy–Schwarz. The exact deviation inequality depends on the total even-face count, whereas uniform operator/path bounds still require stronger pointwise control. Compilation is pending.

## 2026-12-04T20:51Z: support estimates, global moments, and prior-work audit

The root reviewed packet12. Pair weights invariant under opposite-corner exchange preserve the finite-sum bound. Taking weights to indicate an even face with both opposite vertices in A is valid because a vector supported in A vanishes on the discarded terms. Self-adjointness bounds the two-support pairing by either support budget; applying it to the masked output gives the minimum-budget squared norm after cancellation of its nonnegative energy. All support conditions stay explicit and the packet is unverified until its CI receipt passes.

The root checked the filled-direction family: its star link is a clique on the full direction plus all missing horizontal directions, with retained horizontal directions isolated. Every maximum star replacement exchanges the full direction for one missing horizontal direction, whose neighbor degree is exactly one less, giving zero energy change. Its signing is [[S,I],[I,−S]] with flat S, hence norm²=(n−1)²+1 while the constant-vector squared norm is n2^n. Symmetric difference with any odd-face graph and the verified odd-face lower edge bound prove the large edit-distance obstruction.

For invariant laws, finite normalized adjacency spectral measures yield one moment representation for all b_k; the collision error is bounded by C(k,2)/n. Positivity of adjacency entries does not remove negative spectral support. Even Lp roots are nondecreasing; taking suprema over laws preserves this, so the earlier infimum criterion reduces to the second-moment bound A2≤1/4. It remains a sufficient stronger target, not an equivalence to the density conjecture. The explicit phase construction has an ergodic twofold action by conditional iid zero-one reasoning and full-support phase shifts. Standard weak-mixing-product and ergodic-joining facts then justify the C4-preserving midpoint approximation. Its positive edge loss prevents an inference about the exact maximizing face.

The root fetched/read three archived w07 proof notes at their recorded blob hashes. Those notes already contain sparse regular strict-star positive-defect examples, a Q60 positive-defect example above half density, and growing superlinear-defect local optima. The new audit records those priorities. Their old computational checks were not rerun and no Lean receipt is imported. Our root theorem is still unproved.


## 2026-12-04T21:01:42.931565+00:00 — run12 repair, conditional asymptotics, and regular normalization obstruction

Run12 has exactly one elaboration error, `hij.symm` for a negated equality. The packet13 source changes only this expression to `Ne.symm hij`; the complete failed receipt is retained with zero accepted targets. The independent AverageAsymptotic source makes average-even-face=o(n²) an explicit hypothesis, then uses the verified squared deviation, squeezing, square root, and the exact cube cardinality. It does not infer that hypothesis from C4-freeness.

The regular-family proof has been read in full: parity selects one direction in each pair; the explicit missing perfect matching has at most one edge per face; link independence is bounded by k+1; every changed equal-cardinality star in a regular graph increases energy by2t. The gauge and matching perturbation give signed norm≥n−2, while odd-sign edit distance follows by the prior symmetric-difference argument. This obstructs local and fixed-count energy normalization, not global edge extremality or a fixed positive density excess. The Q8 search starts from a fully attributed immutable682-edge witness and retains exact formulations and a standalone checker; no feasible683 graph has been found.


## 2026-12-04T21:12:38.222301+00:00 — support bounds accepted and scoped new deductions reviewed

Run13 SupportBlock.lean fully compiled with56allowed audits and exact source SHA657c659dd8f9221e43b4622440c786b2cb657bf91d445befc7a3c661ddaef342. AverageAsymptotic has one composition/lambda elaboration issue; its correction adds Function.comp_def only. The full34-file raw artifact was checksum verified.

Reviewed the DHJ extremal-lift note: equal quotient fibers have distance≥3, making all translated star changes face- and degree-energy-independent; quotient objectives scale by fiber size. The elementary moment bounds squeeze normalized defect to1/8 when DHJ forces density to0. This is below-half and attributes earlier w07 results.

Reviewed the checkerboard-mixture barrier: new mixed faces have one outer edge and outer/outer faces have two adjacent edges, hence zero defect; normalized defect and mean-degree surplus average exactly. Zero-defect leaves supply at most sqrt(n)/2 surplus, regular negative-surplus leaves have defect≤n times deficit/4, proving the stated restricted n^(3/2)/8 bound.

Reviewed the Q8 neighborhood proof and source: critical-face old-edge sets are pairwise disjoint for one absent edge; a checked vertex cover for two clause families leaves a pairwise-disjoint collection of size exceeding the deletion budget for incompatible pairs. Proper4/5colorings then exclude5/6joint additions at deletion budgets4/5. This certifies a local≥13edit barrier only. No solver timeout is treated as nonexistence.

The invariant adjacency-operator note is independently reviewed: stabilizer-exchangeable Hilbert vectors give full strong Cesaro limits; these preserve, but need not have range in, the permutation-invariant subspace. Only after full convergence may the averages be squared. The exact finite diagonal correction yields2T²≤K² in lattice order, not arbitrary-vector quadratic-form order. The neighbor inequality yields TΘ≤Θ−Θ²/2 and only the familiar2/3density bound. The graphon example correctly shows K and T can fail to commute. This is a representation and consistency tool, not a new edge bound. The completed Q8 search packet has25verified hashes and explicitly records its invalid best candidate and all timeouts.


## 2026-12-04T21:35:32.311623+00:00 — conditional asymptotics verified; curvature-variance route reviewed

Run14 passed43audits and all29artifact checksums; the little-o face premise remains explicit. Read the new weighted-direction Lean body in full: nonnegative weights, edge symmetry and unit signs are the complete hypotheses. Pairwise correlation follows from the already checked self-adjoint flip pairing and two-path bound, then finite Cauchy and ordered/unordered summation give the normalized inequality. No C4-freeness is used prematurely.

Independently derived the curvature-bias theorem: square-freeness gives m_i+m_j≤q_ij. Positive-bias directions in the exact curvature class form an odd clique. The robust threshold argument and stronger sqrt-positive-bias weights give M³≤n(M+V), V=Σq(1−q), by two Cauchy inequalities. The cubic shift by sqrt(n) gives the explicit variance bound and only a conditional half-density conclusion. The finite checker now tests all0/1/2weights and the exact cubic independently.

Read the entire parity-complement proof: all same-parity star interactions are precisely the stated implications/negative clauses; equations for edge gain and energy agree after expansion. Its complete vacuity at minimum degree>n/2 is retained. The facet-cloning note is also reviewed: the intersection independent-set criterion and v≥K/2+|e0−e1| comparison are exact, and only first Fourier levels are bounded. The finite regular Q4 optimum genuinely loses2edges under either literal clone in every direction.

## Checkpoint at 2026-12-04T21:56:04.966694+00:00

Run15 is a whole-file failure: five diagnostics at four sites and zero accepted declarations. The checksum-verified raw receipt is retained. Root reviewed the exact Q3 clone obstruction and the all-dimension full-direction optimality proof for the regular paired-parity family. The Fourier estimates control fixed low orders and a thin high-order tail, and leave an explicit growing middle-order gap. The new conditional-curvature subcube-partition lemma is an ordinary proof with independent review pending; it makes no claim that arbitrary extremizers admit the required partitions. Current upstream main c16d58c64351b9e3b7738bf1b3793c8d71d05cfa has the same checker-tools and catalog blob identities as the pinned checker and no exact root proof file.

## Weighted/exact-class/variance candidate review at 2026-12-04T22:00:33.609589+00:00

Root read the new continuation statements and bodies. The exact-class theorem keeps C4-freeness and direction-constant curvature explicit. The measured-variance cubic has no unproved curvature hypothesis and measures its variance term directly. The graph edge-count specialization also keeps the hypercube-subgraph hypothesis. Corrections at all four run15 failure sites are recorded in a new packet, leaving the failed artifact snapshot intact. The corrected weighted source will be checked separately from the combined continuation so that any later elaboration error cannot be mistaken for acceptance of the whole continuation. Both sources have no sorry/admit/custom-axiom declarations on lexical inspection; kernel acceptance is pending.

## Directional certificate review at 2026-12-04T22:03:37.412432+00:00

Root reviewed the frozen directional theory, Q4 counterexample and residual-network uniqueness proof. Replayed the existing independent verifier on720 Q5/Q6 flows,244 larger-search flows and8 reference flows; all passed. Verified24 frozen hashes and byte-for-byte decompression of five large exact records. These are finite certificates and bounded negative searches, not an unrestricted defect theorem. Read the selector construction and exact formulas; it is expressly nonoptimal and is handled by conditioning on one coordinate. The recent Wang odd-face paper is now recorded with attribution and its restricted scope.

## Weighted receipt and finite/asymptotic curvature extension at 2026-12-04T22:22:39.137514+00:00

Run16 preserves a successful independent50-target weighted file and a failed69-target combined file; no declarations are accepted from the failed file. Root reverified all34 raw artifact checksums and the exact successful declaration set. Root read the12 new bounds: the finite cubic implies the explicit cube-root edge bound, while each asymptotic theorem keeps its measured-variance little-o or vanishing-average hypothesis. Empty graphs show why these are upper bounds, not convergence to density one half; a prior status sentence is corrected accordingly. The two continuation elaboration failures are repaired in a frozen new packet; kernel acceptance is pending.

## Joint normality, exact Q4 boundary, and product/curvature obstructions at 2026-12-04T22:31:04.329053+00:00

Root read both exhaustive Q4 C++ sources, checked normalized-face coverage and all pruning conditions, compiled with -Wall -Wextra -Werror and replayed both complete enumerations. Root also replayed the separate direct Q4/Q5 witness checker. All frozen hashes and both gzip-to-raw identities passed. The individual-direction implication is now disproved under both local normal forms; the finite total-defect theorem is confined to Q4. Root reviewed the regular-odd directional compression, the distinct star counterarguments, selector-block leaf formula, optional-site pressure decomposition, and odd-product exact transport/Cauchy bound. The product has explicit improving stars and a single improving horizontal direction; it is not a counterexample under the required normalizations. Conditional partition proof has passed independent review. Run17 remains pending. Root theorem remains one sorry.

## Accepted full curvature sources at 2026-12-04T22:35:32.207378+00:00

Run17 completed with both full-file exit codes zero. Root verified the exact packet source hashes, pinned checker/FormalConjectures/Lean compiler identities, all34 raw artifact checksums, and every one of150 request-matched axiom reports at its fresh nonce and exact file/line/column location. The69-target finite file and81-target extended file contain81 distinct audited targets. Both use only propext, Classical.choice, and Quot.sound. Incidental style-linter warnings remain in the exploratory concatenated files; there are no compiler errors. The conditional hypothesis is retained, and root completion is not claimed.

## Global extremal restrictions and exact scopes at 2026-12-04T22:54:17.063933+00:00

Root read the finite Q5/Q6 empty-face arguments and their published edge-count inputs, the two-block Fourier and direction-marginal stability proofs, the folded optimization proof, odd-substitution flattening, the arbitrary-cut H-minus-one inequality and its checkerboard improvement. Compared mandatory exact artifact hashes, verified packaged compressed/raw byte identity, and independently reviewed the hereditary positive-defect-clique/common-root-empty-rectangle computation. The structured Q5 search is not a global exclusion. Raw run17 axiom-audit bytes were restored separately from the independent 150-location replay; all34 original artifact manifest hashes now match on branch. No exact root proof, official checker pass or upstream submission.

## Exact signed-face candidate review at 2026-12-04T23:03:09.560010+00:00

The four-corner source defines empty/opposite via actual H.Adj on coordinate neighbors. Its graph pair identity requires distinct directions and no C4; the exact row-to-degree step also requires H≤hypercube. The geometric defect definition divides the ordered rooted sum by eight rather than silently equating different face conventions. The separate abstract pair obstruction is division-free before the final positive-denominator step. Both graph candidates retain the byte-identical accepted run17 prefix. A read-only receipt replay utility independently validated the prior mixed and successful artifacts without any writes inside the raw receipt. Run18 acceptance pending.

## Pointwise global replacements at 2026-12-04T23:10:53.661176+00:00

Root and independent reviewer checked the full-parent cylinder cut inequality, direct parent splice, killed-walk/Dirichlet consequence, arbitrary subcube boundary parity retention, positive-certificate bound, and pointwise codimension-o(n) facet conclusion. These are finite inequalities for actual global edge maximizers; neither a short certificate nor a density contradiction is claimed. Run18 is compiling the separate signed-face Lean packet.

## 2026-12-04T23:15:55.261867+00:00 — actual signed face energy and third-file failure

Run 47443531565 returned [0,0,1]; the first two sources established 84 distinct targets. The independent source failed at two natural/real finite-cardinality casts. The next packet uses the accepted 84-target prefix, introduces nine canonical-face targets and checks the revised four-target independent source separately. Neither packet checks the open conjecture.

## 2026-12-04T23:23:30.284458+00:00 — abstract pair bound compiled

Run 47445363268 returned exit codes [1,0]. Canonical counting had one failed filter-card rewrite. PositivePairCorrelation passed the four requested declarations; all 34 raw file hashes and all four location-specific axiom checks replayed. The next packet tests canonical counting again along with the global subcube replacement argument. The exact regular-odd construction shows that even an optimal graph within that restricted class can require 2(n−1)/3 bits to certify an open direction; its true density surplus vanishes.

## 2026-12-04T23:37:18.111266+00:00 — replacement checker receipt

For any globally maximal square-free H⊆Q_n, any coordinate subcube T, and any square-free cube competitor K, the formal inequality 2e_K(T)≤2e_H(T)+e_H(∂T) holds. The Lean proof constructs the two complementary parity-gated trial graphs, proves both square-free and compares their edge counts by global maximality. Run 47447475013 returned [0]. Every raw checksum and the location-bound axiom results were replayed. The original conjecture remains IN_PROGRESS with one root placeholder.

## 2026-12-04T23:38:45.905316+00:00 — coordinate sorting at exact maxima

In Q3 every maximum omits precisely one edge on each face. Two parallel copies of a horizontal edge cannot both be absent because they lie on a mixed face. Hence the union receiver of either layer sorting contains the whole transverse square, for every axis. More generally the receiver density averages at least ρ+(nρ²−ρ)/(2(n−1)); comparing the mean to the transverse extremal density yields the bad-axis and edit-distance bounds in COORDINATE_COMPRESSION_OBSTRUCTION.md. Using the stronger numerical upper bound 0.59088405 from Zhou et al., arXiv:2611.27284v2 (https://arxiv.org/abs/2611.27284), any sequence with liminf ρ≥1/2 has bad-axis liminf at least (0.625−0.59088405)/(1−0.59088405)>0.0833. The estimate concerns failed sorting, not an improved bound on cube density.
