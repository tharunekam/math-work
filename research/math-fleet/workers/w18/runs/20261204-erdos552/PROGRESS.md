# Erdős552(ii): verified research checkpoint

## Outcome and exact scope

The original cash-prize problem remains **unproved and undisproved**. This checkpoint contains eight supporting Lean modules with 73 declarations checked successfully. No root proof, official root-checker acceptance, submission PR, upstream merge, or prize claim is asserted. Worker status remains IN_PROGRESS.

The exact target asks whether, for every real c>0, infinitely many natural n satisfy

R(C4,K1,n) ≤ n + sqrt(n) − c.

The target was pinned from FormalConjectures commit9097e2f90e66d2f6244209cb1c07f7120d17ec53. The parent proof file is `proofs/Erdos552.erdos_552.parts.ii.lean`; no such submission has been prepared because the global argument is missing.

## Kernel-verified supporting results

The latest exact verified source commit is `4e082ebdf451618f61372b3502da95a1234d7dc0` on `tharunekam/math-work:research/math-fleet/w18`.

| Module | Checked declarations | Role |
|---|---:|---|
| W18Counting | 9 | Four-cycle/common-neighbor criterion; local and global two-path counts; minimum-degree Moore bound. |
| W18Regularity | 9 | Exact degree bands; regularity below d²; local and total degree-excess budgets. |
| W18Extension | 9 | At most two old neighbors in a diameter-two extension; quadratic lower bound on the number of new vertices. |
| W18Bridge | 12 | Exact star/complement thresholds; finiteness and monotonicity of actual graphRamsey; graph witnesses in both directions. |
| W18Defect | 9 | A²+E=D+J; exact local excess identity; regular defect degree; regular commutation and nonregular commutator. |
| W18Sidon | 11 | Strong-Sidon sum graphs, exact degree formula, and a conditional disproof from a uniform all-orders Sidon family. |
| W18AllOrders | 7 | Exact equivalence between the negation of the original infinitude statement and uniform dense C4-free graphs at all sufficiently large orders. |
| W18Saturation | 7 | Same-order maximal extension, preservation of the degree bound, exact saturated witness equivalences, and a three-edge path blocking every missing edge. |

The latest successful run is [CI47293627676](https://github.com/tharunekam/math-work/actions/runs/47293627676). All eight compiler commands returned 0 with no warnings. Every printed axiom list is contained in `propext`, `Classical.choice`, `Quot.sound`. The lexical screen found zero `sorry`, `admit`, custom `axiom`, or `native_decide`. Source hashes match the current checked-in files and the archived sources. Lean is4.33.1 (commit819816b2e0a3bf405af45ae5c7af2491d8f5bee6); Mathlib is0df444a360eaa60ab8c11dca51a86af692955474.

`verification/ci-run3-helper-receipt.json` gives every exact command, environment path, package commit, source hash, exit status, duration, and axiom check. `verification/ci-run3-artifact.zip` preserves full stdout and exact checked sources; its SHA256 is0e3f9dd4f72f5357ee121106f6249cf804f21bcb0e0d3f8d65cb343e98d37550. This is a research-helper kernel check, not the official OMA root checker.

## The remaining global obligation

`W18AllOrders.UniformDenseGraphs` says that there are natural constants c,N0 such that, for every N≥N0, a C4-free simple graph on Fin N has every degree at least Nat.sqrt N−c. The verified theorem

`W18AllOrders.not_erdos552ii_iff_uniform_dense_graphs`

proves that this property is equivalent to the negation of the exact original infinitude assertion. It establishes neither side. Therefore the remaining work is genuinely global: construct such graphs at every sufficiently large order, or prove that no fixed additive constant can work. A sparse family at prime-power orders cannot settle this obligation.

The Sidon module gives a sufficient construction route, but its all-orders family is an explicit, unproved hypothesis. It is not an axiom and has not been instantiated. The degree/excess and matrix modules give unconditional necessary constraints for any proposed counterexample graph.

For N=d(d−1)+1+r and excess e(v)=deg(v)−d, the exact local identity is

deg_E(v)+(d−1)e(v)+sum_{u adjacent to v} e(u)=r.

For irregular graphs the additional exact identity is

(AE−EA)(v,w)=(deg(v)−deg(w))(1−A(v,w)).

The original desired saving c corresponds to r/d approximately2c+2 through2c+4. Fixed-small-r classifications do not reach this range. Regularity, bipartiteness of E, and completion to a projective plane are not available assumptions.

## Recorded construction and reduction barriers

The following deductions are proved on paper, with assumptions and limitations in the named notes. Except for the extension barrier already in Lean, they are not presented as formal theorems.

- Pure extension of an intact diameter-two graph cannot add a small high-minimum-degree component. Vertex deletion from polarity graphs loses too much degree when the deletion/order-gap ratio is unbounded. Mixed replacement needs a quantified rebuilding budget. See `notes/CONSTRUCTION_BARRIERS.md`.
- General incidence structures require near-total reciprocity before symmetrization can preserve C4-freeness at the required density. Standard products, covers, and unrestricted random C4-free processes do not provide the needed all-orders graph family. Small deletion of an odd-order polarity graph leaves it C4-saturated. See `notes/GLOBAL_DESIGNS.md`.
- Genuine group-homomorphic relabeling, bounded-size trades across an unbounded upward gap, and target-affine collision repair do not yield a uniform Singer interpolation. Canonical lifts have an exact difference-set closure condition. Arbitrary nonlinear relabeling with an unbounded number of trades remains outside these obstructions. See `notes/SIDON_RELABELING_BARRIERS.md`.
- The inspected stability/completion theorems require edge closeness, full lines, exact orders, or transitive parallelism that the minimum-degree hypotheses do not imply. Naive deletion of excess points creates quadratically many short neighborhood rows, beyond the linear number of rows that may be discarded in the completion criterion. See `notes/STABILITY_COMPLETION_AUDIT.md`.

These are limitations of approaches, not a proof of the conjecture. The primary-source statements and conjectural boundaries are cited in the corresponding notes. Existing upstream reduction work and w07's numerical non-entailment certificate remain acknowledged and untouched.

## Operational state

The independent w18 claim is recorded in the agent-operations registry. Renew or transfer it only through fresh snapshots and the guarded planner. All source/research/CI changes stay on this worker branch. The submission fork and upstream main have not been modified by this research run. Continue the global argument from these verified lemmas; do not count additional standard helper lemmas as resolution of the root target.

## Subsequent global research: covers and sharp defect bounds

The Lean source hashes remain unchanged from the clean CI3 run. The following new results are paper proofs with independent mathematical review; the finite searches are reproducible computations, not Lean kernel certificates.

A C4-free q-fold cover of K_q has q² vertices and degree q−1. If such covers exist on an eventually bounded-gap set of integer parameters, the explicit fiber-deletion argument gives the all-orders graph condition: maximum forward gap B gives minimum degree at least floor(√N)−B−2. No bounded-gap existence theorem has been proved.

The characteristic-two construction xy=i+j on nonzero coordinates over F_Q gives covers at q=Q−1. For every Q≥8 these covers admit no completion by arbitrary permutation diagonal blocks while the fibers and off-diagonal matchings stay fixed. This is an infinite counterfamily to that automatic-completion step, although each graph still embeds in the larger field-Q polarity construction. Separately, deleting g full fibers from the ordinary field-q cover and retaining its surviving edges permits at most one added edge per vertex when 2g<q−5. The remaining minimum-degree deficit is at least g/4 for g≤q/2. These are specific route obstructions, not obstructions to arbitrary graph constructions.

Two independent bounded searches exhaust the cyclic-reflection subclass at q=8 and q=10. They agree on nonexistence in those two finite classes. Explicit graphs at q=4,5,6,7,9 were validated by checking every distinct pair's common neighbors. The q=10 result does not exclude arbitrary permutation covers or prove infinitely many failures. Sources, limits, hashes, and receipts are in experiments/ and notes/REFLECTION_COVER_SEARCH.md.

On the obstruction side, the exact matrix identities yield a variance/covariance inequality and then the sharper necessary condition S≥d−O_k(√d) at N=d²+2kd+1, where S is the average degree of the zero-codegree graph. Explicit conic/cap deletion graphs over every sufficiently large odd prime-power q realize d=q−k at those orders and satisfy S/d→1. Thus the leading coefficient is sharp, and excluding all sufficiently large d on this entire order sequence is impossible. These examples still leave the root's infinitely-many-parameters question unresolved. See notes/ODD_SLACK_SHARPNESS.md.

Next research must go beyond these sharp moment constraints, fixed-fiber completion, and simple deletion/repair. It must produce a global construction at all large orders or an obstruction covering arbitrary C4-free graphs, while preserving the exact original quantifiers.

## Product, quotient, and regular-defect follow-up

The natural tensor product of covers has unavoidable complete bipartite blocks. Even after deleting native edges and filling both diagonal classes arbitrarily, its degree loss satisfies C≥(a−2)(b−1)−binom(a−1,2); a=3 already forces C≥b−2. A separate pair count excludes bounded loss for many twisted products that preserve one factor projection. The a=2 case with unrestricted diagonal fillings, and constructions breaking both projections globally, remain outside those bounds.

For the multiplicative-quotient field recipe, fixed nontrivial subgroup size forces the retained number of fibers to be o(Q), by an explicit reduction to the triangle removal lemma. In fixed characteristic, published tricolored sum-free bounds give a power lower bound on subgroup size. If subgroup size is unrestricted, a precise Weil-character estimate realizes every finite cyclic reflection array. This is an equivalence of representations and does not establish the array's nonvanishing constraints. These follow-ups close specific proposed shortcuts while leaving arbitrary permutation covers unresolved.

An explicit characteristic-two graph on F_q²\{0}, adjacent when u₁v₂+u₂v₁=1, is q-regular and C4-free with defect graph (q+1)K_(q−1). Its exact characteristic polynomial demonstrates infinitely many feasible regular linear-defect spectra. Conversely, if a t-regular graph at N=t²−s+1 has a defect graph that is a union of cliques, then t−s+1 divides (s−1)(s−2); for fixed s≥3 this forces t≤(s−1)², and s=1 is excluded by parity. This is a classification of that additional defect structure only.

All new results in this follow-up are paper derivations, not new Lean checks. References and complete hypotheses are in the four new notes. The original 66-declaration verification and all seven source hashes remain unchanged.

## Binary doubling and defect geometry

The b=2 factor in a tensor construction now has a separate global pair count (see `notes/BINARY_PRODUCT_COMPLETION.md`). For a twofold K₂ factor and an arbitrary b-fold K_b factor, filling the missing matchings without changing any original edge is impossible for b≥7; at b=7 equality would give a 3-regular graph on 49 vertices. More generally, keeping the final deficit bounded requires replacing a linear number of original incidences at some vertex as b grows. For b=3 an explicit valid completion is checked by direct graph enumeration. This obstructs limited tensor repair, not arbitrary doubled covers.

Matching deletion in the q-regular C4-free symplectic graph on q²−1 vertices produces real graphs of minimum degree at least √N−1 whose defect neighborhoods contain arbitrarily large independent sets. A separate explicit matching yields an E-nonadjacent pair with exactly q−1 common E-neighbors. An E-edge can have no common E-neighbor even with both endpoint degrees large. The paper proof and eleven finite validation cases are in `notes/DEFECT_GEOMETRY_COUNTERMODELS.md` and `experiments/defect-structure-checks.json`.

Saturation remains a meaningful restriction: every finite witness can be extended on the same vertices to an edge-maximal C4-free graph without reducing its minimum degree. Graphs obtained by removing a matching are not such maximal witnesses. The new counterexamples do not rule out a structure theorem after this extension. These are paper results; the certified Lean count is still 66 and the root remains open.

## Saturation formalization under verification

The eighth module, lean/W18Saturation.lean, supplies seven proposed supporting declarations: same-order maximal extension, per-vertex degree preservation, saturated witnesses for the Ramsey inequality and all-orders equivalence, and the characterization by a blocking three-edge path across each nonedge. The full source contains no placeholders. Its kernel verdict is pending; 66 checks on the original seven modules remain certified. This is not a root proof.

## An edge-maximal counterfamily and regular-cover exclusions

For every binary field size q≥8, simultaneous column switches produce an *edge-maximal* C4-free graph on q²−1 vertices of minimum degree q−1, with q(q−4) distinct vertices hosting q−2 independent neighbors in the defect graph. Even after removing o(N) defect vertices, the defect neighborhoods cannot all have bounded independence number. The proof counts edge-disjoint three-step paths through column matchings; `notes/SATURATED_SWITCH_COUNTERMODELS.md` includes the proof and scopes. Exhaustive adjacency checks at 63, 255 and 1,023 vertices independently verify C4-freeness and maximality, testing 506,819 missing edges in the largest case. This rules out an otherwise plausible saturation-to-clique-geometry inference. Maximum edge count, and structure up to repairs, remain separate possibilities.

The exact group-voltage search found no C4-free regular-deck q-fold cover of K_q at q=7 or 10. At q=10 both C10 and D10 were exhausted (all 45 normalized row patterns per group); the group classification covers every order-ten group. Nonregular permutation covers and bounded-gap families are not excluded. The q=8 elementary abelian positive control and finite witnesses for C5, C6 and S3 have direct graph checks. There is also an abelian missing-flux identity and a determinant-label obstruction for points in F_Q². Full details in `notes/REGULAR_VOLTAGE_COVERS.md`; sources and machine-readable results in `experiments/`. These computations are not Lean certificates.

The root is open. The separate saturation-module Lean CI is running on source b7335d4467b44db6e7b1f8f7d3b0c794f8c77020; this checkpoint changes no Lean sources.

CI run 47293175037 checked the original seven modules and identified one elaboration error in W18Saturation at line 154 (predicate inference in the maximality argument). The compiler log and machine receipt are retained. The new source applies maximality directly with the typed supergraph inclusion; a fresh kernel run is required before claiming the eighth module.


## Latest verified result and remaining obligation

All eight modules passed in run 47293627676 at source commit 4e082ebdf451618f61372b3502da95a1234d7dc0. The 73 axiom prints, all zero exit statuses, package pins, exact commands and stdout are preserved in `verification/ci-run5-artifact.zip`; its SHA256 is f22ec3f5b45e3891dab2ff3d8e9afa9e13e53dc765c7d0f216be6e40d9231da3. The new Lean theorem says the negation of the exact root is equivalent to finding, at every sufficiently large order N, a *saturated* C4-free graph of minimum degree at least floor(√N)−c for one fixed c. Saturation means every nonedge closes an existing three-edge path. Existence of those witnesses, or an unrestricted obstruction to them, remains open.

Two new saturated graph families disprove the proposed universal bounds on common neighbors in the defect graph: one has a defect edge of codegree zero between high-degree endpoints; in the other, an E-nonedge has at least 2(q−4)/3 common defect neighbors. See `notes/SATURATED_DEFECT_SWITCHES.md` and the six independent finite graph checks. The two conclusions refer to different graph families.

For any two near-square witnesses of orders n=αN and N, under *any* vertex injection, net old-edge removal has leading term (1/2)α^(3/2)(1−√α)N^(3/2) for fixed 0<α<1. For a one-vertex-at-a-time all-orders construction, the cumulative net deletions through N equal (1/6)N^(3/2)+O_C(N). Thus any successful all-orders construction must rebuild substantially or construct witnesses independently. The proof in `notes/ALL_ORDERS_EDIT_OBSTRUCTION.md` does not assume maximality, symmetry, or regularity. A separate symmetry argument in `notes/HIGH_SYMMETRY_COVERS.md` excludes bounded-gap parameters for fiber-preserving 2-arc-transitive covers; having this symmetry is not necessary for the root.

The last exact upstream main file check is in audit/UPSTREAM_REFRESH.json. No root proof, official acceptance, submission, merge, or prize claim is recorded.

## Generation 2: same-order repair localization and non-maximizer family

`notes/SAME_ORDER_REPAIR_LOCALIZATION.md` proves a general low-path exceptional-degree bound and a spectral support bound for any edge-nondecreasing repair, independent of regularity and valid under arbitrary relabeling. For robust graphs with minimum three-path count Δ−O(1), any o(d)-edit-degree repair must touch 1−o(1) of all vertices. The explicit polarity deletion graphs at q²−1 (q=2^a≥8) have degree q−1 or q, are robust and saturated, and admit no edge-increasing single-vertex rewiring even with unbounded edit degree. Yet they have a feasible q-regular competitor gaining q/2 edges, and an explicit two-center exchange gaining one edge. This rules out a local recognition shortcut, not a theorem about global constrained maximizers. Exact independent finite checks for q=8,16,32 test every vertex's one-center clique obstruction and every nonedge's three-path count. Source and results are in experiments/. All eight Lean helpers and their previous 73 verified declarations remain unchanged; no new formal theorem or root acceptance. No bounded-gap construction was established.

## Generation 3: center-supported geometric rigidity

The new paper theorem in notes/CENTER_SUPPORTED_RIGIDITY.md establishes that any C4-free replacement of the prior explicit polarity deletion family with minimum degree q−1, whose edit graph has a vertex cover of t centers and q>4t+5, embeds back in the full polarity graph by a replacement of at most t points. Saturation gives equality with the induced host. This permits arbitrary per-center edit degrees and arbitrary relabeling. The proof uses a rank-based noncollinear secant bound, a pencil plus extra-line transversal argument, and the injective polarity matching between two new centers' neighborhoods. Consequently at least q−2t vertices retain degree q−1, so a q-regular competitor needs at least ceil((q−5)/4) centers under every relabeling. Edge gain is at most k+ex(k,C4) for k<=t restored points, so gaining q/2 edges requires Omega(q^(2/3)) centers. Exact independent finite enumeration tested seven center sets at q=16,32, including 208 large maximal defect cliques and 3217 eligible nonadjacent pole pairs (see raw output for per-case counts); all passed. The count of 73 kernel-checked supporting declarations remains unchanged. This is a restricted geometric rigidity theorem, not the required global constrained-maximizer classification or an all-orders construction. No root checker acceptance or upstream submission.


## Generation 4: irregularity of genuine constrained global edge-count maximizers

The paper theorem in notes/SUBFIELD_DELETION_GLOBAL_EXTREMIZERS.md constructs C4-free graphs at N=q²−1 with minimum degree q−1 and e=qN/2+(s−2)(s²−1)/2, for binary q containing a subfield of order s>=4 and q>=s²+s−1. For q=s³ the surplus is asymptotic to q/2. Since any graph at this order with minimum degree at least q is q-regular by two-path counting, every actual edge-count maximizer subject to minimum degree q−1 is necessarily irregular, with minimum q−1 and maximum q+1 or q+2. This directly restricts genuine unrestricted global extremizers rather than only local optima or saturated witnesses. The q-regular competitor from generations 2 and 3 is not an edge-count maximizer even among induced polarity graphs. The exact retained degree histogram and the edge count have two paper derivations; five independent finite incidence checks cover q=8,64,256,512, including exhaustive surviving two-path checks for q<=64. The raw receipt and reproducible source are under experiments/; the workflow receipt matches the independent local output byte-for-byte. All 73 previous Lean declarations and their source hashes remain unchanged. No new kernel proof, external agent review, or all-orders construction; the full root remains IN_PROGRESS. Future global extremizer analysis must allow irregularity at this infinite family of orders, using the nonregular identities rather than regular-defect spectra alone.


## Generation 5: global weighted degree rounding and exceptional degree counts

The paper theorem in notes/WEIGHTED_DEGREE_ROUNDING.md uses the exact nonregular A² identity and degree-excess budget to establish a weighted positive-degree-class inequality for arbitrary C4-free graphs meeting a fixed lower degree band. At N=b²-H with H=Theta(b) and minimum degree at least b-C for fixed C, any graph of mean at least b must be b-regular for sufficiently large b; this is an average-degree theorem and does not assume min degree b. At N=q²-1, minimum degree q-1 and mean at least q, the degree-(q+2) class has at most q vertices, with an exact tradeoff between that class and total surplus, and the global edge surplus over qN/2 is at most N(sqrt(8q-12)-1)/(2(q+1)) for q>=23. The prior subfield witnesses give Omega(q) lower surplus, so the gap is now O(q^(3/2)) versus Omega(q). The nonregular commutator gives additional forced defect crossing incidences around exceptional vertices. An independent exact-integer experiment exhausts 33,866 labeled graphs on 2 through 6 vertices, checks 8,596 C4-free graphs and 12,263 weighted thresholds, scans 1,047,540 incidence inequalities, and directly checks six binary-field graphs. Remote Node output matches the original exact output. This is not a kernel certificate and literature novelty is not claimed. The 73 Lean declarations and their hashes are unchanged. No global min-degree obstruction or all-orders construction, root verdict, or submission.


## Generation 6: additive deletion rigidity and linear surplus obstruction

The paper theorem in notes/ADDITIVE_DELETION_RIGIDITY.md classifies the binary additive-subspace deletion route for N=q²-1 and min degree q-1: feasible deleted affine nonzero points are either collinear or exactly a subfield plane with determinant in the subfield, and every positive surplus is (s-2)(s²-1)/2<q/2. For any integer C>=1 the same additive model, with arbitrary absolute deletion choices and optional pole removal, satisfies e(H)-qN/2 <= (C+1)q under min degree q-C. The direction kernel argument forces a heavy-direction dichotomy: at most C+1 heavy directions or a subfield plane. The exact finite program checks all 2161 small subspaces and 1100 deterministic sampled subspaces (including coordinate subfield controls), with 12696 feasible parameter instances over four loss values and two pole choices. It directly counts removed neighbors and optimizes over admissible absolute deletion sets; independent remote output matches the exact local hash. This closes the additive interpolation shortcut, not unrestricted global maximization or nonlinear constructions. All 73 previous Lean declarations and their exact source hashes remain unchanged. No independent external-agent review, new kernel proof, root verdict, or publication.


## Generation 9: translated coset obstruction and arbitrary nonlinear subfield intersection rigidity

The paper theorem in notes/TRANSLATED_AND_NONLINEAR_DELETIONS.md covers arbitrary non-origin binary additive cosets, distinct from generation 6's origin subspaces: at N=q²−1 and minimum q−C, at most one direction has kernel size>C+1, giving surplus <=(C+2)q/2. At C=1 at most one represented direction has size>=2, and every feasible translated coset has strictly negative edge surplus. A second theorem bounds arbitrary deletion-set intersections with embedded near-square graphs: either U is entirely deleted or |D∩U|<=|U|−(s−L)(s−L−1)−1 if minimum degree in U is s and each retained vertex loses at most L neighbors. At quadratic field extensions this bounds intersections with self-polar Baer subplanes by O_C(s), and with symplectic affine subfield planes by (2C+3)s−(C+1)(C+2)−2, without any linearity assumption on D. Arbitrary nonlinear subsets of a single proper symplectic subfield plane therefore cannot give superlinear surplus, with O_C(q^(3/4)) at square extensions. The exact local experiment checks 23,223 translated cosets (21,771 exhaustive at q=4,8; 1,452 sampled at q=16,64), 90,417 feasible loss/pole instances, and 232 sampled nonlinear subsets (263 feasible instances, 145 satisfying the nontrivial bound). All passed. Sources, raw output and hashes are recorded; no new Lean certificate or independent external-agent review. All 73 prior kernel checks remain intact. No global min-degree obstruction, root verdict, or publication.


## Generation 11: nonlinear cap construction at fixed loss two

At every binary cubic order q=s^3 with s>=4 a power of two, the cap of s-1 quotient K-cosets in F_q/F_s constructs a C4-free induced polarity-host witness at N=q^2-1 and minimum degree >=q-2 with edge surplus (s-1)(s(s-1)^2/2-1)=(1/2+o(1))q^(4/3). This is genuinely superlinear and supplies a lower bound for global constrained maximizers at fixed loss >=2. The previous linear bounds applied to narrower additive or single-subfield deletion classes. The unrestricted weighted upper bound is O(q^(3/2)) at fixed loss 2. The same exact affine deletion set cannot be padded by enough safe absolute rays at loss 1 for s>=8; only s safe extra rays exist and s^2-s+1 are needed. The s=4 finite exception has 28 safe rays. Full proof: notes/NONLINEAR_CAP_DELETION.md. Local exact independent degree enumeration at q=64,512,4096 gives surpluses 51,1365,26985; 15,013,824 affine incidence checks across three configurations. Root remains IN_PROGRESS: no bounded-gap sequence, no exact root proof, no official checker or upstream PR. No new Lean declarations; preserve all 73 prior checks.
