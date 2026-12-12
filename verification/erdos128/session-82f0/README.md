# Alternate-heavy donor interval extension

This packet studies the remaining independence-threshold interval for
W9061604's 13-vertex alternate-heavy donor. The original source is pinned at
`cab699ae1168696a0bef6ff3be234429737df6b2`, under
`research/math-fleet/workers/w9061604/vega16/f-only-donors/`.
The original donor, finite maps and certificate work retain W9061604's credit.
W9061605 retains the registered 16-vertex root integration. The independently
verified 14-vertex result on PR #588 is a separate theorem.

## Exact scope

The graph has 28 undirected edges on original labels
`[1,2,3,4,5,6,7,8,9,10,11,12,14]`, the set encoded by mask 24574.
The designated heavy set is `{1,2,3,4,5,6,7,9}`. We consider arbitrary
nonnegative real weights of total mass one and assume every independent set
has mass at most a specified threshold `alpha`. The desired half-weighting
`t` satisfies `0 ≤ t i ≤ w i`, total mass `1/2`, and ordered edge energy at
most `1/25`. There is no ordering or symmetry hypothesis on the weights.

The rational certificates permit heavy mass at least `1/2`. The binding to
the original `ImageRegion (3 : Fin 4)` preserves its stricter heavy-mass
condition `> 1/2` and its zero-weight condition outside the occupied image.
The original donor type uses `Fin 14`; its coordinate zero is omitted in the
13-coordinate calculation and restored with weight zero afterward. Original
label 14 is represented by `Fin 14` coordinate 13.

The original `SparseOn` type already assumes independent-set mass at most
`2/5`. The new endpoint keeps its stronger bound explicit in the domain:

```lean
SparseOn true (fun w =>
  ImageRegion (3 : Fin 4) w ∧
  ∀ a : X → Bool,
    (∀ i j, a i = true → a j = true → ¬ donorRel true i j) →
    (∑ i, if a i then w i else 0) ≤ alpha)
```

Thus a result at `9/25` or `3/8` does not discharge the unrestricted `2/5`
donor obligation. The separate `D1Transfer.lean` candidate transfers the new
endpoint through exactly the original table rows 2, 3, 5 and 6. It explicitly
retains the stronger independent-set bound on the pushforward weights.

## Proof structure

Each branch divides the weight region by an explicit linear inequality.
The two children use opposite weak inequalities, so finite case analysis
covers the entire original region, including boundaries.

Within a leaf, each candidate half-weighting takes full weight on a subset,
zero on another subset, and the remaining half-mass at one pivot. Exact
nonnegative combinations of the region's linear facets establish that this
pivot amount lies between zero and the available pivot weight. These are
capacity proofs, not extra assumptions.

The packet assigns positive rational weights `lambda_j` summing to one to
the feasible half-weightings. An exact quadratic identity writes

```text
mass(w)^2 / 25 - sum_j lambda_j * energy(t_j)
```

as a sum of nonnegative facet products and nonnegative coordinate products.
The square extension also permits nonnegative rational multiples of
`(sum_i c_i * w_i)^2`. Square normals are never inserted into the capacity
constraints. The identity implies that at least one feasible half-weighting
has energy at most `mass(w)^2 / 25`.

Python exact-rational checkers replay the coefficient identities before
source generation. The generated Lean sources separately prove the
identities over the reals using ordinary tactics and prove each
nonnegativity statement. Their trusted conclusion is determined by strict
Lean compilation, exact-type checking, allowed-axiom audits and fresh
independent kernel replay, not by the Python result alone.

## Milestones and evidence

| Threshold | Exact rational evidence | Formal integration state at this checkpoint |
|---|---|---|
| `71/200` | Original immutable certificate | Original baseline |
| `5/14` | Original r-leaf verifier; 2 leaves, 15 feasible halves | Authenticated conditional donor PASS in run 48906645456 at source `d3269698465fda3af863b68e7eef1db4b3a0fa01`: 10 strict compiles, 10 fresh kernel gates, independent literal type and five named allowed-axiom checks |
| `9/25` | Unchanged original r-leaf verifier plus independent matrix check; 11 leaves, 54 halves, 868 facet products | Authenticated conditional donor and exact four-row transfer PASS in run 48908235280 at immutable source `17115afafa14c4e4b5b6dc5b5a0cf042492e3796`: 20 strict compiles, 20 fresh kernels, three independent exact contracts and 18 named axiom audits |
| `3/8` | Original r-leaf packet with 398 leaves; separate square packet checked by both vector and matrix methods | Expanded compressed leaf3 passed three strict compiles, three fresh kernels and its literal conditional type in run48909571684. Complete QFull remains uncompiled; Compact is the primary next route |
| `2/5` | Both unchanged full-domain rational checkers accepted all 1,694 leaves, with no external halfspace or ordering premise | Full donor exact rational PASS; Compact Lean formalization remains pending and the registered target is OPEN |

The preferred compressed `9/25` packet has SHA256
`ac22e4d3156424eee6521473cf9acb83f2b0ebebbce1fab731c6dccbd9194321`.
Its repaired 14-module source totals 220,820 bytes. The compressed `3/8`
square packet has SHA256
`977f46ed716f665459aeb2e9f92d0bbd3fb72d6d2f933bd9067c45155be58e80`.
Its 134 leaves use 1,333 feasible halves, 9,704 facet products and 471
squares. The 137 generated modules total 5,312,298 bytes. These multiple-file
research proofs do not establish compliance with a future registered
single-file submission's size or syntax rules.

The compression changes rational mixture and product coefficients only
after complete exact verification. Graph data, branch inequalities, half
masks, pivots and capacity duals remain unchanged. Original packets and
their source snapshots remain archived.

The positive weighting in `review/new-domain-positive-example.json` has
maximum independent-set mass `7461/20800`, strictly above both `71/200` and
`5/14` but below `9/25`. It shows that the proposed `9/25` domain includes
actual new weights. The separate `3/8` example has maximum independent-set
mass `1923/5200`, above `9/25` and below `3/8`.

## Verification and reproducibility

`inputs/manifest.json` pins the original graph, maps, verifiers and Lean
modules. `compression/` contains the preferred exact packets and independent
reports. `milestones/` preserves original larger packets and the explicitly
partial `2/5` search. `generated-*.json` binds generated sources to the exact
packet and generator. `q-full/` and `q-prototype/` are separate from the
current r-leaf modules. Their sources are explicitly uncompiled until a
matching hosted receipt says otherwise.

For example, regenerate the preferred r-leaf source in a fresh directory:

```sh
python verification/erdos128/session-82f0/generate_lean.py \
  --certificate verification/erdos128/session-82f0/compression/alpha-9-25-common-grid.json \
  --output regenerated/E128Session82f0 \
  --receipt regenerated/receipt.json
```

The harness freezes every source by commit, Git blob, byte count and SHA256.
It compiles the four immutable original support modules before the new
proof, then checks a separately written literal theorem type. It records
stdout and stderr as raw separate byte streams and runs a fresh standalone
`leanchecker` on every module. The pinned environment is Lean 4.33.1,
FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

Earlier strict failures and their source-bound diagnostics are retained in
`harness/failures/`. The first leaf of the sequencing-repaired `5/14` source
passed strict compilation and fresh kernel replay in run 48902164689. That
run stopped on the second leaf's unused-premise warning. The next run checked
both repaired cells and their assembly, then stopped on four finite-index
normalization goals in the donor binding. Two subsequent narrow repairs
normalized literal bit tests and Fin indices, then used `ring1!` in exactly two
identities. Run 48906645456 completed every endpoint gate. The authenticated
receipt and all raw command streams are in `harness/receipts/48906645456/`.
Only `propext`, `Classical.choice` and `Quot.sound` occur in the five named
axiom lists. Every premise and coefficient is preserved, and all strict gates
remain enabled.

No entry in this packet asserts a full Erdős 128 proof, registered stock
acceptance, or upstream filing eligibility. Those require their own exact
target and publication checks.

The latest binding repair uses the stock pinned `ring1!` tactic only in the
two remaining identities, to recognize definitionally equal Fin atoms. The
complete LEFT numerical candidate at `2/5` is archived under
`search/conditional-left-82f0/` with its exact additional premise and an
explicit dual-check receipt. It cannot be used as an unconditional
certificate.

The complete LEFT candidate at `2/5` passed both independent conditional
Fraction checks: 733 leaves, 19,194 capacity duals, 9,597 half instances,
46,802 products, 4,506 squares and 123,877 symmetric-matrix entries. The
receipt and exact checker/import dependencies are preserved with the extra
halfspace explicit. The RIGHT region remains open. Bounded pruning, literal
cover and richer-square experiments are retained as nonclosing search
evidence, without an impossibility claim.

The separate compressed square-leaf integration packet is in
`q-prototype-compressed/`: one actual leaf, all seven branch premises and four
nonzero squares, totaling 38,247 Lean bytes. Its source is not yet compiled.
`q-verification-plan.md` describes the conditional prototype gate and a possible
source/object-bound parallel verification of the full 134-leaf tree. The
reviewer's separate `Compact` route addresses source size through ordinary
definitions and proved soundness; it does not alter D1 or QFull.

The conditional LEFT certificate now also has a smaller exact archive under
`compression/conditional-left-face.json.gz`, with both conditional checks
passed on all 733 leaves. It changes 470 leaf coefficient vectors and retains
263 unchanged. The stopped RIGHT cache preserves 708 independently checked
conditional leaves and four explicit open paths. Three first-batch frontier
cells (00, 01 and 03) are separately checked; the fourth was intentionally
interrupted and repartitioned into seven nested open paths. Frozen registries,
requests, exact archives and the observed interruption are preserved under
`search/frontier-batch-01/` and `search/frontier-batch-02/`. These partial
results do not constitute a complete 2/5 certificate. Active node caches and
unfinished cell outputs are excluded from this checkpoint.

The 9/25 raw acceptance archive is `harness/receipts/48908235280/`. All 18
named audits contain only subsets of `propext`, `Classical.choice` and
`Quot.sound`; the exact row enumeration uses only `propext`. Both the donor
and transfer contracts retain the extra 9/25 independent-set restriction.

All seven second-batch frontier subtrees have now completed and passed their
conditional exact checks (100 leaves in total). The hash-bound grafter assembles
a full 2/5 candidate with 1,694 leaves, 1,693 splits and depth 31. Both the
pre-compression and final coefficient-compressed packets are archived under
`search/full-2-5/`; their complete root split discharges the earlier external
LEFT/RIGHT assumptions. The packet has no ordering premise. Fresh full-domain
replay is still pending at this checkpoint, and the full donor has no Lean
acceptance. The active verifier output directory is excluded from staging.

## Full donor exact rational milestone

Both unchanged full-domain checkers accepted the final 2/5 packet, SHA256
`41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943`.
The fresh run used no appended halfspaces and no ordering assumption. It
checked 1,694 q leaves, 1,693 splits, 110,148 product multipliers, 22,172 half
instances, 44,344 capacity duals, 10,976 squares and 286,286 symmetric-matrix
entries. Both processes exited0 with empty stderr (vector101.319s,
matrix402.623s). Exact commands, stdout, stderr and source bindings are under
`search/full-2-5/verification/`; receipt SHA256 is
`284ec6d32019bac516e5f214bb2191f5168b8a88316aab109adf8e383ebb9f2a`.
This supersedes the earlier pending full-domain replay status. It is exact
rational support for the full donor domain, not a Lean proof or registered
stock acceptance. The registered target remains open.

The isolated expanded q leaf3 also has an authenticated support receipt under
`harness/receipts/48909571684/`. All seven branch premises remain in its literal
contract; it does not establish the complete3/8 donor. Its Cell compiled in
44.33s and kernel-replayed in10.39s, with a27.16MB object (9.08MB zipped).
Compact is therefore the primary next formalization task. The separate
`CompactSelection.lean` draft and Capacity source review are explicitly
compile-pending; they are not counted as accepted theorems.

The first Compact conditional prototype is now frozen under
`lemmas/E128Session82f0/Compact/`, with exact data and source bindings in
`review/compact-checker/`. Eight Lean modules total40,664 bytes. The integer
data reconstructs every one of the selected leaf's79 products,7 halves,4
squares,14 duals and28 rows, with all169 scaled residual entries matching
the independent rational computation. It imports only the accepted prototype
Definitions, not the expanded Cell theorem. All28 facet premises remain in
its endpoint; the independent literal contract will change only its import
and final theorem invocation. Strict compilation, fresh kernels and named
axioms remain pending for this generic checker.

The first Compact run48911839120 strictly compiled and freshly kernel-checked
the accepted Definitions and the new CompactSelection helper. It stopped in
Algebra.quad_const: simplification had not rewritten the matrix-valued outer
product argument, so the following rewrite did not match; two simp entries
were also unused. The exact diagnostic and complete source/environment binding
are archived under `harness/failures/48911839120/`. The narrow repair proves
the outer-constant function equality explicitly before applying quad_outer.
Every theorem statement, certificate datum and other proof is unchanged; all
strict gates remain enabled. The repaired Compact endpoint awaits a new frozen
run, and Tree/Domain helpers are excluded from that immediate retry.

The six-file leaf-simplification experiment archive records a grid10000 MILP
with a30-second timeout and no incumbent, without an impossibility claim. A
different slack-maximizing LP followed by exact RREF produced a smaller leaf28
replacement and passed both conditional rational checks on its unchanged path.
The canonical full packet remains unchanged. These experiments do not assert
a new full-domain or Lean result.

## Universal helpers and exact encoding research

The narrow Algebra retry is frozen at source `ffdc6d83`, activation
`3ee3e97a`, and actual run 48913659643. Its literal conditional leaf contract,
data, runtime and strict gates are unchanged. It does not include the two
new universal helpers.

`Compact.Tree` checks both signed children at every split, appending each
branch row after the existing rows. Its generic soundness statement uses
only the starting system. `Compact.Domain` retains the original graph and
full 2/5 independent-set bound and exports the original donor predicate only
under an explicit complete-core hypothesis. The independent source review
checks all 21 base rows, 28 edges and append-last conventions. Both helpers
remain compile/kernel pending; no complete core data or full Lean donor
proof is asserted by their inclusion.

The reversible basis-weight encoding experiment reconstructs all 1,694
original coefficient vectors exactly from zero-residual equations, mass and
free variables. Selecting basis encoding on 504 leaves reduces only the
unsigned-varint weight payload from 547,231 to 257,061 bytes. This excludes
geometry, capacities, tree/path data, decoding source and text encoding,
and gives no full-source-cap or kernel-runtime result. The compressed 8 MB
research report and exact source dependencies are preserved by
`review/basis-weight-staging.json`. The canonical certificate is unchanged.

The Algebra retry, run 48913659643, passed strict compilation and fresh
kernel replay for Definitions, Selection and Algebra. It stopped in
Capacity.lin_affine40 with the single error `simp made no progress`. The
next narrow repair applies lin_sub directly to the explicit functions, then
uses the explicitly instantiated lin_smul and lin_const identities. The
full theorem statement, every certificate datum, all other Capacity proofs
and the other seven modules are byte-identical. The authenticated three-module
prefix and raw failure are preserved under `harness/failures/48913659643/`.
The repaired endpoint and both universal helpers remain compile-pending.

## Integer reconstruction probe

`ReconstructArithmetic` contains ordinary integer fraction-free elimination
and back substitution. `ReconstructProbe` states the exact original leaf 28
value equality for 91 coefficients using ordinary kernel evaluation. Its
inputs, expected denominator and numerator array are bound by
`review/bareiss-probe-staging.json`; this arithmetic-only gate has no real
weighting conclusion and does not establish full-domain acceptance.

The separately reviewed `Reconstruct` adapter builds the residual-zero
equations and assigns reconstructed coefficients to the original geometry.
Every resulting leaf must still pass the independent CheckLeaf proposition;
a failed reconstruction returns denominator zero and cannot pass that check.
The adapter is compile-pending and is excluded from the immediate arithmetic
probe closure. The original canonical certificate remains unchanged.

The decoded basis report was retired only after exact equality to its
lossless archived gzip and its durable source checkpoint had been verified.
The gzip and its hash remain in the repository; the cleanup record is
`review/basis-raw-retirement.json`.

A separate vertex-coefficient experiment constructs unique exact coefficient
vectors for all 1,694 leaves under the same paths and retained capacity duals.
Its candidate SHA256 is
`c8e077ab4a307349f6fe6da8dc02903334de969418cebc823b5cbe8bfd4df9c2`.
The compressed packet and reconstruction report are preserved through
`review/vertices-staging.json`. Both full-domain checker processes are still
running at this checkpoint; their active output directory is excluded. This
candidate is not substituted for the accepted rational baseline, and it has
no Lean or full-domain acceptance receipt yet.

The independent Reconstruct source review is now archived under
`review/compact-checker/full-domain-reconstruct-review.json`. The audit-only
record of retiring a duplicate accepted 9/25 downloaded ZIP is separate from
all runtime and request dependencies; its durable raw receipts and source
bindings remain preserved.

## Reconstructible vertex packet: full rational checks passed

Both unchanged full-domain Fraction checkers accepted the separate vertex
packet c8e077ab, with no orientation or appended halfspace assumptions. The
raw seven-file receipt closure is `search/full-2-5/vertices-verification/`,
with receipt SHA256
`d7d9c8170fe4ef6ce63186944ff113a6e161a431d1bcd24d3482b432aceeb02c`.
It covers all 1,694 q leaves and 1,693 splits at depth 31: 98,746 products,
21,501 half instances, 43,002 capacity duals, 10,422 squares and 286,286
symmetric entries. Vector and matrix checks exited zero with empty stderr
in 96.321 and 381.790 seconds. This supersedes only the candidate's pending
rational status. Its Lean proof remains pending, and the original accepted
rational baseline is preserved unchanged.

Run 48914512369 accepted the first four Compact modules with strict compile
and fresh kernel checks, including Capacity. It then rejected Half's two
real-valued definitions that required noncomputable annotations and one
failed simplification of low/high linear targets. The narrow repair adds
those annotations, the directly dependent halfTotal annotation, and explicit
linearity equalities. Every mathematical statement, defining expression,
certificate datum and integer checking rule is unchanged. The next strict
conditional endpoint gate remains pending; no lint or axiom gate is relaxed.

The independent arithmetic-only probe is running as 48915044202 against
immutable source 0967d5f9 and its literal matrix/output contract. It is
separate from the conditional real-weight Compact endpoint.

## ASCII85 encoding snapshot: research only

The frozen historical encoding snapshot has a 267,498-byte binary frame and
a 334,802-byte data module; its measured modular closure is 424,414 bytes.
It is not publishable under the pinned stock source policy: EncodedData
contains a double-quoted String literal, and tools/lint.py forbids every
double-quote after comment removal. The exact rule commit/blob and observed
source are recorded in `review/compact-checker/ascii85-stock-format-status.json`.
The byte count does not establish source-policy compliance, successful
compilation, a complete CheckTree proof, or a stock verdict.

All 17 files and the historical manifests are retained unchanged to make
this unsuccessful format experiment reproducible. A numeric representation
is being developed separately; the current active generic and arithmetic
gates do not depend on the String decoder. The minimal donor-semantics
source review is archived as uncompiled analysis, with the separate four-row
transfer dependency caveat retained.

Two universal helper requests are frozen inactive against source f9a7c568:
Tree checks the generic complete-tree implication, and Domain checks the
original donor bridge with its explicit full-core premise. Their literal
guards and original dependencies are pinned. They do not activate a workflow
or assert a complete concrete donor certificate.

The strict Half retry 48915590811 passed five compiler and five fresh kernel
gates. Its sole next failure was Certificate's proof-local `letI` style.
The repair removes exactly that one character, preserving every statement,
data value and other byte. Its complete authenticated failure and successful
prefix are under `harness/failures/48915590811/`; no lint rule is disabled.

The separate Domain helper is now activated from frozen source f9a7c568
and request 8c549aaa. Its shared Algebra/Capacity/Half dependencies already
passed, and its full-core hypothesis remains explicit. Tree stays inactive
pending its Certificate dependency. The arithmetic probe continues on its
own immutable source; none of these helper gates supplies a full donor proof.

An exact arithmetic mirror recovered every coefficient in all 1,694 vertex
leaves, checking all divisions across 285,627,130 elimination updates. The
largest intermediate integer has 203 digits. The observed Python run took
202.823 seconds; it establishes neither Lean kernel performance nor formal
acceptance. The compressed report and exact code bindings are preserved in
`review/bareiss-all-vertices-staging.json`. A new unused-split probe on this
changed vertex dataset removed zero splits, with no minimality claim or
packet mutation. Root's independent decoder review retains the explicit
stock string-literal and inert payload-token failures.

The next strict conditional prototype request pins source 3f1b9a15 and the
one-character local-binder repair. Domain run 48916649641 and the original
array-based arithmetic run 48915044202 remain independent immutable checks.

A separate shrinking-list arithmetic implementation is now frozen in
`review/bareiss-list-probe-staging.json`. It uses the identical original
92 by 92 matrix and expected denominator/91 numerators as the array probe.
Its bounded Python mirror verifies all 255,346 elimination updates and
expected fractions in 0.1556 seconds, with every checked division exact.
This is not a Lean timing result. Only the computation implementation differs;
no mathematical target, source gate, original run or Reconstruct adapter is
replaced. Its own strict literal-oracle/kernel gate remains pending.


## Session 82f0: separate List arithmetic comparison activated

The shrinking-List Bareiss implementation is frozen at `4746b3b9e3a67e5e470d552e24253f1ac3f2ec46`. Its separate three-module strict compiler, fresh-kernel, literal-oracle and named-axiom request is `bareiss-list-leaf28.json` (SHA256 `f5373f9a6c3cb0a164c7e39f457face55b5c512a5ce152206296fc68a1745b6d`). The matrix and 91 expected weights are identical to the original Array probe. This comparison asserts only an integer equality if all gates pass; it does not prove a real-weight conclusion or replace the reconstruction adapter. The original Array run `48915044202` and immutable Certificate retry continue independently. No performance or Lean acceptance is asserted before authenticated raw results.


## Session 82f0: numeric source budget and Domain repair checkpoint

The frozen ordinary-numeric support draft has 520,099 raw bytes, a 4,189-byte margin under the 524,288-byte stock cap. Its exact frame and twelve-file staging set are bound by `full-domain-numeric-staging-manifest.json` (SHA256 `e5dd8430c6715d2fc0034b68d1fc3beccbccaeeb43eea447c421ec93c39c8725`). The unchanged shared stock token scan passed with no string literals after comment removal. Full filename/catalog/import/type checks, strict compilation, fresh kernel replay and named-axiom checks remain pending. This is a source-size and policy-scan milestone, not a full stock or registered-target verdict; the historical ASCII85 draft remains separately marked ineligible.

Domain run `48916649641` passed seven dependency compile/kernel pairs and failed in the bridge itself on one unnecessary simp argument and two finite-successor normalization goals. The source repair `015f990d7ad0e714900a926e86e1c0bfbfc85f50b632b14cba28f439fd205247` changes only those three proof lines. Every statement, table, hypothesis and coefficient is preserved, including the explicit universal full-2/5 core premise. The same literal-contract strict retry remains required. The Array and List arithmetic comparisons continue as separate bounded integer probes and assert no full-domain theorem.


The original Array arithmetic run `48915044202` was interrupted by runner shutdown at `2026-12-12T02:06:49.588Z` (exit 143); upload was skipped and no artifact/final receipt is available. The arithmetic module alone compiled in 3.921440 seconds and passed fresh kernel checking in 6.124229 seconds. The large Probe has no completed result. This is recorded as an infrastructure interruption, with no mathematical rejection or probe acceptance inferred. Independent List run `48917503976` and Certificate retry `48917288698` remain separate live gates.


The Domain failure packet now preserves all 111 original raw streams with the immutable source/request/runtime bindings and the seven completed compile/kernel pairs. A separate independent review confirms the exact three-line repair without changing the explicit universal core premise. The numeric streaming and colex variants are archived under their own staging manifests as parse-preflight research only; the earlier numeric payload and all frozen source snapshots are preserved unchanged. No full-tree runtime or stock acceptance is inferred.


## Session 82f0: generic certificate/data pass and Domain retry

Authenticated run `48917288698` passed seven strict compilations and seven fresh kernel checks, including `Compact.Certificate` and the concrete `Compact.Data`. The final `Compact.Leaf3` bridge alone failed on its real-valued facet definition and finite lookup normalization. Its original raw streams and exact source/request bindings are preserved; no endpoint, literal-contract or final named-axiom acceptance is claimed. The reviewer is repairing only that bridge.

The independent Domain retry activates the three-line source repair frozen at `8741c5cd2cdbbf5ac54ab8ef3ef84646c37d9437`, request SHA256 `aba064acac3a3704dc7f943fec1322245b15b695b8cd938e5cad0bc1e08af70e`. Its literal guard is byte-identical and retains the universal full-2/5 core hypothesis. The unchanged Array probe is recorded only as interrupted, with no final artifact, and is not redispatched; the separate List comparison continues against its immutable source and identical literal oracle.


The narrow Leaf3 bridge repair is frozen as source SHA256 `1b0fe88f6638b9c1348f40e2da6d0ac1717a4fdfb23b7be5d45d12e3a76cab6d`, with staging manifest `retry-05-staging-manifest.json` (`4a3c22a77514621dfdf6ed2ac82793c9ea32959017e000e5d6604e2f55768de1`). It marks the original real-valued `sourceFacet` noncomputable and explicitly normalizes finite zero/one casts in exactly two bridge proofs. Reversing those three lines reproduces the original source byte for byte; the final leaf3 statement/proof and all certificate data are unchanged. Pinned primary Fin/List lemmas support the normalization names. The identical independent literal guard and all strict gates are still required; no repaired endpoint acceptance is asserted.


## Session 82f0: unchanged Leaf3 endpoint retry and packed arithmetic research

The conditional Leaf3 retry is activated from immutable source `ee749a87635b9370b9f8cbef7a57cb47f84e7750`, request SHA256 `66307477c1bdfdc627b8cc6f6a188024b1812b9aaaff5a0a5f968289209df44f`. The independent literal guard, concrete Data and seven other source modules are unchanged. All compiler, fresh-kernel and named-axiom gates remain strict; Domain and List jobs retain their own immutable inputs.

A separate seven-file adaptive packed-arithmetic packet is archived under `review/packed-arithmetic-staging.json` (`e151f48ba8cee059b258a9aafc88d4fa822318c6c5b2b0c52555ea39cad33cd0`). Its Python mirror checks every intermediate coefficient and the same 91 expected leaf28 weights exactly, replacing 255,346 scalar elimination updates with 4,186 whole-row updates plus 23,086 digit-rebase operations. Python runtime was 0.440099 seconds; no kernel speedup or Lean acceptance is claimed. It does not replace the running List implementation or the reconstruction bridge, and requires a separate independently reviewed literal-oracle gate. The current registered-target review preserves the distinction between this D1 support scope and the complete 16-vertex registered theorem; no ownership or filing change is made.

The separate FullTransfer draft records the exact original four-row implication from an explicit full SparseOn donor hypothesis, with no extra 9/25 bound. Its source and two-file manifest are preserved as uncompiled conditional integration research. It supplies no donor proof or registered-root proof and requires independent literal-type, strict compilation, fresh-kernel and axiom verification.


## Session 82f0: packed arithmetic gate and Domain pointwise repair

The separate packed arithmetic comparison is activated from source `b472db1fcc7e087f137f2ef7a4457e94411f4625`, request SHA256 `56263d9f9a35f67452bf8006db6a286be5bb8253a29685ca5c406e477a0e7d3d`. Independent review matched every entry of the original literal 92-by-92 matrix and all 91 expected numerators and denominator. The guard changes only the implementation import, solver namespace and theorem invocation from the List comparison. This gate asserts only that fixed integer oracle equality; no generic solver correctness, real-weight result or runtime improvement is claimed before authenticated verification.

Authenticated Domain retry `48918187715` again passed seven prerequisite compile/kernel pairs and left only two finite-sum bridge goals. Its 111 raw streams and bindings are preserved. The new source `96db62588839d9e7b2bf99eb60552b5dc7384e754d3a9e7570d42ecda18b9e3e` adds pointwise sum congruence and reflexivity to exactly those two proofs. Deleting the six added tactic lines recovers the previous source exactly; all statements and the explicit universal core premise are unchanged. The identical literal-contract retry is still required.


## Session 82f0: independent generic Tree helper gate

The reviewed generic Tree helper is activated from immutable source `8741c5cd2cdbbf5ac54ab8ef3ef84646c37d9437`, request SHA256 `eb8569846936bfb2430d584a2755952d70cbde70b507220dc1f1eeee3a8b3bb2`. Its literal guard retains an explicit `CheckTree` hypothesis; no concrete full-certificate data is supplied or evaluated. The five generic dependencies already passed strict compilation and fresh kernel replay, while the Tree theorem and guard still require their own full gates. The packed comparison runs independently as `48918985164`. Leaf3 retry `48918689953` completed with failure; its next diagnostic is being authenticated, and no endpoint acceptance is claimed. Only the auditor's own redundant cache files were retired after durable byte checks; the exact cleanup receipt is preserved.


## Session 82f0: pointwise Domain retry and inactive full-donor transfer

Domain repair02 is activated from immutable source `22c13506d09e9d82d125d1ff17357a3aa38390c0`, request SHA256 `76499bb87c20c81c6c99d7a450f581c30f64dfe1a0d273f819897ddf85cfa8b6`. Independent source comparison confirms exactly six pointwise congruence/reflexivity tactic lines were added; every other selected module and the literal guard are unchanged. The universal core hypothesis is still explicit.

Authenticated Leaf3 run `48918689953` passed seven strict compiler/fresh-kernel pairs and failed only in three remaining nested table lookup/ring goals. Its 121 raw streams and source bindings are archived; the noncomputable errors are resolved, but endpoint/type/axiom acceptance is still absent. The separately reviewed FullTransfer request `c73542ac9d9f01c63056adee0fc52c890724056049f0e1938827c69b0a4d4dbd` is frozen inactive at `b472db1fcc7e087f137f2ef7a4457e94411f4625`; its independent statement expands the full donor as an explicit premise and does not supply that donor proof. Generic Tree and arithmetic jobs remain independent.


## Session 82f0: separate full-threshold transfer gate and table-simp repair

The independently reviewed FullTransfer request is activated from source `b472db1fcc7e087f137f2ef7a4457e94411f4625`, request SHA256 `c73542ac9d9f01c63056adee0fc52c890724056049f0e1938827c69b0a4d4dbd`. It depends only on the immutable original Vega modules, retains the full donor as an expanded explicit hypothesis, and identifies exactly rows 2, 3, 5 and 6. It imports no Compact checker and imposes no extra 9/25 bound. This conditional interface is not the full donor or registered theorem.

The latest Leaf3 source `0b32cf64f6f14f8d21612e6e29637ae449a4eaf9d26770e7e8843aaf749034c9` changes only the two bridge proof scripts: ordinary simplification first reduces the exact tables, then the unchanged arithmetic is normalized. The successful table `simpa` steps in the previous actual run motivate this repair. Definitions, all theorem statements, the entire final leaf3 proof and checked Data remain byte-identical; the same strict endpoint gate is still required. The archived literature-degree note records a concrete uniform-weight obstruction to applying a stronger minimum-degree theorem directly, with no alternate proof or impossibility claim.


## Session 82f0: generic Tree receipt, exact packed mirror and reserved shard workflow

Authenticated Tree run `48919179468` passed all seven strict compilations, seven fresh kernel checks, its independent literal guard and two named standard-axiom audits. The 108 raw streams and source bindings are preserved. This is universal tree soundness with `CheckTree` explicitly assumed; no concrete certificate was evaluated. The same-contract Leaf3 simp-order retry is activated from source `02019a95e101290306389230013d3bcc570c6a29`, request SHA256 `6a435504e95a4777017cffef146fa2d7343bcd53b27dcd7ea27b1ead727c4fee`.

The separate FastResidual generic/tiny closure is archived under manifest `9e74fe900d646e9c9989b13a4ee138697f4b7c0da422d26557309b3efd6dd829`. It must prove that its computed Boolean check implies exactly the existing `CheckLeaf`; no data or Leaf3 bridge is required for its first gate. Its later same-leaf probe remains inactive. The adaptive packed Python mirror also recovered all 1,694 original Fraction weight vectors and checked every elimination/backsolve division exactly in 406.922609 seconds. Its scope is final weights and exact divisions; the separate per-step scalar digit comparison remains the earlier one-leaf experiment. The compressed report and code are preserved without claiming kernel timing or Lean acceptance.

**OWNERSHIP CLAIM — session `sess-20261211-2255-82f0`:** reserve exactly `.github/workflows/erdos128-full-shards-session-82f0.yml` for the same D1 mask24574 support scope. This exact path was absent and unclaimed in the live branch before this atomic claim; no workflow file is created here. The design may later split immutable explicit-leaf sources across bounded strict compiler/fresh-kernel shards and assemble only authenticated objects under an independent full-D1 literal guard and axiom audit. The actual c8 sample and request/receipt integration must pass before large activation. This is modular research verification, with no stock or registered-target completion claim; all original owners and credits remain intact.


## Session 82f0: three authenticated formal passes and paired full-threshold sample

The original-byte archives now preserve Domain run `48919423794` (nine strict/fresh-kernel pairs), FullTransfer run `48919767663` (six pairs), and Compact leaf3 run `48920169710` (nine pairs), including source/request/object bindings, independent literal contracts and named standard-axiom audits. Domain retains its explicit universal core hypothesis. FullTransfer retains its explicit full donor hypothesis and exact four-row scope. Compact leaf3 proves the original conditional 3/8 leaf statement with all 20 independent-set masks, the heavy condition and seven actual signed branches. These are separate accepted scopes; neither the full 3/8 domain, full 2/5 donor nor registered root is asserted.

The reviewed FullExplicit paired sample is frozen under manifest `37f0146b3578aeb0cbc2f0f3b76463958eac0cbae33781c166aab3595e4a3274`. Both the original baseline and unique-vertex leaf28 packets use the same exact 12 signed append steps and 33 total rows at full threshold 2/5. Each cached literal system must prove equality of both row and beta tables to the actual appended system, then prove ordinary CheckLeaf and transport it before applying the accepted soundness theorem. The sample itself is uncompiled and awaits the independent literal gate.

The isolated shard adapter/tiny two-shard preflight is now authorized under the already claimed new workflow path, while the current runner remains unchanged. The assessment identifies exact object allowlists, reserved contract/audit module collisions, shared-object identity, separate small receipt artifacts and fresh final assembly/type/axiom gates. The actual sample and small integration must pass before any large matrix. The List arithmetic Probe reached its actual 1,800-second compilation timeout; its independent artifact authentication is pending, and no probe acceptance is inferred.


## Session 82f0: paired actual full-threshold leaf gate activated

The independently reviewed paired FullExplicit leaf28 request is activated from immutable source `63b0606264e447894beea81e8641998f919f82f8`, request SHA256 `2bf2af4076646bcaf7ee314cbca146e34cf4e0510fc6a33600cfcf8270f18482`. Fourteen source modules and the independent literal contract undergo the unchanged strict compiler, fresh-kernel and named-axiom gates. The two data variants bind all 33 actual rows and betas, full threshold 2/5, the same 12 signed branches and the original graph conclusion. Cached tables must prove their equality to the exact append chain before certificate soundness is used. This tests actual full-threshold conditional cells; it does not prove the full tree or donor. The isolated shard adapter and tiny import preflight remain separate work, with the large matrix still inactive.
