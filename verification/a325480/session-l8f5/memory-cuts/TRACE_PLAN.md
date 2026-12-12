# Minimal offset-2 cut fallback

Session `sess-20261211-2248-l8f5`.

The exact original seed-25 offset-2 decision has now passed strict native
compilation and independent kernel replay at `-M24000` in run `48905605937`.
No cut run is presently needed. The files here preserve a small fallback for
a later resource failure; neither the helper nor the trace source has been
compiled. There is no generated child proof or new acceptance assertion.

## Fixed inputs and candidate emitter

`Owner36Offset2TraceL8f5.lean` imports the unchanged G00 data, the already
reviewed two-space Lookup repair, and Lean's JSON library. It uses the
original private `projected` and `checkUnder`, together with original public
`choice`, `advance`, `offsets` and `valid`. It replays each complete valid
child in original order, threading the original remaining stream. It then
computationally compares the accumulated tail with the unchanged whole-root
`checkUnder` result.

The original 933-bit word is copied exactly from
`Owner36Adaptive25G00Result.lean`. Its literal SHA-256 is
`55058c8f850d0ad4f83e41a3620b2806580f1c317ed9966e56f3fce7e9f703a5`.
`offset2-trace-request.json` pins the original source, data, archive, Lookup,
helper and emitter hashes, exact word, fixed state and expected child offsets.

The root is the original state `[(23,-33),(3,-10),(2,0)]`, with remaining
primes `[11,13,5,7,17,19,29,31]` and upper mask `2^47-1`. The first original
token is `7`. Its complete valid child list has 35 offsets: the integers
`[-35,2]` excluding `-33`, `-10` and `0`. These finite arithmetic observations
do not replace the kernel-checked projection and exact filtered-list equality.
Every number in the emitted JSON is a string, so the full stream and tails
cannot be rounded through JavaScript or other binary64 readers.

The emitter has only private definitions and an `#eval` command. Its sole
marked output starts `A325_OFFSET2_TRACE_L8F5 ` and explicitly contains
`kernel_proved: false`. An actual hosted compiler invocation must retain its
full stdout, stderr, resource log, source hash and exit code. Its JSON remains
untrusted candidate data even if the evaluator returns a consistent trace.
No local Lean runtime or fabricated trace was used to prepare this draft.

## Small checked-helper boundary

`Owner36KernelCutsL8f5.lean` exposes the unchanged `DoneUnder` invariant as
`ClosedUnder` and gives five candidate lemmas:

- close a node from a separately checked zero projection;
- compose complete valid-child invariants from a separately checked bound;
- use an exactly checked filtered child list for that exhaustive cover;
- obtain a child invariant from an original `checkUnder = some tail` proof;
- lift the original fixed root invariant to `Covered i lo (lo+1)`.

Source review found that these conclusions follow directly from the original
`projected_sound`, `expandUnder`, `checkUnder_sound` and `span` definitions.
All private names are opened from their exact original module and namespace.
This is a semantic source review, not a Lean result: the helper still requires
strict compilation, independent replay and exact-type/recursive-axiom audits.

## If an observed resource failure makes this cut necessary

1. Compile and independently replay the helper against the authenticated
   fourteen-module original prefix. Independently restate its six public
   contracts (one abbreviation and five lemmas) and audit recursive axioms.
2. Run the trace emitter with the unchanged data/Lookup instance. Validate
   its exact original word, fixed state, first token, complete child list,
   sequential stream/tail links and source pins against the request. A failed
   emitter or absent trace must stop source generation.
3. Emit one checked root projection equality and one checked exact child-list
   equality, both using the original functions. Do not accept a JSON equality
   as a Lean premise.
4. For each of the 35 children, emit a distinct owned module proving
   `ClosedUnder 36 [13,5,7,17,19,29,31] ((11,x)::rootState) bound` by the
   helper's `close_subtree` and a native `decide +kernel` proof of the original
   `checkUnder 36 ... bound stream = some tail`. Keep the complete original
   incoming stream and returned tail as exact integer literals. Separate
   modules permit fresh compiler/kernel processes and measurable allocation
   per subtree.
5. Assemble those named child facts with `expand_projection_list`, the checked
   root projection and exact list equality. Eliminate all 35 list-membership
   cases explicitly, then use `covered_single 25 2` to produce the unchanged
   public goal `Covered 25 2 3`. Compile and independently replay that assembly
   and an independent exact-type/axiom audit.
6. Only if a particular original child decision still exceeds resources,
   record that actual failure and cut that child more deeply using the same
   original semantics. Do not generate a full-seed framework pre-emptively.

The cut proves the original public coverage contract. By itself it does not
prove the separate Boolean statement about the packed original word; that
Boolean statement has its own authenticated native result from the 24 GB
diagnostic. No original archive or public theorem contract is weakened or
edited. Stream provenance and mathematical coverage remain separately
reviewable.

The planned child-source generator was deferred after the original 24 GB
success. No unobserved masks, child tails, acceptance receipts or generated
Lean proofs have been invented.
