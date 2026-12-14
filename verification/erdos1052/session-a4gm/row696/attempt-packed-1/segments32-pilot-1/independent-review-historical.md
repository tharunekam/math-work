# Independent source binding and verification plan for row696

Session: `sess-20261214-0603-a4gm`  
Reviewer: `swarm_audit`  
Claim: `h3_row696_ordinary18593_packed_a4gm`  
Claim commit: `d1df1c88b5df39b1ef771448a775e10c177f76c4`

## Current result

The immutable source, exact certificate, original table position and current
registered-parent definition are independently bound. Numerical acceptance
is still open. `source-bindings.json` reports `source_bindings_verified_only`
and explicitly records `row_acceptance_proved: false`. This audit ran no Lean
commands and duplicates no numerical evaluation. The later prepared
`lemmas/E1052SessionA4gm/Row696/ExpectedTypes.lean` is source-only and has not
yet been compiled; it is waiting for the actual segmented candidate.

The direct packed pilot was terminated by SIGKILL after 32.954 seconds, with
sampled peak RSS 1,308,352 KiB and empty stdout/stderr. Its configured memory
watchdog and 300-second timeout did not fire. The external cause is unknown;
this event is not diagnosed as an internal Lean memory error. Its unchanged
source remains in `../attempt-packed-1/Packed.lean`, outside the proved lemma
tree. Bounded segment generation and checking belong to the assigned agents.

Native generation attempt3 subsequently completed with exit 0, producing 34
full-field cursor witnesses and 33 proposed edges. Its status is explicitly
`UNTRUSTED_NATIVE_GENERATION_ONLY`. The checkpoint source has SHA-256
`e0d47fc22fb79e4528d4f545c9d4a445326535f752379a1a82d338e01d87445e`.
Generation succeeded in 49.628 seconds with sampled peak process-group RSS
349,917,184 bytes. These observations establish witness availability only.

The word exhausts its 805 encoded instructions at `c026`, where seven pending
states remain. Seven additional one-fuel steps, each reading digit zero from
the zero word, reach `c033 = ([], 0)`. The complete proposed run uses **812**
fuel. Truncating the run at 805 or treating zero code as closure would change
the required result. The prepared assembly includes every one of these seven
terminal edges.

The `Binding` component has successful strict compilation and target kernel
replay commands. Its two earlier fresh replay attempts reached their
300-second deadlines with empty streams; their execution stage and cause
remain unknown. Those timeouts are preserved. The actual row verification
plan uses separately successful target replays for every new module and a
complete source/object hash binding to the previously checked common imports;
it does not claim a new successful fresh replay of the entire row closure.

## Exact immutable inputs

All three original source paths below were read directly from math-work
commit `61fa3e91347285df3e135ed9ecc204f34b9a0f56`.

| Original input | Binding |
| --- | --- |
| `lemmas/E1052H3Ced9/remaining/CellOrdinary18593.lean` | 1,136 bytes; Git blob `12884183dd7b8b311142077923f572d56d5473c8`; SHA-256 `40b63a7470fd85bb7ff0d77aff11ff8e28c92a5ad5ff60d747f31dd81e5253cf` |
| `lemmas/E1052H3Ced9/remaining/PureNumericDefault.lean` | 350,975 bytes; Git blob `900aa63f3c5c4f730f6bd0cf57e7bcab624fd965`; SHA-256 `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c` |
| `lemmas/E1052H3Ced9/packet/PureNumericDefault.lean` | Byte-identical to the remaining source and the previously checked runtime input |
| Original remaining-row manifest | SHA-256 `bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04` |

The runtime original object remains SHA-256
`17d6165e17493bfb30a5eff642ed152c886213d6f3b9c8b9f805c6779833f9b9`.
The generic packed bridge was already checked against these exact bytes.

The manifest's zero-based packet index 696 is ordinary table index 594,
base 18593. Independent literal parsing of the original 849-entry row list
and all 22 concatenated certificate chunks confirms that position. The
certificate is 1,089 bits; its shifted word is 1,082 bits; the cutoff exponent
is 47. The original source uses the same hexadecimal literal in its position
and acceptance statements:

```text
0x1800902780378efdf9dfffc7fffbfffffffea3d47fdffff51835df7efdfaa000c1b1eb68edb7676ebbea3afefbedeaeeb5ebd7d56f580003adb40637bfe368c759efbfeaef7d5ffbfab430dd1d7d78dfffeffbfffeffbfffeffffd56d8ed01dada369eedef41bbfd63e3dedebfeaeaf7aefac7bd6d7bfbfdbdff63fdf7fdbfef5683d6fbbebab5b2f
```

This table parsing is a source-binding check. The separate `Binding` module's
position theorem supplies the Lean proof; its actual compiler and target
kernel commands are retained in the numerical proof packet.

## Registered target and semantic scope

`CanonicalParent.lean` is the exact registered parent fetched from
`lefttosolve2/open-math-agents` at main commit
`2c7498d1b0883f7ed84e574669756e58e53cd50f`, whose commit timestamp is
2026-12-14 06:21:24 UTC. Its Git blob is
`462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a`, its SHA-256 is
`708988dcadb83915d26350370cdff2562b5d67608e1d9f5b2580059d718a7df4`,
and the file is 8,133 bytes. The exact repository path and URL appear in
`canonical-binding.json`.

The registered declaration remains
`OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3`.
Its full literal definition is recorded in `source-bindings.json`, including
all original number-theoretic hypotheses, the complete mask and the exponent
restrictions. The canonical mask equals the original numeric source's
`registeredMask`. Its bit index remains the number of primes below `w` that
are at least 2626 and congruent to 1 modulo 4.

The owned row's literal semantic conclusion is
`(WitegForest.searchMode 18593 53 .ordinary).unresolved = 0`.
The original `WitegNumericInstructions.single` derives exactly this conclusion
from the original numeric Boolean test. The original `searchMode`,
`RowsClosed`, `RowProofs` and `single` definitions are included in the binding
receipt. A completed row supplies one finite closure obligation. It does not
prove all 922 rows or the registered H3 proposition; registered assembly
remains with session b3e8.

## Required final contracts

The final source arrangement communicated by the numerical verifier is
`lemmas.E1052SessionA4gm.Row696.Binding` for `cell` and `position`, and
`lemmas.E1052SessionA4gm.Row696.Accepted` for `accepted` and `closed`.
All declarations remain in namespace `E1052SessionA4gm.Row696`.

The prepared independent `ExpectedTypes.lean` imports `Accepted` and gives
three fully written theorem types:

1. The conjunction of original table lookups at index 594: base 18593 and
   the full literal certificate above.
2. `WitegNumericInstructions.test .ordinary 18593` applied to that full
   literal equals `true`.
3. `(WitegForest.searchMode 18593 53 .ordinary).unresolved = 0`.

The contracts do not state their types using the candidate's `cell` alias,
inferred theorem types or a newly defined test. Their proofs reference the
candidate's `position`, `accepted` and `closed` declarations, so no expensive
numerical reduction is repeated. No contract assumes `packedAccepted`; either
exact segmented termination or the already proved scanner bridge may produce
acceptance. The source contains complete proof terms and no proof holes, but
compilation is explicitly pending until the candidate's imports and proof
declarations have actually passed.

The prepared contract source is 1,915 bytes, SHA-256
`6ce80b6fb2675f3864195ccd569afeee328cc23a35f49f3a5417b2df2b6f1200`.
Its two literal certificate occurrences were independently compared with
both occurrences in the immutable original source and with the manifest.
There are three named contracts and six named axiom prints: the three final
candidate declarations and their three independent literal contracts.

Static inspection of `Accepted.lean` finds all 33 checked segment edges in
order, constant original configuration/predicate/price parameters, cumulative
fuel 812, the original initial cursor, and the exact empty/zero endpoint. Its
final theorem invokes the existing packed-to-original test bridge with all
four original guards, then derives semantic closure through the unchanged
original `single` theorem. This is a source review only until all segment and
assembly verification gates finish successfully.

## Verification gates after candidate success

The independent acceptance audit will bind the candidate sources, unchanged
literal, exact original runtime objects, all bounded-segment source hashes
and actual successful receipts. Full-field endpoint equality is required;
untrusted native checkpoint generation is not proof evidence. Each segment
must have a successful strict Lean command and native kernel replay, and the
assembly must use the proved exact composition equation.

Only the lightweight independent contracts and their native target replay
will be newly run here, after coordination with the numerical verifier.
Their named axiom reports and the final `position`, `accepted` and `closed`
reports must contain only `propext`, `Classical.choice` and `Quot.sound`.
Every actual failure remains preserved. Original input and output objects
will be rehashed after verification. No acceptance is inferred from a source
file, an endpoint witness, an empty log, or the generic composition theorem.

The original hosted full numeric attempt from run 48910875871 is separately
bound. It failed with exit 1 and the explicit kernel memory diagnostic after
58.209 seconds. That earlier error and the present SIGKILL are recorded as
different events. Neither is relabeled a successful proof.

No stock-checker verdict, registered-H3 proof, filing or merge is claimed by
this row-level audit. Inherited Witeg/d425/324f/ced9/f2f3 authorship is retained.
