# Independent source review of the guarded MO 121687 proof

The immutable 513,485-byte file has SHA-256 `4de829421862bd3c0d6cf6a70f9eae265c160ba507f52aa377bbb31c583a6fe3`. It leaves 10,803 bytes under the 512 KiB limit. An independent fresh run of the unmodified official linter accepted these exact bytes as an ordinary proof of the registered `mo-121687` declaration. Its output is byte-identical to the original static receipt. The root owner is responsible for the single whole-file Lean run and upstream publication. This review alone establishes neither the final kernel verdict nor a merge.

## Guard and closure

The first import is `OMAStatements.S_mo_121687`. All additional imports are Mathlib modules. The file declares exactly one `OMA.solution`, with target `type_of% @OMA.S_mo_121687.main` and proof `MO121687.Full.coefficient_inequality`. The registered source taken directly from the Git object has SHA-256 `4c08c8ab522b8853726ea140c928a06a012a1dcef055c7c5ae1b18d490e6a63e`. Its theorem type is byte-identical to the local `RootStatement` after trimming the surrounding declaration syntax.

I traversed the retained imports from `RootComplete`, independently of the flattener. Exactly 229 project modules are reachable. Every project dependency precedes its importer in the final source. The local checked proofs already audited in the root-split review contribute the dimension-three expansion, rectangular rounding, conditional rounded comparison, and the infinite middle component. The final theorem applies the dimension-specific endpoints and the active finite reference/cap results to the two-premise reduction. Its theorem type has no remaining unbound premise.

I split the finished file back into its 229 outer sections and compared every declaration body with the hashed input selected by the manifest. All bodies matched after removing imports, diagnostic prints, and elaborator-option directives; those three classes received separate checks. The external-import set matches the union of dependencies, with the direct core Omega import supplied transitively through Mathlib. The code contains no prohibited command, unsupported import, unsafe declaration, arbitrary axiom, native evaluation, or unproved placeholder according to the official linter. No source body was dropped in the flattening. The two altered data implementations are detailed below.

## Binomial evaluator

The replacement source exactly equals the separately kernel-checked `CompactChoose.lean` after substituting the namespace `MO121687.CertifiedChoose` for `MO121687.CompactChoose`. Both the factorial and binomial evaluation functions remain equal to `Nat.factorial` and `Nat.choose` on every natural input. The source SHA before the rename is `416d9310844d3feea9f1758c5ed202e68a8d8c344d0e3174af834399a1c3ea62`; after renaming it is `5938ffb5f7c0c7104f89883f0d982395766a3f874abeaf02f88439ba1c05f023`. In particular, substituting the compact implementation leaves the source-level final computations to be repeated in the finished environment.

## Record table and selected indices

I independently unpacked every literal rectangle and both reference vectors from the final file by little-endian byte decoding of their reduced adjacent ratios. Each division was exact; every encoded ratio stream was consumed in full. All 439 retained records matched both their original 499-record Lean definitions and the external integer witness, field for field, including empty arrays for pointwise cases.

Within each retained group, the replacement array is the exact original prefix. The retained counts for g=35,36,37 are 21,18,17; groups g≤34 retain all their entries, and groups 38,39 retain none. Thus the integer i for each active record addresses the same record before and after the replacement. `license_of_segment` and `selected_of_row` continue to expose the strict array index bound required for every used record.

I separately replayed the packed schedule, checked each decoded segment against its original witness interval, compared the old/new record addressed by every segment, and counted the dimensions selected on each fixed (g,k) interval. There were 5,618 segments covering 165,993 active parameter tuples, and they used all 439 retained records. The analytic moderate branch controls the excluded ranges. The earlier packed arithmetic review compares the core and outside-cap signs to independent scalar calculations.

## Scoping and exact versions

There are 764 explicit declaration-local numeric option directives. All theorem, lemma, and example option values agree with their original namespace/section settings, including local overrides. The only 24 declarations which lost a module-wide option setting are literal arrays of natural numbers used in seven reference modules. Their source expressions were verified to consist solely of decimal array literals. The flattener removed 197 diagnostic axiom prints and gave each module a separate enclosing section. There are 130 different private helper names in the retained input, with no repeated private terminal name.

Between the initial 165bfaf4 draft and the 232f59cc working version, the module manifest changed only `GuardCheck` and `PackedRows`. The mathematical body of the final release is byte-identical to that working version; the finalization adds only the registered import, attribution header, and guarded `OMA.solution`. The final sources were assembled while some standalone finite dispatch checks remained in progress. The whole-file compiler will check every required proof term under the final replacements, imports, and elaborator settings.

| Item | SHA-256 |
|---|---|
| Source generator | 61f74097472fdd49f40ccccdd1a93aacad2f07437cd6606b3740324cd97cdb71 |
| Registered-file finalizer | ab8d32fb9d5d6f10b5208e859fbfc8bfd158bc140078bcfb71f030767e4e9cd2 |
| Record source generator | eee79b4e4cc2f50206fc5ef322e5d6d64ebb561c22cf481e4dd2141ceba4704d |
| Final module-closure manifest | b543669ff72b2b7b1ead566d8165cf422070459d6fb0b0b617a54a3e217ee914 |
| Official static linter | 177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f |
| Independently reproduced lint result | d49b4c4cb3bb9bb18f3f0226d605990eee9bb58b47410b5ef61e83657ffaf000 |
| Independent audit program | 4fc1f23c7e7a9b7cb62982bb509ed95e4fbfa56ca13d03572394c00daffd3ce2 |
| Independent release manifest | cd2e9270c1ff71f4ae6fb3a45a3f9622e0add8bc27b0706f11958a3e044da9a9 |

The release manifest records every transformed block hash, each local import edge, and the exact data-declaration option changes. Immutable compressed snapshots of the initial, working, and registered source bytes accompany this report.
