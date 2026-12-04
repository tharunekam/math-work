# Joint axiom audit and independent source replays

The joint audit at source commit dacc5d967838cabf1570ea26d68a392c2cde5948
imports the 253 precompiled worker modules together and queries every one
of the 1,033 distinct names in their individual axiom-print directives.
Lean 4.33.1 exited successfully. Every name was found exactly once. The
only axiom names in the output were propext, Classical.choice and
Quot.sound. verification/AllWorkerDeclarations.lean contains the complete
audit input. verification/ALL_DECLARATIONS_RECEIPT.json records the exact
command, search path, full stdout, empty stderr and exit status.

verification/WORKER_SOURCE_INVENTORY.json binds all 503 W19 Lean source
and audit files under lean/ and finite-model/ at that commit to their Git
blobs. The official comment lexer removed comments. After removing axiom
inspection directives, a token scan found zero uses of sorry, admit,
axiom, axioms, unsafe, native_decide, or partial. This inventory excludes
drafts and the unfinished canonical Target.lean. The target still has
its two explicit research placeholders.

The W19CommonLateTriangle result also has an independent from-empty
replay. The runner rebuilt all 49 recursively imported worker sources and
the root audit counted among those 49. No precompiled worker module was
in its import path. Each local source SHA-256 matches the immutable Git
blob inventory. The new object directory was private to the replay. Only
the final audit emitted output. The recorded result concerns the specified
infinite family of actual winning games. It does not settle the
unrestricted winning game or the registered Erdős 592 problem.

See verification/COMMON_LATE_SOURCE_REPLAY.json and
verification/COMMON_LATE_SOURCE_BINDING.json. The separate 81-source
negative-case replay is in verification/GLOBAL_NEGATIVE_REPLAY.json
with its corresponding source binding at commit acbb01d548cc4d9159581b6e4ad1d10e18c35329.
