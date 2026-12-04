# Isolated checks of Pattern declarations 13–17

The full V8 run stopped with SIGKILL after 105.343 seconds. The memory controller recorded one OOM kill. The verified compiler output is exactly 4,096 bytes. It contains eleven complete progress messages, including those for representative cardinality, representative membership and normalization, followed by a truncated message naming `pattern_card` at line 975. This establishes observed progress through that message. Its contents leave the precise operation that exhausted memory unresolved. The partial audit covered the eleven other modules and 165 declarations.

Four isolated Lean files reuse the exact catalog, pattern and transpose definitions in the checked `PatternPrefixLReview`. Each file has an independent namespace and compiler process, with a 180-second cap. The local options match the frozen full source.

| Isolated module | Original declarations | Content |
| --- | --- | --- |
| PatternBoundsSliceReview | 13–14 | All pattern cells have both coordinates below 17. The NW-corner inclusion follows from those bounds. |
| PatternTransposeSliceReview | 15 | Transposing each saved three-cell pattern gives its paired pattern. |
| PatternNoFixedSliceReview | 16 | Each pattern differs from its transpose. |
| PatternFlagsSliceReview | 17 | The ordered 329 saved flags equal the mapped representative list. This slice includes both literal lists and the flag function. |

Every theorem statement and proof body is copied byte-for-byte from the exact original-namespace V8 source. The construction file gives each byte span, boundary and hash. Only the import, open namespace, wrappers and explicit axiom-report commands are diagnostic. Importing L8 changes the elaboration environment and process history, so the isolated measurements apply to those runs.

The complete diagnostic request requires seven modules and 73 declarations. Of these, 68 belong to the accepted Geometry, PhysicalSymmetry and L8 request. The five new diagnostic statements contribute zero reports to the final full Pattern check. Full acceptance still requires all 26 original-namespace Pattern declarations and all 191 full bridge reports.
