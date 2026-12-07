# Bounding a full set of rows at the cofinality endpoint

Every initial segment ending at a selected point uses only indices at or below its row. When these index prefixes have cardinality below cof(κ), the earlier rows admit a common bound below κ. Embedding that restricted suborder into the corresponding bounded lexicographic product bounds the rank of every individual point below κ. The order type of the full selection is consequently at most κ, including when the complete indexing set has cardinality exactly cof(κ). The two complete proof bodies passed public Lean 4.36.0 together with their ordinal dependencies. The exact-pin replay is pending.

```text

  - generic "mathlib-stable.lean:153:0   ":
    - text: mathlib-stable.lean:153:0
    - generic "Updating ...": 
    - generic "Pin state to top": 
    - generic "Pause state": 
  - generic: 
  - text:  No info found.
  - generic "All Messages (  2)  " [active]:
    - text: All Messages (
    - generic: 
    - text: 2)
    - generic "Sort by message location": 
    - generic "Pause 'All Messages'": 
  - generic "mathlib-stable.lean:152:0 ":
    - text: mathlib-stable.lean:152:0
    - generic "Go to source location of message": 
  - text: "'OrdinalRay.type_le_principal_of_small_index_prefixes' depends on axioms: ["
  - generic: propext
  - text: ","
  - generic: Classical.choice
  - text: ","
  - generic: Quot.sound
  - text: "]"
  - generic "mathlib-stable.lean:151:0 ":
    - text: mathlib-stable.lean:151:0
    - generic "Go to source location of message": 
  - text: "'OrdinalRay.type_lex_suborder_le_restricted_rows' depends on axioms: ["
  - generic: propext
  - text: ","
  - generic: Classical.choice
  - text: ","
  - generic: Quot.sound
  - text: "]"
  - button "Restart File":
    - generic: Restart File
- alert
- alert
```
