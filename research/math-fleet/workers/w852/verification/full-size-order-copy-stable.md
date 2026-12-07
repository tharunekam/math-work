# Full-cardinality order copies

For every ordinal α the property that all full-cardinality subsets of α contain a copy of α is equivalent to α = α.card.ord. For noninitial α an explicit obstruction is its proper initial segment cut at α.card.ord, which has the full cardinality of α. This limits cardinality-only thinning and does not give a graph counterexample to Erdős 601.

The public mathlib-stable Lean 4.36.0 checker elaborated the complete dependency and theorem bodies together. Its sole message was the requested axiom audit. The repository-pinned audit is configured separately.

```text

  - generic "mathlib-stable.lean:68:0   ":
    - text: mathlib-stable.lean:68:0
    - generic "Updating ...": 
    - generic "Pin state to top": 
    - generic "Pause state": 
  - generic: 
  - text:  No info found.
  - generic "All Messages (  1)  " [active]:
    - text: All Messages (
    - generic: 
    - text: 1)
    - generic "Sort by message location": 
    - generic "Pause 'All Messages'": 
  - generic "mathlib-stable.lean:67:0 ":
    - text: mathlib-stable.lean:67:0
    - generic "Go to source location of message": 
  - text: "'OrdinalRay.full_subset_contains_order_copy_iff' depends on axioms: ["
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
