# Order type of an arbitrary countable lexicographic sum

For every sequence of well-orders, including empty rows, the type of the lexicographic sum is the supremum of its finite prefix sums. This statement imposes no size or cofinality assumption on the rows. The proof ranks a point using the previous prefix plus its within-row rank. Induction on a finite prefix containing a given ordinal proves surjectivity, using ordinal subtraction to recover the within-row index. The auxiliary mathlib-stable Lean 4.36.0 checker compiled all dependency bodies and the complete result, with the following diagnostic. The separate strict exact-pin workflow builds the same import graph.

```text

  - generic "mathlib-stable.lean:254:0   ":
    - text: mathlib-stable.lean:254:0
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
  - generic "mathlib-stable.lean:253:0 ":
    - text: mathlib-stable.lean:253:0
    - generic "Go to source location of message": 
  - text: "'OrdinalRay.nat_lex_sum_type' depends on axioms: ["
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
