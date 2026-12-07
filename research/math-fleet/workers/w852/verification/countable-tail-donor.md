# Removing the countable remainder in the universal problem

The universal assertion for all limit ordinals is equivalent to positivity for every nonzero multiple of the first uncountable ordinal. The countable case follows from the published countable theorem. In the uncountable case, write the ordinal as ω₁·γ+β by ordinal division. If β is nonzero it is a countable limit. The donor's gluing theorem attaches it to any positive limit ordinal α without a size restriction on α.

TheWaler's original 1970-theorem formalization was merged in upstream PR #5299, commit 61758c5e297478a4dd19e03c7bab8c29702ac494. It provides the two public inputs `OMA.Erdos601EHM.attach_countable_limit` and `OMA.Erdos601EHM.hasPathOrIndep_of_countable_limit`. No original solver credit is claimed for those inputs. The pinned copy at catalogue commit 52009956837f8ded82f9617c63135d1970e70f92 is proofs/Erdos601.erdos_601.variants.erdos_hajnal_milner_1970.lean, Git blob 27407255940402d7170aa26f3f22f98f30e91c66, SHA-256 e8deff443595e3d23dc152b2392bfc0adcd11ea39ecbf42e931457ce908c3865. Its bytes match the independently retrieved live main copy at 187fd5de6d73b3a7c5d70174ed583625f7e1f19e. The workflow copies the donor directly, checks its digest, and compiles the transitive dependency and the new theorems.

The auxiliary Lean 4.36.0 test checked both new proof bodies with the two exact donor signatures as explicit hypotheses. It did not independently elaborate the entire donor. The saved source calls the published implementations. The universal conjecture and the root classification remain open. No upstream proof submission is implied by the equivalence.

```text

  - generic "mathlib-stable.lean:59:0   ":
    - text: mathlib-stable.lean:59:0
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
  - generic "mathlib-stable.lean:58:0 ":
    - text: mathlib-stable.lean:58:0
    - generic "Go to source location of message": 
  - text: "'OMA.Erdos601EHM.universal_iff_first_uncountable_multiples' depends on axioms: ["
  - generic: propext
  - text: ","
  - generic: Classical.choice
  - text: ","
  - generic: Quot.sound
  - text: "]"
  - generic "mathlib-stable.lean:57:0 ":
    - text: mathlib-stable.lean:57:0
    - generic "Go to source location of message": 
  - text: "'OMA.Erdos601EHM.at_add_countable_limit' depends on axioms: ["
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
