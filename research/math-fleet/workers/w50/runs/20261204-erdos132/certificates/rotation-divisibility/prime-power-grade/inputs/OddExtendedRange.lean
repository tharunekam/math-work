import MarkedCoreTransfer

namespace Erdos132.OddExtendedRange

open Finset MarkedCoreTransfer
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

/-- A capacity bound for every marked extension passes through the last
even population by deleting an endpoint of the unique singleton length. -/
theorem interval {A B : Finset Plane} {limit population : ℕ}
    (sub : B⊆A) (two : 2≤A.card) (endpoint : A.card≤2*limit+2) (gap : population<2*limit+1)
    (repeated : ∀d∈spectrum B,2≤pairMultiplicity B d)
    (small : (spectrum A).card≤limit → 2≤(rareDistances A).card)
    (capacity : ∀T : Finset Plane,B⊆T → (spectrum T).card≤limit → T.card≤population) :
    2≤(rareDistances A).card := by
  classical
  by_contra! few
  have budget := FrequencyBudget.distinct_lt_rare_add_half A two
  change (spectrum A).card<(rareDistances A).card+A.card/2 at budget
  by_cases capped : (spectrum A).card≤limit
  · have result := small capped
    omega
  have size : A.card=2*(limit+1) := by omega
  have max : (spectrum A).card=limit+1 := by omega
  obtain ⟨v,hv,keep,cap⟩ := protected_deletion (m:=limit+1) (by omega) size max (by omega) sub repeated
  have upper := capacity (A.erase v) keep (by omega)
  rw [card_erase_of_mem hv] at upper
  omega

/-- For q=2m+1 and m≥8 the parametric cap D≤3m−6 has last
admissible population 6m−10=3q−13 in the original rare-distance question. -/
theorem odd_interval {A B : Finset Plane} {m : ℕ} (large : 8 ≤ m)
    (sub : B⊆A) (two : 2≤A.card) (endpoint : A.card+10≤6*m)
    (repeated : ∀d∈spectrum B,2≤pairMultiplicity B d)
    (small : (spectrum A).card+6≤3*m → 2≤(rareDistances A).card)
    (capacity : ∀T : Finset Plane,B⊆T → (spectrum T).card+6≤3*m → T.card≤2*(2*m+1)+1) :
    2≤(rareDistances A).card := by
  apply interval (limit:=3*m-6) (population:=2*(2*m+1)+1) sub two (by omega) (by omega) repeated
  · intro bound
    exact small (by omega)
  · intro T ht bound
    exact capacity T ht (by omega)

#print axioms interval
#print axioms odd_interval

end Erdos132.OddExtendedRange
