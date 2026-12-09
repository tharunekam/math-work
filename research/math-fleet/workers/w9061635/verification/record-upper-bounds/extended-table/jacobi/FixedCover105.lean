import MultiplierCover

namespace WilsonJacobi
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Covers every residue modulo 105 with 16 prescribed integer multipliers. -/
theorem witness_105 {D : ℕ} (T : Finset ℕ) (large : 2 ≤ D) (val : D=∏ p ∈ T,p)
    (tprime : ∀ p ∈ T,p.Prime) (dis : Disjoint T ({3,5,7} : Finset ℕ)) (oddT : 2 ∉ T)
    (div : 551 ∣ D) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 34*D-1 ∧ ∃ S : Finset ℕ, S.card=T.card+3+2 ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1) := by
  let B : Finset ℕ := {3,5,7}
  let J : List ℕ := [21,7,14,28,15,30,5,20,3,4,10,17,18,19,32,34]
  have card : B.card=3 := by decide +kernel
  have one : ∀ p ∈ insert 2 B,jacobiSym (p:ℤ) 551=1 := by
    intro p hp
    simp only [B,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have result := witness_of_multiplier_cover (Q:=551) (M:=105) (C:=34) T B J
    large val tprime (by decide +kernel) dis oddT (by decide +kernel) (by decide)
    (by decide +kernel) div (by norm_num) one (by decide +kernel) (by decide +kernel)
  simpa only [card] using result

#print axioms witness_105
end WilsonJacobi
