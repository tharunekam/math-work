import MultiplierCover

namespace WilsonJacobi
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Covers every residue modulo 1155 with 41 prescribed integer multipliers. -/
theorem witness_1155 {D : ℕ} (T : Finset ℕ) (large : 2 ≤ D) (val : D=∏ p ∈ T,p)
    (tprime : ∀ p ∈ T,p.Prime) (dis : Disjoint T ({3,5,7,11} : Finset ℕ)) (oddT : 2 ∉ T)
    (div : 1679 ∣ D) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 293*D-1 ∧ ∃ S : Finset ℕ, S.card=T.card+4+2 ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1) := by
  let B : Finset ℕ := {3,5,7,11}
  let J : List ℕ := [231,77,154,165,33,55,198,220,105,210,22,35,140,187,245,253,44,99,110,143,209,98,203,273,7,15,30,37,42,48,59,84,112,119,135,142,164,183,247,269,293]
  have card : B.card=4 := by decide +kernel
  have one : ∀ p ∈ insert 2 B,jacobiSym (p:ℤ) 1679=1 := by
    intro p hp
    simp only [B,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have result := witness_of_multiplier_cover (Q:=1679) (M:=1155) (C:=293) T B J
    large val tprime (by decide +kernel) dis oddT (by decide +kernel) (by decide)
    (by decide +kernel) div (by norm_num) one (by decide +kernel) (by decide +kernel)
  simpa only [card] using result

#print axioms witness_1155
end WilsonJacobi
