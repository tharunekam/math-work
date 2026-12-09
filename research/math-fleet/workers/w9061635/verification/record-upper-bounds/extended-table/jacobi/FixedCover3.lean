import MultiplierCover

namespace WilsonJacobi
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Covers every residue modulo 3 with 2 prescribed integer multipliers. -/
theorem witness_3 {D : ℕ} (T : Finset ℕ) (large : 2 ≤ D) (val : D=∏ p ∈ T,p)
    (tprime : ∀ p ∈ T,p.Prime) (dis : Disjoint T ({3} : Finset ℕ)) (oddT : 2 ∉ T)
    (div : 23 ∣ D) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2*D-1 ∧ ∃ S : Finset ℕ, S.card=T.card+1+2 ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1) := by
  let B : Finset ℕ := {3}
  let J : List ℕ := [1,2]
  have card : B.card=1 := by decide +kernel
  have one : ∀ p ∈ insert 2 B,jacobiSym (p:ℤ) 23=1 := by
    intro p hp
    simp only [B,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have result := witness_of_multiplier_cover (Q:=23) (M:=3) (C:=2) T B J
    large val tprime (by decide +kernel) dis oddT (by decide +kernel) (by decide)
    (by decide +kernel) div (by norm_num) one (by decide +kernel) (by decide +kernel)
  simpa only [card] using result

#print axioms witness_3
end WilsonJacobi
