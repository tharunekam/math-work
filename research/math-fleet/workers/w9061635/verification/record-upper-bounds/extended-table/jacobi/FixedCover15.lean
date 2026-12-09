import MultiplierCover

namespace WilsonJacobi
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Covers every residue modulo 15 with 5 prescribed integer multipliers. -/
theorem witness_15 {D : ℕ} (T : Finset ℕ) (large : 2≤D) (val : D=∏ p∈T,p)
    (tprime : ∀ p∈T,p.Prime) (dis : Disjoint T ({3,5} : Finset ℕ)) (oddT : 2∉T)
    (div : 71∣D) :
    ∃ r : ℕ, 1≤r ∧ r≤7*D-1 ∧ ∃ S : Finset ℕ, S.card=T.card+2+2 ∧
      (∀ p∈S,p.Prime) ∧ (∏ p∈S,p)∣r*(r+1) := by
  let B : Finset ℕ := {3,5}
  let J : List ℕ := [5,1,3,4,7]
  have card : B.card=2 := by decide +kernel
  rw [←card]
  apply witness_of_multiplier_cover (Q:=71) (M:=15) T B J large val tprime
    (by decide +kernel) dis oddT (by decide +kernel) (by decide) (by decide +kernel)
    div (by norm_num)
  · intro p hp
    simp only [B,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

#print axioms witness_15
end WilsonJacobi
