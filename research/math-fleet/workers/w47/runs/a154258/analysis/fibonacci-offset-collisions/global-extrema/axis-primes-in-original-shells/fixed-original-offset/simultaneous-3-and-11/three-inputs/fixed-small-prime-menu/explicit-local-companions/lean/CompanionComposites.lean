import CompanionOrders

set_option maxHeartbeats 0
set_option maxRecDepth 1200000
namespace A154258.LocalCompanion
open A154258.KernelPratt A154258.Pocklington

theorem alternate_composite : ¬ alternate.Prime := by
  have witness : ¬ ((2 : ZMod alternate)^(alternate-1) = 1) := by
    exact power_ne_one (lowBits 11577 (alternate-1)) (by decide +kernel) (by decide +kernel)
  intro prime
  letI : Fact alternate.Prime := ⟨prime⟩
  have nz : (2 : ZMod alternate) ≠ 0 := by decide +kernel
  exact witness (ZMod.pow_card_sub_one_eq_one nz)

theorem locally_the_same (k : ℕ) (hpos : 0 < k) (hk : k ≤ 1402) : m^2 % k = B % k := by
  have finite : ∀ t : Fin 1403, t.val = 0 ∨ m^2 % t.val = B % t.val := by decide +kernel
  rcases finite ⟨k,by omega⟩ with zero|eq
  · exact False.elim ((Nat.ne_of_gt hpos) zero)
  · exact eq

def prescribed : List (ℕ × ℕ × ℕ) := [(3,93,719),(3,381,733),(3,297,773),(3,585,709),(3,5337,839),(3,3635,757),(11,991,809),(11,6769,787),(11,635,887),(11,1661,823),(11,779,853),(11,1211,877),(11,7921,907),(11,3635,937),(11,7955,977),(11,8531,953),(27,5,997),(27,237,1019),(27,1601,947),(27,4185,971),(27,65,1039),(27,779,1031),(27,1245,1049),(27,3635,1093),(27,5609,1061),(27,7929,1109),(27,8531,1069)]

def LeastOnce (C : ℕ) (row : ℕ × ℕ × ℕ) : Prop :=
  let q := row.2.2
  let residual := C + row.1 - row.2.1
  q.Prime ∧ residual % (q^2) = q ∧
    ∀ a : Fin q, 1 < a.val → residual % a.val ≠ 0

instance (C : ℕ) (row : ℕ × ℕ × ℕ) : Decidable (LeastOnce C row) := by
  unfold LeastOnce
  infer_instance

theorem all_prescribed_factors (row : ℕ × ℕ × ℕ) (mem : row ∈ prescribed) :
    LeastOnce (m^2) row ∧ LeastOnce B row := by
  have verified : prescribed.all (fun a => decide (LeastOnce (m^2) a ∧ LeastOnce B a)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp verified row mem)

#print axioms alternate_composite
#print axioms locally_the_same
#print axioms all_prescribed_factors
end A154258.LocalCompanion
