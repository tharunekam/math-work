prelude
import RamseyPaleyHashIndexed
import Init.Data.AC

namespace Erdos77PaleyIndexed

open Erdos77PaleyBase Erdos77PaleyCompression Erdos77PaleyPerfectHash

private theorem advance (n : Nat) : hashRows n ≤ hashRows (n+1) := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<200))).mpr
  calc
    _ = (hashRows n * 200^n) * 200 := by rw [Nat.pow_succ,Nat.mul_assoc]
    _ ≤ 201^n * 200 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ 201^n * 201 := Nat.mul_le_mul_left _ (by decide)
    _ = _ := (Nat.pow_succ _ _).symm

theorem five_rows_tail {n : Nat} (hn : 324 ≤ n) : 5 ≤ hashRows n := by
  have growth (d : Nat) : 5 ≤ hashRows (324+d) := by
    induction d with
    | zero => exact five_rows_at_324
    | succ d ih => exact Nat.le_trans ih (advance (324+d))
  exact (show 324+(n-324)=n by omega) ▸ growth (n-324)

theorem floor_lower (n : Nat) (hn : 324 ≤ n) : 1005^n ≤ 2*(hashRows n*5^n)*200^n := by
  have hq : 1 ≤ hashRows n := by have h := five_rows_tail hn; omega
  have hr := Nat.mod_lt (201^n) (Nat.pow_pos (by decide : 0<200) : 0<200^n)
  have he := Nat.div_add_mod (201^n) (200^n)
  change 200^n*hashRows n + 201^n%200^n = 201^n at he
  have hd : 200^n ≤ 200^n*hashRows n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (200^n) hq
  have h : 201^n ≤ 2*(hashRows n*200^n) := by rw [Nat.mul_comm (hashRows n)]; omega
  calc
    _ = 201^n*5^n := by rw [←Nat.mul_pow]
    _ ≤ (2*(hashRows n*200^n))*5^n := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

/-- The true outsider alphabet (including unused outsiders), ten original witness
rows per coordinate and an injective indexing, so these are ordinary distinct words. -/
def FourPacking (n N : Nat) : Prop :=
  ∃ W : Fin N → (Fin n → Nat) × (Fin n → Nat), Function.Injective W ∧
    (∀ a j, (W a).1 j ∈ outside ∧ (W a).2 j ∈ outside) ∧
    ∀ p q : Fin n → Fin 10, ∀ f : Fin 5 → Fin N, Function.Injective f →
      ¬ (∀ i j, (actualRows[(p j).val]?.getD []).contains ((W (f i)).1 j) = true ∧
               (actualRows[(q j).val]?.getD []).contains ((W (f i)).2 j) = true)

theorem four_list_of_supply {n : Nat} (hn : 324 ≤ n)
    (supply : ∃ H : Fin (hashRows n) → Fin n → Fin 5, FivePerfect H) :
    FourPacking n (hashRows n*5^n) ∧ 1005^n ≤ 2*(hashRows n*5^n)*200^n := by
  obtain ⟨H,hH⟩ := supply
  exact ⟨indexed_packing (five_rows_tail hn) H hH, floor_lower n hn⟩

end Erdos77PaleyIndexed
#print axioms Erdos77PaleyIndexed.five_rows_tail
#print axioms Erdos77PaleyIndexed.floor_lower
#print axioms Erdos77PaleyIndexed.four_list_of_supply
