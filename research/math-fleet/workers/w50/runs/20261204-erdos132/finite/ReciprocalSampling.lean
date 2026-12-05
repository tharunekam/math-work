import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.ReciprocalSampling

open Finset
open scoped Classical

noncomputable def time (j : ℕ) : ℝ := (((j+1 : ℕ) : ℝ))⁻¹

theorem time_injective : Function.Injective time := by
  intro i j equal
  have twice := congrArg (fun t : ℝ => t⁻¹) equal
  have cast : ((i+1 : ℕ) : ℝ) = ((j+1 : ℕ) : ℝ) := by simpa only [time,inv_inv] using twice
  have natural : i+1=j+1 := by exact_mod_cast cast
  omega

/-- A finite set of E forbidden real parameters misses at least one of any
E+1 consecutive positive reciprocal denominators above the given offset. -/
theorem window (bad : Finset ℝ) (M : ℕ) :
    ∃ k : ℕ, M < k ∧ k ≤ M+bad.card+1 ∧ (k : ℝ)⁻¹ ∉ bad := by
  classical
  let f (i : ℕ) := time (M+i)
  have injective : Function.Injective f := fun _ _ eq => Nat.add_left_cancel (time_injective eq)
  have exists_good : ∃ i ∈ range (bad.card+1), f i ∉ bad := by
    by_contra! all
    have sub : (range (bad.card+1)).image f ⊆ bad := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact all i (by simpa using hi)
    have size := card_le_card sub
    rw [card_image_of_injective _ injective,card_range] at size
    omega
  obtain ⟨i,hi,good⟩ := exists_good
  have bound := mem_range.mp hi
  exact ⟨M+i+1,by omega,by omega,good⟩

/-- A bounded number of exact positive rational trials also achieves
any required bound on the total displacement. -/
theorem small_window (bad : Finset ℝ) {B ε : ℝ} (positive : 0 < ε)
    (M : ℕ) (large : B/ε < (M : ℝ)) :
    ∃ k : ℕ, M < k ∧ k ≤ M+bad.card+1 ∧ (k : ℝ)⁻¹ ∉ bad ∧ 0 < (k : ℝ)⁻¹ ∧
      B*(k : ℝ)⁻¹ < ε := by
  obtain ⟨k,lo,hi,good⟩ := window bad M
  have kp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have kk : (M : ℝ) < k := by exact_mod_cast lo
  have h : B < (k : ℝ)*ε := (div_lt_iff₀ positive).mp (large.trans kk)
  refine ⟨k,lo,hi,good,inv_pos.mpr kp,?_⟩
  rw [←div_eq_mul_inv]
  exact (div_lt_iff₀ kp).mpr (by simpa only [mul_comm] using h)

theorem small_rational (bad : Finset ℝ) {B ε : ℝ} (positive : 0 < ε) :
    ∃ t : ℚ, 0<t ∧ (t : ℝ)∉bad ∧ B*(t : ℝ)<ε := by
  obtain ⟨M,large⟩ := exists_nat_gt (B/ε)
  obtain ⟨k,lo,_,good,_,size⟩ := small_window bad positive M large
  refine ⟨(k : ℚ)⁻¹,?_,?_,?_⟩
  · exact inv_pos.mpr (Nat.cast_pos.mpr (show 0 < k by omega))
  · simpa using good
  · simpa using size

end Erdos132.ReciprocalSampling
#print axioms Erdos132.ReciprocalSampling.time_injective
#print axioms Erdos132.ReciprocalSampling.window
#print axioms Erdos132.ReciprocalSampling.small_window
#print axioms Erdos132.ReciprocalSampling.small_rational
