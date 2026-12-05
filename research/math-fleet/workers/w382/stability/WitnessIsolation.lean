import W90R0Bound
import W90R1Bound
import W90R2Bound
import SharpWitness90Finset

namespace Erdos142Interval90.Stability
open FourAP90

/-- No other 40-point progression-free selection differs from the standard
example in fewer than three deletions. This also excludes every larger set
in the same neighborhood. -/
theorem isolated_two (T : Finset ℕ) (inside : T ⊆ Finset.Icc 1 90)
    (free : (T : Set ℕ).IsAPOfLengthFree 4) (near : (original \ T).card ≤ 2)
    (large : 40 ≤ T.card) : T = original := by
  have total := balance T
  by_cases veryNear : (original \ T).card ≤ 1
  · have outside := radius1 T inside free veryNear
    exact original_of_size (by omega) large
  · have outside := radius2 T inside free near
    omega

/-- The first possible deletion distance is attained by an explicit exchange. -/
def alternative : Finset ℕ := (original \ {16,45,50}) ∪ {18,32,44}

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def legal : Prop :=
  ∀ a : Fin 91, ∀ d : Fin 30, 0 < d.val →
    ¬ (a.val ∈ alternative ∧ a.val+d.val ∈ alternative ∧
      a.val+2*d.val ∈ alternative ∧ a.val+3*d.val ∈ alternative)

private instance : Decidable legal := by unfold legal; infer_instance

private theorem in_range : alternative ⊆ Finset.Icc 1 90 := by decide +kernel

theorem alternative_free : (alternative : Set ℕ).IsAPOfLengthFree 4 := by
  have certificate : legal := by decide +kernel
  intro T sub isAP
  obtain ⟨a,d,card,terms⟩ := isAP
  have mem (i : ℕ) (hi : i < 4) : a + i*d ∈ T := by
    rw [terms]
    exact ⟨i,by exact_mod_cast hi,by simp⟩
  have positive : 0 < d := by
    by_contra! bad
    have zero : d = 0 := Nat.eq_zero_of_le_zero bad
    have single : T = {a} := by
      apply Set.Subset.antisymm
      · rw [terms,zero]
        rintro _ ⟨i,-,rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using mem 0 (by decide)
    rw [single] at card
    norm_num at card
  have hit (i : ℕ) (hi : i < 4) : a+i*d ∈ alternative := sub (mem i hi)
  have lo : a ∈ alternative := by simpa using hit 0 (by decide)
  have one : a+d ∈ alternative := by simpa using hit 1 (by decide)
  have last := Finset.mem_Icc.mp (in_range (hit 3 (by decide)))
  have first := Finset.mem_Icc.mp (in_range lo)
  exact (certificate ⟨a,by omega⟩ ⟨d,by omega⟩ positive
    ⟨lo,one,hit 2 (by decide),hit 3 (by decide)⟩).elim

theorem nearest_other :
    (∀ T : Finset ℕ, T ⊆ Finset.Icc 1 90 → (T : Set ℕ).IsAPOfLengthFree 4 →
      40 ≤ T.card → T ≠ original → 3 ≤ (original \ T).card) ∧
    (∃ T : Finset ℕ, T ⊆ Finset.Icc 1 90 ∧ (T : Set ℕ).IsAPOfLengthFree 4 ∧ T.card = 40 ∧
      (original \ T).card = 3 ∧ (T \ original).card = 3) := by
  constructor
  · intro T inside free large different
    by_contra! near
    exact different (isolated_two T inside free (by omega) large)
  · exact ⟨alternative,in_range,alternative_free,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Erdos142Interval90.Stability
