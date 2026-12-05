import WitnessIsolation
import W90R3Bound
import W90R4Bound
import W90R5Bound
import W90R6Bound

namespace Erdos142Interval90.Stability

/-- Every progression-free selection keeping at least 34 of the named 40
points has size at most 40 in the full one-based 90-point interval. -/
theorem radius_six (T : Finset ℕ) (inside : T ⊆ Finset.Icc 1 90)
    (free : (T : Set ℕ).IsAPOfLengthFree 4) (near : (original \ T).card ≤ 6) :
    T.card ≤ 40 := by
  have total := balance T
  obtain e | e | e | e | e | e | e : (original \ T).card = 0 ∨ (original \ T).card = 1 ∨
      (original \ T).card = 2 ∨ (original \ T).card = 3 ∨ (original \ T).card = 4 ∨
      (original \ T).card = 5 ∨ (original \ T).card = 6 := by omega
  · have bound := radius0 T inside free (by omega)
    omega
  · have bound := radius1 T inside free (by omega)
    omega
  · have bound := radius2 T inside free (by omega)
    omega
  · have bound := radius3 T inside free (by omega)
    omega
  · have bound := radius4 T inside free (by omega)
    omega
  · have bound := radius5 T inside free (by omega)
    omega
  · have bound := radius6 T inside free (by omega)
    omega

theorem overlap34 (T : Finset ℕ) (inside : T ⊆ Finset.Icc 1 90)
    (free : (T : Set ℕ).IsAPOfLengthFree 4) (near : 34 ≤ (original ∩ T).card) :
    T.card ≤ 40 := by
  apply radius_six T inside free
  have h := Finset.card_sdiff_add_card_eq_card (show original ∩ T ⊆ original by exact Finset.inter_subset_left)
  have eq : original \ (original ∩ T) = original \ T := by ext x; simp; tauto
  rw [eq,original_card] at h
  omega

end Erdos142Interval90.Stability
