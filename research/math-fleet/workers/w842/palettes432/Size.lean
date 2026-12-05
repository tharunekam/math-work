import FamilySpec

namespace EricksonFamily

theorem spec_budget {n k c : Nat} (h : Spec n k) (positive : 0<k) (total : k≤c)
    (four : 4≤c) : 0<n ∧ n≤2*c := by
  obtain ⟨a,b,e,d,cap,eq⟩ := h
  constructor
  · by_cases zero : n=0
    · subst n
      simp at eq
      omega
    · omega
  · by_cases big : 9≤n
    · have scaled := Nat.mul_le_mul_left n (show 8≤n-1 by omega)
      rw [Nat.mul_comm n 8] at scaled
      omega
    · omega

end EricksonFamily
