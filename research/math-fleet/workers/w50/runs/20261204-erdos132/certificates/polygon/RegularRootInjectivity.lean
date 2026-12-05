import RegularRootCovers

namespace Erdos132.RegularRootParameters

theorem direction_zero_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (direction n 0) := by
  intro i j h
  rw [direction_as_power n i, direction_as_power n j] at h
  exact Fin.ext ((Complex.isPrimitiveRoot_exp n hn.ne').pow_inj i.isLt j.isLt h)

theorem direction_one_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (direction n 1) := by
  intro i j h
  apply direction_zero_injective hn
  apply mul_left_cancel₀ (show halfTurn n ≠ 0 from Complex.exp_ne_zero _)
  simpa only [halfTurn_mul] using h

theorem direction_injective {n p : ℕ} (hn : 0 < n) (hp : p ≤ 1) :
    Function.Injective (direction n p) := by
  have cases : p = 0 ∨ p = 1 := by omega
  rcases cases with rfl | rfl
  · exact direction_zero_injective hn
  · exact direction_one_injective hn

theorem unique_root_residue {n : ℕ} (hn : 0 < n) (z : ℂ) (hz : z ^ n = 1) :
    ∃! j : Fin n, direction n 0 j = z := by
  have member : z ∈ Set.range (direction n 0) := by
    rw [range_direction_zero hn]
    exact hz
  obtain ⟨j, h⟩ := member
  exact ⟨j, h, fun k hk => direction_zero_injective hn (hk.trans h.symm)⟩

end Erdos132.RegularRootParameters
#print axioms Erdos132.RegularRootParameters.direction_injective
#print axioms Erdos132.RegularRootParameters.unique_root_residue
