import EarlyDifferenceCase
import PowerEndpointDensity

/-!
# Power Endpoint Sidon Case
-/

namespace PowerEndpointCase

open Set Filter EarlyDifferenceCase PowerEndpointDensity

/-- A zero lower density at any fixed exponent 1+1/m supplies the stock counting conclusion. -/
theorem liminf_zero_of_sparse_power_differences (A : Set ℕ) (hinf : A.Infinite) (sid : IsSidon A)
    (m : ℕ) (hm : 1 ≤ m)
    (sparse : liminf (fun W : ℕ ↦ ENNReal.ofReal ((powerCount A m W:ℝ)/W)) atTop = 0) :
    liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ Icc 1 x).ncard / (x:ℝ)^(1/2:ℝ) * Real.log x^(1/2:ℝ))) atTop = 0 := by
  apply liminf_of_no_capped_enumeration A hinf sid
  intro a hr D h
  obtain ⟨C,hCpos,N,hlarge⟩ := power_at_all_large_widths h m hm
  have hC : (0:ℝ) < C := by exact_mod_cast hCpos
  have hf : ∃ᶠ W : ℕ in atTop, ENNReal.ofReal ((powerCount A m W:ℝ)/W) <
      ENNReal.ofReal (1/(C:ℝ)) := by
    apply Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
    rw [sparse]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨W,hw,hsmall⟩ := Filter.frequently_atTop.mp hf (max 1 N)
  have pos : (0:ℝ) < W := by exact_mod_cast (show 0<W from (Nat.le_max_left 1 N).trans hw)
  have upper : ((powerCount A m W:ℝ)/W) < 1/(C:ℝ) := by
    by_contra! hn
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hn)) hsmall
  have low := hlarge W ((Nat.le_max_right 1 N).trans hw)
  rw [hr] at low
  change W ≤ C*powerCount A m W at low
  have rr : (W:ℝ) ≤ (C:ℝ)*(powerCount A m W:ℝ) := by exact_mod_cast low
  have := (div_lt_div_iff₀ pos hC).mp upper
  nlinarith

end PowerEndpointCase
