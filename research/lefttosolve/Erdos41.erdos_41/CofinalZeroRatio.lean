module
prelude
public import CubicRootLiminf

@[expose] public section
namespace Erdos41.CofinalZeroRatio
open Filter

/-- Arbitrarily high integer cubic prices on cofinal physical counts force zero real liminf. -/
theorem zero (c : Nat → Nat)
    (tests : ∀ p : Nat, 0 < p → ∀ n, ∃ N, n ≤ N ∧ p * (c N)^3 < N) :
    atTop.liminf (fun N => (c N : ℝ)/(N : ℝ)^(1/3 : ℝ))=0 := by
  let f (N : Nat) : ℝ := (c N : ℝ)/(N : ℝ)^(1/3 : ℝ)
  have low (p : Nat) (hp : 0 < p) (n : Nat) : ∃ N, n ≤ N ∧ p*(c N)^3<1*N := by
    simpa only [Nat.one_mul] using tests p hp n
  have freq : ∃ᶠ N : Nat in atTop, f N≤1 := by
    apply frequently_atTop.mpr
    intro n
    obtain ⟨N,le,h⟩ := low 1 (by decide) (n+1)
    have b := CubicRootLiminf.ratio (c N) N 1 1 (by omega) (by decide) h.le
    exact ⟨N,by omega,by simpa [f] using b⟩
  have nonneg (N : Nat) : 0 ≤ f N :=
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  change atTop.liminf f = 0
  apply le_antisymm
  · apply le_of_not_gt
    intro pos
    obtain ⟨k,large⟩ := exists_nat_gt (1 / atTop.liminf f)
    have kp : 0<(k : ℝ) := (one_div_pos.mpr pos).trans large
    have kn : 0<k := Nat.cast_pos.mp kp
    have kr := CubicRootLiminf.bound c (k^3) 1 (Nat.pow_pos kn) (low _ (Nat.pow_pos kn))
    have ident : ((1 : ℝ) / ((k^3 : Nat) : ℝ)) ^ (1/3 : ℝ) = (k : ℝ)⁻¹ := by
      simpa only [Nat.cast_pow, one_div, inv_pow, Nat.cast_ofNat] using
        Real.pow_rpow_inv_natCast (n:=3) (x:=(k:ℝ)⁻¹) (inv_nonneg.mpr kp.le) (by decide)
    change atTop.liminf f ≤ ((1 : Nat) / ((k^3 : Nat) : ℝ)) ^ (1/3 : ℝ) at kr
    rw [Nat.cast_one,ident] at kr
    have sm : (k : ℝ)⁻¹ < atTop.liminf f :=
      (inv_lt_comm₀ kp pos).2 (by simpa only [one_div] using large)
    exact (not_lt_of_ge kr) sm
  · exact le_liminf_of_le (Filter.IsCoboundedUnder.of_frequently_le freq)
      (Filter.Eventually.of_forall nonneg)

end Erdos41.CofinalZeroRatio
#print axioms Erdos41.CofinalZeroRatio.zero
