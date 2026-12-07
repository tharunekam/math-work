import OMAStatements.S_oeis_a085807
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace MathFleet.W853

/-- Each occupied distance contributes its reference weight to the corresponding
coordinate of the logarithmic score. This includes the empty derangement sum. -/
theorem reference_band_log_identity (n : ℕ) (base target : ℕ → ℕ)
    (hb : Set.MapsTo base (Set.Ico 1 n) (Set.Ico 1 n))
    (ht : Set.MapsTo target (Set.Ico 1 n) (Set.Ico 1 n)) :
    let gap (σ : Equiv.Perm (Fin n)) (i : Fin n) := ((i.val : ℤ) - ((σ i).val : ℤ)).natAbs
    let der := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ i)
    let w (g : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) : ℝ := ∏ i : Fin n, (g (gap σ i) : ℝ)
    (∑ σ ∈ der, w base σ * Real.log (w target σ / w base σ)) =
      ∑ k : Fin n, (∑ σ ∈ der, ∑ i : Fin n, if gap σ i = k.val then w base σ else 0) *
        Real.log ((target k.val : ℝ) / (base k.val : ℝ)) := by
  classical
  let d (σ : Equiv.Perm (Fin n)) (i : Fin n) := ((i.val : ℤ) - ((σ i).val : ℤ)).natAbs
  let der := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ i)
  let w (g : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) : ℝ := ∏ i : Fin n, (g (d σ i) : ℝ)
  let score (k : ℕ) : ℝ := Real.log ((target k : ℝ) / (base k : ℝ))
  change (∑ σ ∈ der, w base σ * Real.log (w target σ / w base σ)) =
    ∑ k : Fin n, (∑ σ ∈ der, ∑ i : Fin n, if d σ i = k.val then w base σ else 0) * score k.val
  have dlt (σ : Equiv.Perm (Fin n)) (i : Fin n) : d σ i < n := by
    have hi := i.isLt
    have hj := (σ i).isLt
    dsimp [d]
    rcases Int.natAbs_eq ((i.val : ℤ) - ((σ i).val : ℤ)) with h | h <;> omega
  have row (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ der) :
      Real.log (w target σ / w base σ) = ∑ i : Fin n, score (d σ i) := by
    have hs := (Finset.mem_filter.mp hσ).2
    have mem (i : Fin n) : d σ i ∈ Set.Ico 1 n := by
      refine ⟨?_, dlt σ i⟩
      have hne : i.val ≠ (σ i).val := fun e => hs i (Fin.ext e.symm)
      dsimp [d]
      rcases Int.natAbs_eq ((i.val : ℤ) - ((σ i).val : ℤ)) with h | h <;> omega
    have positive {g : ℕ → ℕ} (hg : Set.MapsTo g (Set.Ico 1 n) (Set.Ico 1 n))
        (i : Fin n) : 0 < (g (d σ i) : ℝ) := by
      have hn : 0 < g (d σ i) := (hg (mem i)).1
      exact_mod_cast hn
    have hp : 0 < w target σ := Finset.prod_pos fun i _ => positive ht i
    have hq : 0 < w base σ := Finset.prod_pos fun i _ => positive hb i
    rw [Real.log_div hp.ne' hq.ne']
    change Real.log (∏ i : Fin n, (target (d σ i) : ℝ)) -
      Real.log (∏ i : Fin n, (base (d σ i) : ℝ)) = _
    rw [Real.log_prod (fun i _ => (positive ht i).ne'),
      Real.log_prod (fun i _ => (positive hb i).ne'), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => (Real.log_div (positive ht i).ne' (positive hb i).ne').symm)
  have split (σ : Equiv.Perm (Fin n)) (i : Fin n) (c : ℝ) :
      (∑ k : Fin n, (if d σ i = k.val then c else 0) * score k.val) = c * score (d σ i) := by
    let j : Fin n := ⟨d σ i, dlt σ i⟩
    have eqv (k : Fin n) : (d σ i = k.val) ↔ j = k := ⟨Fin.ext, congrArg Fin.val⟩
    simp_rw [eqv, ite_mul, zero_mul]
    simp [j]
  calc
    _ = ∑ σ ∈ der, ∑ i : Fin n, w base σ * score (d σ i) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [row σ hσ, Finset.mul_sum]
    _ = ∑ σ ∈ der, ∑ k : Fin n,
        (∑ i : Fin n, if d σ i = k.val then w base σ else 0) * score k.val := by
      apply Finset.sum_congr rfl
      intro σ _
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact (split σ i (w base σ)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      exact (Finset.sum_mul _ _ _).symm

end MathFleet.W853
