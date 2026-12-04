module

public import DecidablePrefixes
public import OMAReductions.R_Erdos41_erdos_41_R2

/-!
# An exact finite-deadline formulation of Erdős Problem 41

The liminf-to-enumeration estimates are from the canonical R2 reduction by
@mucoucah. The finite inverse system and the conversion of eventual bounds to
uniform per-index deadlines are explicit here.
-/
public section

namespace Erdos41.PrefixSearch

open Filter Set OMA.R_Erdos41_erdos_41_R2

theorem root_iff_finite_deadline_obstruction :
    (type_of% @Erdos41.erdos_41) ↔
      ∀ D : ℕ, ∃ n : ℕ, ¬ Nonempty (Prefix (fun i => D * (i+1)^3) n) := by
  classical
  constructor
  · intro hroot D
    by_contra! h
    obtain ⟨f, hf, hc, hB⟩ := (infinite_iff_all_prefixes _).mpr h
    have hi : (range f).Infinite := Set.infinite_range_of_injective hf.injective
    have hD : D ≤ (D+1)^3 := by nlinarith [Nat.zero_le (D^2), Nat.zero_le (D^3)]
    have hb : ∀ᶠ i : ℕ in atTop, f i ≤ ((D+1) * (i+1))^3 := by
      apply Filter.Eventually.of_forall
      intro i
      rw [mul_pow]
      exact (hc i).trans (Nat.mul_le_mul_right _ hD)
    have hp := liminf_pos_of_scaled_count hB (3*(D+1)) (by positivity)
      (scaled_count_of_enumeration_le_cube hf (D+1) hb)
    exact hp.ne' (hroot _ hB hi)
  · intro h A hB hi
    by_contra hz
    obtain ⟨d, _, hd⟩ := (liminf_ne_zero_iff_cubic_enumeration hB hi).mp hz
    obtain ⟨k, hk⟩ := eventually_atTop.mp hd
    let f := Nat.nth (· ∈ A)
    have hf : StrictMono f := Nat.nth_strictMono hi
    let D := max (d^3) (f k)
    have hc (i : ℕ) : f i ≤ D * (i+1)^3 := by
      by_cases hik : k ≤ i
      · have hx := hk i hik
        rw [mul_pow] at hx
        exact hx.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
      · have hiD : f i ≤ D := (hf.monotone (Nat.le_of_not_ge hik)).trans (le_max_right _ _)
        exact hiD.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hr : range f = A := Nat.range_nth_of_infinite hi
    have hp := (infinite_iff_all_prefixes (fun i => D * (i+1)^3)).mp
      ⟨f, hf, hc, hr.symm ▸ hB⟩
    obtain ⟨n, hn⟩ := h D
    exact hn (hp n)

/-- The original research question has a computable finite witness for each
proposed cubic bound. No uniform bound on the witness depth is asserted. -/
theorem root_iff_computable_deadline_obstruction :
    (type_of% @Erdos41.erdos_41) ↔
      ∀ D : ℕ, ∃ n : ℕ, prefixExists (fun i => D * (i+1)^3) n = false := by
  simpa only [← prefixExists_spec, Bool.not_eq_true] using root_iff_finite_deadline_obstruction

end Erdos41.PrefixSearch
