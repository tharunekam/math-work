import W69SqrtPrefix
import W69ResidueEnergy

/-! # A finite harmonic bound for Sidon sets supported on few residue classes -/

namespace Erdos1191Research

open Finset

/-- If every bin prefix has at least `c * sqrt k` marks, the occupied residue
classes bound the square of that coefficient times the harmonic number. -/
theorem sifted_harmonic_prefix_bound (F : Finset ℕ) (hF : IsSidon (F : Set ℕ))
    (m t K : ℕ) (hm : 0 < m) (ht : 0 < t) (c : ℝ) (hc : 0 ≤ c)
    (hprefix : ∀ k ≤ K, c * Real.sqrt (k : ℝ) ≤
      ∑ j ∈ Finset.range k, ((F.filter (fun a => a / t = j)).card : ℝ)) :
    c ^ 2 * (∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1)) ≤
      4 * ((F.image (fun a => a % m)).card : ℝ) *
        ((F.card : ℝ) + 2 * (((t - 1) / m : ℕ) : ℝ)) := by
  have lower := sqrt_prefix_harmonic_energy K
    (fun j => ((F.filter (fun a => a / t = j)).card : ℝ)) c hc hprefix
  have upper : (∑ j ∈ Finset.range K, ((F.filter (fun a => a / t = j)).card : ℝ) ^ 2) ≤
      ((F.image (fun a => a % m)).card : ℝ) *
        ((F.card : ℝ) + 2 * (((t - 1) / m : ℕ) : ℝ)) := by
    exact_mod_cast residue_support_bin_energy F hF m t hm ht (Finset.range K)
  linarith only [lower, upper]

/-- In finitely many consecutive bins, some nonempty prefix realizes the
harmonic bound. A prefix may itself contain zero marks. -/
theorem exists_sifted_harmonic_prefix (F : Finset ℕ) (hF : IsSidon (F : Set ℕ))
    (m t K : ℕ) (hm : 0 < m) (ht : 0 < t) (hK : 0 < K) :
    ∃ k ∈ Finset.Icc 1 K,
      (∑ j ∈ Finset.range k, ((F.filter (fun a => a / t = j)).card : ℝ)) ^ 2 *
          (∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1)) ≤
        4 * (k : ℝ) * ((F.image (fun a => a % m)).card : ℝ) *
          ((F.card : ℝ) + 2 * (((t - 1) / m : ℕ) : ℝ)) := by
  let B (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, ((F.filter (fun a => a / t = j)).card : ℝ)
  let score (k : ℕ) : ℝ := B k / Real.sqrt (k : ℝ)
  have nonempty : (Finset.Icc 1 K).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  obtain ⟨k, hk, least⟩ := (Finset.Icc 1 K).exists_min_image score nonempty
  have hknat : 0 < k := (Finset.mem_Icc.mp hk).1
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hknat
  have sqrtpos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hkpos
  have posB (i : ℕ) : 0 ≤ B i := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have score_nonneg : 0 ≤ score k := div_nonneg (posB k) sqrtpos.le
  have hprefix (i : ℕ) (hi : i ≤ K) : score k * Real.sqrt (i : ℝ) ≤ B i := by
    by_cases hz : i = 0
    · subst i
      simp [B]
    · have ipos : 0 < (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      have cmp : score k ≤ B i / Real.sqrt (i : ℝ) :=
        least i (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz, hi⟩)
      exact (le_div_iff₀ (Real.sqrt_pos.2 ipos)).mp cmp
  have bound := sifted_harmonic_prefix_bound F hF m t K hm ht (score k) score_nonneg hprefix
  have eqB : B k = score k * Real.sqrt (k : ℝ) :=
    ((div_eq_iff sqrtpos.ne').mp (show B k / Real.sqrt (k : ℝ) = score k from rfl))
  have hsquare : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hkpos.le
  refine ⟨k, hk, ?_⟩
  change (B k) ^ 2 * _ ≤ _
  rw [eqB, mul_pow, hsquare]
  calc
    _ = (k : ℝ) * ((score k) ^ 2 * (∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1))) := by ring
    _ ≤ (k : ℝ) * (4 * ((F.image (fun a => a % m)).card : ℝ) *
          ((F.card : ℝ) + 2 * (((t - 1) / m : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left bound hkpos.le
    _ = _ := by ring

end Erdos1191Research
