import W57LatticeCount
import OMAReductions.R_Erdos99_erdos_99_R2
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.ZMod.Basic

/-!
A finite-residue proof of the upper bound already recorded by
`E99.UpperBound.diam_sq_le_of_isMinOn` in the FP19 development.
The residue-class competitor also tracks integer lattice differences.
Prior proof and provenance: https://github.com/factory-ahmet-demirbas/erdos99-reduction/blob/6ac62e9246e8433fd5cec887b956282201c992be/writeup/erdos99.md
-/

open Set Metric EuclideanGeometry
open OMA.R_Erdos99_erdos_99_R2

namespace W57.Lattice

/-- Finer-mesh lattice points of the same residue class are separated by
at least the modulus, in units of the finer mesh. -/
theorem residue_separation (k : ℕ) (z w : ℤ × ℤ) (hne : z ≠ w)
    (hx : (z.1 : ZMod k) = (w.1 : ZMod k))
    (hy : (z.2 : ZMod k) = (w.2 : ZMod k)) :
    (k : ℝ) ≤ dist (point z) (point w) := by
  obtain ⟨u, hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub w.1 z.1 k).mp hx.symm
  obtain ⟨v, hv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub w.2 z.2 k).mp hy.symm
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    rw [h.1, mul_zero] at hu
    rw [h.2, mul_zero] at hv
    exact hne (Prod.ext (sub_eq_zero.mp hu) (sub_eq_zero.mp hv))
  have hsub : point z - point w =
      WithLp.toLp 2 ![((z.1 - w.1 : ℤ) : ℝ) + ((z.2 - w.2 : ℤ) : ℝ) / 2,
        Real.sqrt 3 / 2 * ((z.2 - w.2 : ℤ) : ℝ)] := by
    ext i
    fin_cases i <;> simp [point] <;> ring
  have hs : (k : ℝ) ^ 2 ≤ dist (point z) (point w) ^ 2 := by
    rw [dist_eq_norm, hsub, hex_norm_sq, hu, hv]
    push_cast
    calc (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * 1 := by ring
      _ ≤ (k : ℝ) ^ 2 * ((u : ℝ) ^ 2 + (u : ℝ) * v + (v : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hex_int_quad_pos huv) (sq_nonneg _)
      _ = _ := by ring
  exact (sq_le_sq₀ (Nat.cast_nonneg _) dist_nonneg).mp hs

/-- A single residue class supplies a unit-separated competitor of any desired
cardinality after rescaling. The diameter error tends to zero as the mesh is
refined. -/
theorem residue_competitor (n k : ℕ) (hk : 0 < k) :
    ∃ T : Finset (ℤ × ℤ), T.card = n ∧
      (∀ z ∈ T, ∀ w ∈ T, z ≠ w → (k : ℝ) ≤ dist (point z) (point w)) ∧
      ∀ z ∈ T, ∀ w ∈ T, dist (point z) (point w) ≤
        (k : ℝ) * Real.sqrt (2 * Real.sqrt 3 / Real.pi * ((n - 1 : ℕ) : ℝ)) + 5 / 2 := by
  classical
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  let color (z : ℤ × ℤ) : ZMod k × ZMod k := (z.1, z.2)
  obtain ⟨S, hcard, hnorm⟩ := centered_count (k ^ 2 * (n - 1))
  have hcols : (Finset.univ : Finset (ZMod k × ZMod k)).card = k ^ 2 := by
    simp [Fintype.card_prod, ZMod.card, pow_two]
  obtain ⟨c, _, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S) (t := (Finset.univ : Finset (ZMod k × ZMod k))) (f := color) (n := n - 1)
    (fun _ _ => Finset.mem_univ _) (by rwa [hcols])
  have hchoose : n ≤ (S.filter (fun z => color z = c)).card := by omega
  obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq hchoose
  have hsqrt : Real.sqrt (2 * Real.sqrt 3 / Real.pi * ((k ^ 2 * (n - 1) : ℕ) : ℝ)) =
      (k : ℝ) * Real.sqrt (2 * Real.sqrt 3 / Real.pi * ((n - 1 : ℕ) : ℝ)) := by
    rw [show 2 * Real.sqrt 3 / Real.pi * ((k ^ 2 * (n - 1) : ℕ) : ℝ) =
        (k : ℝ) ^ 2 * (2 * Real.sqrt 3 / Real.pi * ((n - 1 : ℕ) : ℝ)) by
          rw [Nat.cast_mul, Nat.cast_pow]
          ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  refine ⟨T, hTcard, ?_, ?_⟩
  · intro z hz w hw hne
    have hcol := (Finset.mem_filter.mp (hT hz)).2.trans (Finset.mem_filter.mp (hT hw)).2.symm
    exact residue_separation k z w hne (congrArg Prod.fst hcol) (congrArg Prod.snd hcol)
  · intro z hz w hw
    have h1 := hnorm z (Finset.mem_filter.mp (hT hz)).1
    have h2 := hnorm w (Finset.mem_filter.mp (hT hw)).1
    rw [hsqrt] at h1 h2
    have h3 := dist_triangle (point z) 0 (point w)
    rw [dist_zero_right, dist_zero_left] at h3
    linarith

/-- The averaged triangular-lattice competitor bounds the diameter of every
actual minimizer. The strict lattice count yields the shift by one. -/
theorem minimum_diameter_le {A : Finset ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A) :
    diam (A : Set ℝ²) ≤ Real.sqrt (2 * Real.sqrt 3 / Real.pi * ((A.card - 1 : ℕ) : ℝ)) := by
  classical
  let D := diam (A : Set ℝ²)
  let t := Real.sqrt (2 * Real.sqrt 3 / Real.pi * ((A.card - 1 : ℕ) : ℝ))
  change D ≤ t
  by_contra! hlt
  have hgap : 0 < D - t := sub_pos.mpr hlt
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / (D - t))
  have hkpos : 0 < (k : ℝ) := lt_trans (div_pos (by norm_num) hgap) hk
  have hkNat : 0 < k := by exact_mod_cast hkpos
  have hlarge := (div_lt_iff₀ hgap).mp hk
  obtain ⟨T, hcard, hsep, hwidth⟩ := residue_competitor A.card k hkNat
  let e : ↥A ≃ ↥T := Finset.equivOfCardEq hcard.symm
  let f (p : ℝ²) : ℝ² :=
    if hp : p ∈ A then (k : ℝ)⁻¹ • point (e ⟨p, hp⟩).val else 0
  have hdist (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) :
      dist (f p) (f q) = dist (point (e ⟨p, hp⟩).val) (point (e ⟨q, hq⟩).val) / k := by
    simp only [f, dif_pos hp, dif_pos hq, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hkpos), div_eq_inv_mul]
  apply no_separated_improvement hA hmin f
  · intro p hp q hq hne
    rw [hdist p hp q hq]
    apply (le_div_iff₀ hkpos).mpr
    rw [one_mul]
    apply hsep _ (e ⟨p, hp⟩).property _ (e ⟨q, hq⟩).property
    intro he
    apply hne
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  · intro p hp q hq
    rw [hdist p hp q hq]
    apply (div_lt_iff₀ hkpos).mpr
    have hw : dist (point (e ⟨p, hp⟩).val) (point (e ⟨q, hq⟩).val) ≤ (k : ℝ) * t + 5 / 2 :=
      hwidth _ (e ⟨p, hp⟩).property _ (e ⟨q, hq⟩).property
    change _ < D * (k : ℝ)
    linarith

#print axioms residue_separation
#print axioms residue_competitor
#print axioms minimum_diameter_le

end W57.Lattice
