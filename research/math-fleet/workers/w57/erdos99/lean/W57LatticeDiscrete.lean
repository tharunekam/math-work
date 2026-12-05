import W57LatticeMean

open Set Metric EuclideanGeometry
open OMA.R_Erdos99_erdos_99_R2

namespace W57.Lattice

abbrev Index := ℤ × ℤ

def quad (z w : Index) : ℤ :=
  (z.1 - w.1) ^ 2 + (z.1 - w.1) * (z.2 - w.2) + (z.2 - w.2) ^ 2

theorem dist_point_sq (z w : Index) : dist (point z) (point w) ^ 2 = (quad z w : ℝ) := by
  have hsub : point z - point w =
      WithLp.toLp 2 ![((z.1 - w.1 : ℤ) : ℝ) + ((z.2 - w.2 : ℤ) : ℝ) / 2,
        Real.sqrt 3 / 2 * ((z.2 - w.2 : ℤ) : ℝ)] := by
    ext i
    fin_cases i <;> simp [point] <;> ring
  rw [dist_eq_norm, hsub, hex_norm_sq]
  simp [quad]

theorem unit_separated (z w : Index) (h : z ≠ w) : 1 ≤ dist (point z) (point w) := by
  simpa using residue_separation 1 z w h (Subsingleton.elim _ _) (Subsingleton.elim _ _)

theorem injective_point : Function.Injective point := by
  intro z w he
  by_contra h
  have := unit_separated z w h
  rw [he, dist_self] at this
  linarith

/-- Rebasing two equal residues gives exact integer coordinates after
dividing by the modulus. -/
theorem exists_quotient (k : ℕ) (z b : Index)
    (hx : (z.1 : ZMod k) = (b.1 : ZMod k))
    (hy : (z.2 : ZMod k) = (b.2 : ZMod k)) :
    ∃ d : Index, point z = point b + (k : ℝ) • point d := by
  obtain ⟨u, hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b.1 z.1 k).mp hx.symm
  obtain ⟨v, hv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b.2 z.2 k).mp hy.symm
  have h1 : (z.1 : ℝ) - (b.1 : ℝ) = (k : ℝ) * (u : ℝ) := by exact_mod_cast hu
  have h2 : (z.2 : ℝ) - (b.2 : ℝ) = (k : ℝ) * (v : ℝ) := by exact_mod_cast hv
  refine ⟨(u,v), ?_⟩
  have hz1 : (z.1 : ℝ) = (b.1 : ℝ) + (k : ℝ) * (u : ℝ) := by linarith
  have hz2 : (z.2 : ℝ) = (b.2 : ℝ) + (k : ℝ) * (v : ℝ) := by linarith
  ext i
  fin_cases i <;> simp [point, hz1, hz2] <;> ring

/-- Every strictly larger diameter than the endpoint admits an n-point
competitor in the *fixed* unit triangular lattice. -/
theorem fixed_lattice_approx (n : ℕ) (hn : 0 < n) (r : ℝ)
    (hr : Real.sqrt (2 * Real.sqrt 3 / Real.pi * ((n - 1 : ℕ) : ℝ)) < r) :
    ∃ Z : Finset Index, Z.card = n ∧ ∀ z ∈ Z, ∀ w ∈ Z, dist (point z) (point w) < r := by
  classical
  let t := Real.sqrt (2 * Real.sqrt 3 / Real.pi * ((n - 1 : ℕ) : ℝ))
  have hgap : 0 < r - t := sub_pos.mpr hr
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / (r - t))
  have hkpos : 0 < (k : ℝ) := lt_trans (div_pos (by norm_num) hgap) hk
  have hkNat : 0 < k := by exact_mod_cast hkpos
  letI : NeZero k := ⟨Nat.ne_of_gt hkNat⟩
  have hlarge := (div_lt_iff₀ hgap).mp hk
  let color (z : Index) : ZMod k × ZMod k := (z.1, z.2)
  obtain ⟨S, hcard, hnorm⟩ := centered_count (k ^ 2 * (n - 1))
  have hcols : (Finset.univ : Finset (ZMod k × ZMod k)).card = k ^ 2 := by
    simp [Fintype.card_prod, ZMod.card, pow_two]
  obtain ⟨c, _, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S) (t := (Finset.univ : Finset (ZMod k × ZMod k))) (f := color) (n := n - 1)
    (fun _ _ => Finset.mem_univ _) (by rwa [hcols])
  have hchoose : n ≤ (S.filter (fun z => color z = c)).card := by omega
  obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq hchoose
  have hsqrt : Real.sqrt (2 * Real.sqrt 3 / Real.pi * ((k ^ 2 * (n - 1) : ℕ) : ℝ)) =
      (k : ℝ) * t := by
    dsimp only [t]
    rw [show 2 * Real.sqrt 3 / Real.pi * ((k ^ 2 * (n - 1) : ℕ) : ℝ) =
        (k : ℝ) ^ 2 * (2 * Real.sqrt 3 / Real.pi * ((n - 1 : ℕ) : ℝ)) by
          rw [Nat.cast_mul, Nat.cast_pow]
          ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have quotient (z : ↥T) : ∃ d : Index, point z.val = point b + (k : ℝ) • point d := by
    have hcol := (Finset.mem_filter.mp (hT z.property)).2.trans
      (Finset.mem_filter.mp (hT hb)).2.symm
    exact exists_quotient k z.val b (congrArg Prod.fst hcol) (congrArg Prod.snd hcol)
  choose F hF using quotient
  have hinj : Function.Injective F := by
    intro a a' he
    apply Subtype.ext
    apply injective_point
    rw [hF a, hF a', he]
  let Z : Finset Index := Finset.univ.image F
  refine ⟨Z, ?_, ?_⟩
  · dsimp only [Z]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hTcard]
  · intro u hu v hv
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
    have h1 := hnorm z.val (Finset.mem_filter.mp (hT z.property)).1
    have h2 := hnorm w.val (Finset.mem_filter.mp (hT w.property)).1
    rw [hsqrt] at h1 h2
    have h3 := dist_triangle (point z.val) 0 (point w.val)
    rw [dist_zero_right, dist_zero_left] at h3
    have hdist : dist (point z.val) (point w.val) =
        (k : ℝ) * dist (point (F z)) (point (F w)) := by
      have hs : point z.val - point w.val = (k : ℝ) • (point (F z) - point (F w)) := by
        rw [hF z, hF w, smul_sub]
        abel
      rw [dist_eq_norm, hs, norm_smul, Real.norm_of_nonneg hkpos.le, dist_eq_norm]
    by_contra! hbad
    have hbad' := mul_le_mul_of_nonneg_left hbad hkpos.le
    linarith

#print axioms fixed_lattice_approx
end W57.Lattice
