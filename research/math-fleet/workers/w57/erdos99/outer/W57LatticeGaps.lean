import W57Circumcircle

namespace W57.Circumcircle

private theorem det_lattice_vectors (s t : ℂ) (a b c d : ℤ) :
    det ((a : ℂ) * s + (b : ℂ) * t) ((c : ℂ) * s + (d : ℂ) * t) =
      ((a * d - b * c : ℤ) : ℝ) * det s t := by
  simp [det, Complex.mul_re, Complex.mul_im] <;> push_cast <;> ring

/-- Every oriented triangle determinant in a lattice coset is an integer multiple
of the determinant of its basis. This identity also allows a dependent basis. -/
theorem lattice_triangle_det_multiple {P : Set ℂ} {o s t z w v : ℂ}
    (hcoset : ∀ p ∈ P, ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
    (hz : z ∈ P) (hw : w ∈ P) (hv : v ∈ P) :
    ∃ k : ℤ, det (w - z) (v - z) = (k : ℝ) * det s t := by
  obtain ⟨a, b, hzrep⟩ := hcoset z hz
  obtain ⟨c, d, hwrep⟩ := hcoset w hw
  obtain ⟨e, f, hvrep⟩ := hcoset v hv
  have hsub (i j m n : ℤ) :
      (o + (m : ℂ) * s + (n : ℂ) * t) - (o + (i : ℂ) * s + (j : ℂ) * t) =
        ((m - i : ℤ) : ℂ) * s + ((n - j : ℤ) : ℂ) * t := by
    push_cast
    ring
  refine ⟨(c - a) * (f - b) - (d - b) * (e - a), ?_⟩
  simp only [hzrep, hwrep, hvrep, hsub, det_lattice_vectors]

/-- The absolute determinant of a noncollinear triple in a lattice coset is
at least the absolute basis determinant. -/
theorem lattice_triangle_det_gap {P : Set ℂ} {o s t z w v : ℂ}
    (hcoset : ∀ p ∈ P, ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
    (hz : z ∈ P) (hw : w ∈ P) (hv : v ∈ P)
    (hn : det (w - z) (v - z) ≠ 0) :
    |det s t| ≤ |det (w - z) (v - z)| := by
  obtain ⟨k, heq⟩ := lattice_triangle_det_multiple hcoset hz hw hv
  have hk : k ≠ 0 := by
    intro h
    apply hn
    simpa [h] using heq
  have hkpos : (0 : ℤ) < |k| := abs_pos.mpr hk
  have hki : (1 : ℤ) ≤ |k| := by omega
  have hkr : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hki
  calc
    |det s t| = 1 * |det s t| := (one_mul _).symm
    _ ≤ |(k : ℝ)| * |det s t| := mul_le_mul_of_nonneg_right hkr (abs_nonneg _)
    _ = _ := by rw [heq, abs_mul]

/-- A circle through three distinct sites of a lattice coset has radius at most
L³ divided by the absolute basis determinant if two successive chords are short. -/
theorem radius_le_of_short_lattice_chords {P : Set ℂ} {o s t z w v : ℂ} {L : ℝ}
    (hcoset : ∀ p ∈ P, ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
    (hz : z ∈ P) (hw : w ∈ P) (hv : v ∈ P) (hbasis : det s t ≠ 0)
    (hwn : ‖w‖ = ‖z‖) (hvn : ‖v‖ = ‖z‖)
    (hzw : z ≠ w) (hwv : w ≠ v) (hvz : v ≠ z)
    (hshort₁ : dist z w ≤ L) (hshort₂ : dist w v ≤ L) :
    ‖z‖ ≤ L ^ 3 / |det s t| := by
  have hdet := abs_pos.mp (abs_det_pos hwn hvn hzw hwv hvz)
  exact radius_le_of_short_chords hwn hvn hshort₁ hshort₂
    (abs_pos.mpr hbasis) (lattice_triangle_det_gap hcoset hz hw hv hdet)

end W57.Circumcircle

#print axioms W57.Circumcircle.lattice_triangle_det_gap
