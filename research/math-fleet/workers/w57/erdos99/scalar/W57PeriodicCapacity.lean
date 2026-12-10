import Mathlib

namespace W57.PeriodicCapacity

/-- The covolume excess of the rhombic deformation is at most twice
the shear parameter divided by three. This is the scalar calculation,
not the external periodic density theorem. -/
theorem covolume_excess (eta s delta : ℝ)
    (hd : 0 < delta) (hd2 : delta^2 = 3/4)
    (hs2 : s^2 = 3/4+eta-eta^2) :
    s/delta-1 ≤ 2*eta/3 := by
  have h1 : 2*delta*(s-delta) ≤ eta := by
    nlinarith only [hd2, hs2, sq_nonneg (s-delta), sq_nonneg eta]
  have he : (s/delta-1)*(2*delta^2) = 2*delta*(s-delta) := by
    field_simp [ne_of_gt hd] <;> ring
  rw [hd2] at he
  linarith only [h1, he]

/-- An integer replacement gain cannot be positive in the small
radius-times-strain regime, conditional on the density capacity bound. -/
theorem no_positive_gain (q b : ℕ) (eta T : ℝ)
    (hcap : (q:ℝ)-(b:ℝ) ≤ 2*eta*T^2/3)
    (hsmall : eta*T^2 ≤ 1) :
    q ≤ b := by
  by_contra! h
  have hb : b+1 ≤ q := by omega
  have hb' : (b:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast hb
  nlinarith only [hcap, hsmall, hb']

/-- Any positive real gain, in particular an integer gain, has a
necessary strain threshold. Geometry supplies the capacity hypothesis. -/
theorem necessary_strain (g eta T : ℝ) (hT : 0 < T)
    (hcap : g ≤ 2*eta*T^2/3) :
    3*g/(2*T^2) ≤ eta := by
  apply (div_le_iff₀ (by positivity : 0 < 2*T^2)).2
  nlinarith only [hcap]

#print axioms covolume_excess
#print axioms no_positive_gain
#print axioms necessary_strain

end W57.PeriodicCapacity
