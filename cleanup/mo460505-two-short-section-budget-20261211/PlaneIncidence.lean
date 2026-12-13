import Mathlib

namespace MO460505.PlaneIncidence

/-- Arithmetic consequence of the common-host defect identities and small-mass rigidity. -/
theorem neither_bound (E U Fs Ft : ℤ)
    (he : 0 ≤ E ∧ E ≤ 6) (hu : 0 ≤ U)
    (hs : E ≤ Fs) (ht : E ≤ Ft)
    (hdivs : 3 ∣ Fs) (hdivt : 3 ∣ Ft)
    (hsum : Fs + Ft = 21 + 3*E - 3*U)
    (hdef : 3*U ≤ 21+E)
    (hrigid : Fs ≤ 6 → Ft ≤ 6 → Fs = E ∧ Ft = E) :
    (E=0 → U≤7) ∧ (E=1 → U≤4) ∧ (E=2 → U≤5) ∧
    (E=3 → U≤8) ∧ (E=4 → U≤6) ∧ (E=5 → U≤7) ∧ (E=6 → U≤9) := by
  obtain ⟨s, hs'⟩ := hdivs
  obtain ⟨t, ht'⟩ := hdivt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · intro h
    by_contra! hn
    have hsmallS : Fs ≤ 6 := by omega
    have hsmallT : Ft ≤ 6 := by omega
    obtain ⟨h1,h2⟩ := hrigid hsmallS hsmallT
    omega
  · intro h
    by_contra! hn
    have hsmallS : Fs ≤ 6 := by omega
    have hsmallT : Ft ≤ 6 := by omega
    obtain ⟨h1,h2⟩ := hrigid hsmallS hsmallT
    omega
  · omega
  · intro h
    by_contra! hn
    have hsmallS : Fs ≤ 6 := by omega
    have hsmallT : Ft ≤ 6 := by omega
    obtain ⟨h1,h2⟩ := hrigid hsmallS hsmallT
    omega
  · intro h
    by_contra! hn
    have hsmallS : Fs ≤ 6 := by omega
    have hsmallT : Ft ≤ 6 := by omega
    obtain ⟨h1,h2⟩ := hrigid hsmallS hsmallT
    omega
  · omega

/-- Multiplicity caps from the ordinary projected-plane incidence identity. -/
theorem multiplicity_bounds (E U m l : ℤ)
    (hl : 0 ≤ l) (hplane : 15+l+4*m ≤ 26+U+E)
    (hU : (E=0 → U≤7) ∧ (E=1 → U≤4) ∧ (E=2 → U≤5) ∧
    (E=3 → U≤8) ∧ (E=4 → U≤6) ∧ (E=5 → U≤7) ∧ (E=6 → U≤9)) :
    (E=0 → m≤4) ∧ (E=1 → m≤4) ∧ (E=2 → m≤4) ∧
    (E=3 → m≤5) ∧ (E=4 → m≤5) ∧ (E=5 → m≤5) ∧ (E=6 → m≤6) := by
  rcases hU with ⟨h0,h1,h2,h3,h4,h5,h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := h0 h; omega
  · intro h; have := h1 h; omega
  · intro h; have := h2 h; omega
  · intro h; have := h3 h; omega
  · intro h; have := h4 h; omega
  · intro h; have := h5 h; omega
  · intro h; have := h6 h; omega

/-- q=86, one unit of residual weight. -/
theorem q86_pair_bound (U X L D : ℤ)
    (hU : U ≤ 4) (hdef : 3*U+2*X ≤ 22)
    (hL : 0 ≤ L) (hmoment : L+4*D ≤ 132+9*U+3*X) :
    D ≤ 45 := by omega

/-- q=85, two units of residual weight, with and without a split. -/
theorem q85_pair_bounds (U X L D : ℤ)
    (hU : U ≤ 5) (hdef : 3*U+2*X ≤ 23) (hL : 0 ≤ L) :
    (L+4*D ≤ 141+9*U+3*X → D≤49) ∧
    (L+4*D ≤ 138+9*U+3*X → D≤48) := by
  constructor <;> intro h <;> omega

end MO460505.PlaneIncidence

#print axioms MO460505.PlaneIncidence.neither_bound
#print axioms MO460505.PlaneIncidence.multiplicity_bounds
#print axioms MO460505.PlaneIncidence.q86_pair_bound
#print axioms MO460505.PlaneIncidence.q85_pair_bounds
