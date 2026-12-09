import ResidualInertia
import ProjectionRank
import Mathlib.RepresentationTheory.Invariants

namespace BealCM

variable {R G n : Type*} [CommRing R] [Group G] [Fintype G] [Fintype n] [DecidableEq n]

/-- Apply a coefficient homomorphism entrywise, then view the matrices as an action. -/
noncomputable def coefficientRepresentation {K : Type*} [Field K]
    (f : R →+* K) (ρ : G →* Matrix n n R) : Representation K G (n → K) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp (f.mapMatrix.toMonoidHom.comp ρ)

/-- The integral averaging matrix becomes a projection onto the actual fixed
subspace after any specialization of coefficients. -/
theorem specialized_average_isProj {K : Type*} [Field K] (f : R →+* K)
    (ρ : G →* Matrix n n R) (c : R) (hc : c*(Fintype.card G:R)=1) :
    LinearMap.IsProj (coefficientRepresentation f ρ).invariants
      ((f.mapMatrix (c • ∑ g : G, ρ g)).mulVecLin) := by
  classical
  let σ := coefficientRepresentation f ρ
  have mapsmul (x : R) (B : Matrix n n R) :
      f.mapMatrix (x • B) = (f x) • f.mapMatrix B := by
    ext i j
    exact f.map_mul x (B i j)
  have happ (v : n → K) :
      (f.mapMatrix (c • ∑ g : G, ρ g)).mulVecLin v = f c • ∑ g : G, σ g v := by
    change (f.mapMatrix (c • ∑ g : G, ρ g)) *ᵥ v = _
    rw [mapsmul,map_sum,Matrix.smul_mulVec,Matrix.sum_mulVec]
    rfl
  constructor
  · intro v h
    rw [happ]
    change σ h (f c • ∑ g : G, σ g v) = _
    rw [map_smul,map_sum]
    congr 1
    have he := (Equiv.mulLeft h).bijective.sum_comp (fun g : G => σ g v)
    simpa only [Equiv.coe_mulLeft,map_mul,Module.End.mul_apply] using he
  · intro v hv
    rw [happ]
    change ∀ g, σ g v=v at hv
    simp only [hv,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul K _ v,smul_smul]
    have hc' : f c*(Fintype.card G:K)=1 := by simpa using congrArg f hc
    rw [hc',one_smul]

/-- For each local ramification group in the registered exponent range, the
characteristic-zero and residual inertia invariants have exactly the same
dimension. The representations and their averaging projector are constructed
from the given integral matrices. -/
theorem prime_to_p_inertia_fixed_dimensions {p : ℕ} [Fact (Nat.Prime p)]
    (hn : Fintype.card n < p) (hcop : ¬p∣Fintype.card G)
    (ρ : G →* Matrix n n ℤ_[p]) :
    Module.finrank ℚ_[p] (coefficientRepresentation (algebraMap ℤ_[p] ℚ_[p]) ρ).invariants =
      Module.finrank (ZMod p) (coefficientRepresentation (PadicInt.toZMod (p := p)) ρ).invariants := by
  obtain ⟨u,hu⟩ := prime_to_p_natCast_isUnit (p := p) _ hcop
  let c : ℤ_[p] := ↑(u⁻¹)
  have hc : c*(Fintype.card G:ℤ_[p])=1 := by rw [←hu]; simp [c]
  apply projection_dimensions_under_reduction hn
    (c • ∑ g : G, ρ g)
  · exact specialized_average_isProj _ ρ c hc
  · exact specialized_average_isProj _ ρ c hc

/-- The order-twenty Kummer splitting group in the 5-adic branch. -/
theorem registered_inertia_fixed_dimensions {p : ℕ} [Fact (Nat.Prime p)]
    (hp : 113≤p) (hn : Fintype.card n≤4) (hgroup : Fintype.card G ∣ 20)
    (ρ : G →* Matrix n n ℤ_[p]) :
    Module.finrank ℚ_[p] (coefficientRepresentation (algebraMap ℤ_[p] ℚ_[p]) ρ).invariants =
      Module.finrank (ZMod p) (coefficientRepresentation (PadicInt.toZMod (p := p)) ρ).invariants := by
  have hcop : ¬p∣Fintype.card G := by
    intro h
    have hh := Nat.le_of_dvd (by decide : 0<20) (dvd_trans h hgroup)
    omega
  exact prime_to_p_inertia_fixed_dimensions (by omega) hcop ρ

#print axioms specialized_average_isProj
#print axioms prime_to_p_inertia_fixed_dimensions
#print axioms registered_inertia_fixed_dimensions
end BealCM
