import ConjugatePlane
import Mathlib.RingTheory.DiscreteValuationRing.Basic

namespace Erdos132.ConjugateDVRBridge
open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)
open scoped ComplexConjugate
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem residue_uniformizer {pi : R} (hp : Irreducible pi) :
    IsLocalRing.residue R pi = 0 := by
  by_contra hn
  exact hp.1 ((IsLocalRing.residue_ne_zero_iff_isUnit pi).mp hn)

theorem kernel_uniformizer {pi : R} (hp : Irreducible pi)
    (a : R) (hz : IsLocalRing.residue R a = 0) :
    ∃ c, a=pi*c := by
  have hm := (IsLocalRing.residue_eq_zero_iff a).mp hz
  rw [hp.maximalIdeal_eq,Ideal.mem_span_singleton] at hm
  exact hm

theorem separated_uniformizer {pi : R} (hp : Irreducible pi)
    (a : R) (all : ∀ k : ℕ, pi^k ∣ a) : a=0 := by
  by_contra hn
  obtain ⟨k,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn hp
  obtain ⟨z,hz⟩ := all (k+1)
  have eq : pi^k*(u:R)=pi^k*(pi*z) := by
    calc
      pi^k*(u:R)=a := by simpa only [mul_comm] using hu.symm
      _=pi^k*(pi*z) := by rw [hz,pow_succ,mul_assoc]
  have ue := mul_left_cancel₀ (pow_ne_zero k hp.ne_zero) eq
  have rz := congrArg (IsLocalRing.residue R) ue
  simp only [map_mul,residue_uniformizer hp,zero_mul] at rz
  exact ((IsLocalRing.residue_ne_zero_iff_isUnit (u:R)).mpr u.isUnit) rz

/-- The earlier checked conjugate-residue theorem now takes a genuine DVR.
The conjugation action and its uniformizer unit remain explicit hypotheses. -/
theorem complex_dvr_bound (A : Finset Plane)
    (pi : R) (hp : Irreducible pi) (dyadic : IsLocalRing.residue R (2:R)=0)
    (sigma : R →+* R) (u : Rˣ) (uniformizer : sigma pi=pi*(u:R))
    (acts : ∀ a, IsLocalRing.residue R (sigma a)=IsLocalRing.residue R a)
    (embed : R →+* ℂ) (faithful : Function.Injective embed)
    (conjugates : ∀ a, embed (sigma a)=conj (embed a))
    (z : Plane → R) (origin : ℂ) (scale : ℝ) (nonzero : scale≠0)
    (coords : ∀ x ∈ A, (embed (z x)).re=origin.re+scale*x 0 ∧
      (embed (z x)).im=origin.im+scale*x 1) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
  let F := IsLocalRing.ResidueField R
  let rho : R →+* F := IsLocalRing.residue R
  have hz : (2 : F) = 0 := by
    change (2 : IsLocalRing.ResidueField R) = 0
    calc
      _ = IsLocalRing.residue R (2 : R) := by
        rw [show (2 : R) = 1 + 1 by ring]
        simp only [map_add, map_one]
        ring
      _ = 0 := dyadic
  letI : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by exact_mod_cast hz)
  letI : LinearOrder F := linearOrderOfSTO (@WellOrderingRel F)
  exact ConjugateResidues.complex_coordinates A rho IsLocalRing.residue_surjective
    pi (u:R) hp.ne_zero (residue_uniformizer hp)
    ((IsLocalRing.residue_ne_zero_iff_isUnit (u:R)).mpr u.isUnit)
    (kernel_uniformizer hp) (separated_uniformizer hp) sigma uniformizer acts
    embed faithful conjugates z origin scale nonzero coords

end Erdos132.ConjugateDVRBridge
#print axioms Erdos132.ConjugateDVRBridge.residue_uniformizer
#print axioms Erdos132.ConjugateDVRBridge.kernel_uniformizer
#print axioms Erdos132.ConjugateDVRBridge.separated_uniformizer
#print axioms Erdos132.ConjugateDVRBridge.complex_dvr_bound
