import DyadicResidueModel
import Mathlib.NumberTheory.Padics.RingHoms

namespace Erdos132.PadicPlane

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

def quadratic {R : Type*} [CommRing R] (p q : R × R) : R :=
  (p.1-q.1)^2+(p.2-q.2)^2

/-- The product of all off-diagonal norms is visible at one common precision
of the 2-adic integers. The factors may have arbitrarily different orders. -/
theorem common_precision {V : Type*} (A : Finset V) (z : V → ℤ_[2] × ℤ_[2])
    (separate : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → quadratic (z x) (z y) ≠ 0) :
    ∃ k : ℕ, ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      PadicInt.toZModPow k (quadratic (z x) (z y)) ≠ 0 := by
  classical
  let p : ℤ_[2] := ∏ e ∈ A.offDiag, quadratic (z e.1) (z e.2)
  have nz : p ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro e he
    obtain ⟨hx,hy,h⟩ := mem_offDiag.mp he
    exact separate e.1 hx e.2 hy h
  have exists_k : ∃ k : ℕ, PadicInt.toZModPow k p ≠ 0 := by
    by_contra! h
    apply nz
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    simpa only [map_zero] using h k
  obtain ⟨k, pk⟩ := exists_k
  refine ⟨k, ?_⟩
  intro x hx y hy ne zero
  apply pk
  simp only [p, map_prod]
  exact Finset.prod_eq_zero (mem_offDiag.mpr ⟨hx,hy,ne⟩ : (x,y) ∈ A.offDiag) zero

/-- The Gaussian bound holds for a configuration whose squared-length
equalities have a nondegenerate model over the 2-adic integers. -/
theorem integral_model (A : Finset Plane) (z : Plane → ℤ_[2] × ℤ_[2])
    (separate : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → quadratic (z x) (z y) ≠ 0)
    (transfer : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, dist x y = dist u v →
      quadratic (z x) (z y) = quadratic (z u) (z v)) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
  obtain ⟨k, seen⟩ := common_precision A z separate
  let f : ℤ_[2] →+* ZMod (2^k) := PadicInt.toZModPow k
  let rep (u : ℤ_[2]) : ℤ := ((f u).val : ℤ)
  have retract (u : ℤ_[2]) : (rep u : ZMod (2^k)) = f u := by
    simp only [rep, Int.cast_natCast, ZMod.natCast_zmod_val]
  let site (x : Plane) : GaussianDyadic.Site := (rep (z x).1, rep (z x).2)
  have models (x y : Plane) :
      (GaussianDyadic.normSq (site x) (site y) : ZMod (2^k)) = f (quadratic (z x) (z y)) := by
    simp only [GaussianDyadic.normSq, site, quadratic, Int.cast_add, Int.cast_pow,
      Int.cast_sub, retract, map_add, map_pow, map_sub]
  apply DyadicResidueModel.of_residues A site k
  · intro x hx y hy ne h
    apply seen x hx y hy ne
    change f (quadratic (z x) (z y)) = 0
    rw [← models]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  · intro x hx y hy u hu v hv same
    have agrees := (models x y).trans ((congrArg f (transfer x hx y hy u hu v hv same)).trans (models u v).symm)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.intCast_eq_intCast_iff _ _ (2^k)).mp agrees

/-- A common real and 2-adic integral coordinate ring suffices. The real
embedding can be rescaled uniformly on this finite configuration. -/
theorem shared_ring {R : Type*} [CommRing R] (A : Finset Plane) (mark : Plane → R × R)
    (real : R →+* ℝ) (real_inj : Function.Injective real)
    (adic : R →+* ℤ_[2]) (adic_inj : Function.Injective adic)
    (scale : ℝ) (nonzero : scale ≠ 0)
    (coordinates : ∀ x ∈ A, real (mark x).1 = scale * x 0 ∧ real (mark x).2 = scale * x 1) :
    A.card ≤ 2^(rareDistances A).card := by
  let z (x : Plane) := (adic (mark x).1, adic (mark x).2)
  have pull (x y : Plane) : quadratic (z x) (z y) = adic (quadratic (mark x) (mark y)) := by
    simp only [quadratic,z,map_add,map_pow,map_sub]
  have metric (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) :
      real (quadratic (mark x) (mark y)) = scale^2 * (dist x y)^2 := by
    change real (quadratic (mark x) (mark y)) = scale^2 * sqDist x y
    rw [sqDist_coords]
    simp only [quadratic,map_add,map_pow,map_sub,(coordinates x hx).1,(coordinates x hx).2,
      (coordinates y hy).1,(coordinates y hy).2]
    ring
  apply integral_model A z
  · intro x hx y hy ne zero
    have az : adic (quadratic (mark x) (mark y)) = adic 0 := by
      rwa [← pull, map_zero]
    have nz := metric x hx y hy
    rw [adic_inj az, map_zero] at nz
    exact (mul_ne_zero (pow_ne_zero _ nonzero) (pow_ne_zero _ (dist_pos.mpr ne).ne')) nz.symm
  · intro x hx y hy u hu v hv same
    rw [pull, pull]
    apply congrArg adic
    apply real_inj
    rw [metric x hx y hy, metric u hu v hv, same]

end Erdos132.PadicPlane

#print axioms Erdos132.PadicPlane.common_precision
#print axioms Erdos132.PadicPlane.integral_model
#print axioms Erdos132.PadicPlane.shared_ring
