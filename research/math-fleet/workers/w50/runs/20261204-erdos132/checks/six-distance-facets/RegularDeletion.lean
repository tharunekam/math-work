import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace Erdos132.RegularDeletion

open EuclideanGeometry Finset

/-- Vertices of a regular n-gon are a translated fibre of the complex n-th power. -/
def powerFibre (n : ℕ) (center value : ℂ) : Set ℂ :=
  {z | (z-center)^n = value}

private theorem same_radius {n : ℕ} (n_pos : n ≠ 0) {a w x z : ℂ}
    (hx : x ∈ powerFibre n a w) (hz : z ∈ powerFibre n a w) :
    dist z a = dist x a := by
  change (x-a)^n = w at hx
  change (z-a)^n = w at hz
  rw [dist_eq_norm,dist_eq_norm]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) n_pos).mp
  simpa only [Complex.norm_pow] using congrArg norm (hz.trans hx.symm)

/-- Three distinct common vertices determine the whole regular polygon,
including its center and the phase of its vertices. -/
theorem regular_sets_equal {n : ℕ} (hn : n ≠ 0) {a b u v x y z : ℂ}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (xa : x ∈ powerFibre n a u) (ya : y ∈ powerFibre n a u) (za : z ∈ powerFibre n a u)
    (xb : x ∈ powerFibre n b v) (yb : y ∈ powerFibre n b v) (zb : z ∈ powerFibre n b v) :
    powerFibre n a u = powerFibre n b v := by
  let sa : Sphere ℂ := ⟨a,dist x a⟩
  let sb : Sphere ℂ := ⟨b,dist x b⟩
  have spheres : sa = sb := by
    by_contra ne
    have h := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
      Complex.finrank_real_complex ne xy (show x ∈ sa from rfl)
      (show y ∈ sa from same_radius hn xa ya) (show z ∈ sa from same_radius hn xa za)
      (show x ∈ sb from rfl) (show y ∈ sb from same_radius hn xb yb)
      (show z ∈ sb from same_radius hn xb zb)
    exact h.elim xz.symm yz.symm
  have centers : a = b := congrArg Sphere.center spheres
  subst b
  change (x-a)^n = u at xa
  change (x-a)^n = v at xb
  rw [xa.symm.trans xb]

/-- Two distinct deletions from at least five sites cannot both be regular
polygons with the same positive exponent. -/
theorem two_deletions_cannot_both_be_regular {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (five : 5 ≤ A.card) {p q a b u v : ℂ} (hp : p ∈ A) (hq : q ∈ A)
    (different : p ≠ q)
    (first : (↑(A.erase p) : Set ℂ) = powerFibre n a u)
    (second : (↑(A.erase q) : Set ℂ) = powerFibre n b v) : False := by
  classical
  let common := (A.erase p).erase q
  have three : 2 < common.card := by
    simp only [common,card_erase_of_mem (mem_erase.mpr ⟨different.symm,hq⟩),card_erase_of_mem hp]
    omega
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp three
  have both (t : ℂ) (ht : t ∈ common) : t ∈ powerFibre n a u ∧ t ∈ powerFibre n b v := by
    obtain ⟨nq,erased⟩ := mem_erase.mp ht
    exact ⟨first ▸ erased, second ▸ mem_erase.mpr ⟨nq,(mem_erase.mp erased).2⟩⟩
  have same := regular_sets_equal hn xy xz yz (both _ hx).1 (both _ hy).1 (both _ hz).1
    (both _ hx).2 (both _ hy).2 (both _ hz).2
  have sameE : (↑(A.erase p) : Set ℂ) = ↑(A.erase q) := first.trans (same.trans second.symm)
  have qmem : q ∈ (↑(A.erase p) : Set ℂ) := mem_erase.mpr ⟨different.symm,hq⟩
  have never : q ∉ A.erase q := notMem_erase _ _
  rw [sameE] at qmem
  exact never qmem

end Erdos132.RegularDeletion

#print axioms Erdos132.RegularDeletion.regular_sets_equal
#print axioms Erdos132.RegularDeletion.two_deletions_cannot_both_be_regular
