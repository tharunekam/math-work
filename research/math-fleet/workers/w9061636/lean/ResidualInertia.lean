import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace BealCM
open scoped BigOperators

variable {p : ℕ} [Fact (Nat.Prime p)]

private theorem unit_of_residue_unit {z : ℤ_[p]} (h : IsUnit (PadicInt.toZMod z)) :
    IsUnit z := by
  by_contra hn
  obtain ⟨w,hw⟩ := (PadicInt.norm_lt_one_iff_dvd z).mp (PadicInt.not_isUnit_iff.mp hn)
  apply h.ne_zero
  rw [hw,map_mul,map_natCast,ZMod.natCast_self,zero_mul]

theorem prime_to_p_natCast_isUnit (m : ℕ) (hm : ¬p∣m) : IsUnit (m : ℤ_[p]) := by
  apply unit_of_residue_unit
  rw [map_natCast]
  exact isUnit_iff_ne_zero.mpr (fun h => hm ((ZMod.natCast_eq_zero_iff m p).mp h))

/-- A prime-to-p torsion matrix in the kernel of reduction over the p-adic
integers is the identity. The geometric sum reduces to m times the identity. -/
theorem prime_to_p_matrix_torsion {n : Type*} [Fintype n] [DecidableEq n]
    (m : ℕ) (hm : ¬p∣m) (A : Matrix n n ℤ_[p]) (ha : A^m=1)
    (hr : (PadicInt.toZMod (p := p)).mapMatrix A=1) : A=1 := by
  let f := PadicInt.toZMod (p := p)
  let F : Matrix n n ℤ_[p] →+* Matrix n n (ZMod p) := f.mapMatrix
  let S := ∑ i ∈ Finset.range m, A^i
  change F A=1 at hr
  have hred : F S = (m : Matrix n n (ZMod p)) := by simp [S,hr]
  have hnon : (m : ZMod p)≠0 := fun h => hm ((ZMod.natCast_eq_zero_iff m p).mp h)
  have hscalar := (isUnit_iff_ne_zero.mpr hnon).map (Matrix.scalar n)
  have hSred : IsUnit (F S) := by rw [hred]; simpa only [map_natCast] using hscalar
  have hrd : IsUnit (f S.det) := by
    rw [f.map_det]
    exact (Matrix.isUnit_iff_isUnit_det (F S)).mp hSred
  have hS : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr (unit_of_residue_unit hrd)
  have hzero : S*(A-1)=0 := by simpa [S,ha] using geom_sum_mul A m
  obtain ⟨u,hu⟩ := hS
  rw [←hu] at hzero
  have heq := congrArg (fun t : Matrix n n ℤ_[p] => (↑(u⁻¹) : Matrix n n ℤ_[p])*t) hzero
  apply sub_eq_zero.mp
  simpa [←mul_assoc] using heq

/-- Reduction embeds every finite subgroup of prime-to-p order. There is no
dimension restriction on the p-adic integral representation. -/
theorem faithful_residual_subgroup {n : Type*} [Fintype n] [DecidableEq n]
    (H : Subgroup (Matrix n n ℤ_[p])ˣ) (hcop : ¬p∣Nat.card H) :
    Function.Injective (fun g : H =>
      Units.map ((PadicInt.toZMod (p := p)).mapMatrix.toMonoidHom) g.val) := by
  let f : (Matrix n n ℤ_[p])ˣ →* (Matrix n n (ZMod p))ˣ :=
    Units.map ((PadicInt.toZMod (p := p)).mapMatrix.toMonoidHom)
  let ρ := f.comp H.subtype
  have hk (z : H) (hz : ρ z=1) : z=1 := by
    apply Subtype.ext
    apply Units.ext
    apply prime_to_p_matrix_torsion (Nat.card H) hcop
    · have he : z^(Nat.card H)=1 := pow_card_eq_one'
      let g : H →* Matrix n n ℤ_[p] := (Units.coeHom _).comp H.subtype
      have h := congrArg g he
      rw [map_pow,map_one] at h
      exact h
    · exact congrArg Units.val hz
  intro x y hxy
  change ρ x = ρ y at hxy
  exact mul_inv_eq_one.mp (hk (x*y⁻¹) (by rw [map_mul,map_inv,hxy,mul_inv_cancel]))

/-- In the registered exponent range this applies in particular to every
inertia image whose order divides twenty, including the full Kummer tower. -/
theorem registered_inertia_reduction {n : Type*} [Fintype n] [DecidableEq n]
    (hp : 113≤p) (H : Subgroup (Matrix n n ℤ_[p])ˣ) (hH : Nat.card H∣20) :
    Function.Injective (fun g : H =>
      Units.map ((PadicInt.toZMod (p := p)).mapMatrix.toMonoidHom) g.val) := by
  apply faithful_residual_subgroup H
  intro h
  have h20 : p≤20 := Nat.le_of_dvd (by decide) (dvd_trans h hH)
  omega

#print axioms prime_to_p_matrix_torsion
#print axioms faithful_residual_subgroup
#print axioms registered_inertia_reduction
end BealCM
