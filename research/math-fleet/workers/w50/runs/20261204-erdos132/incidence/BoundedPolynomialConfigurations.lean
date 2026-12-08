import PolynomialCoordinateBounds
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Int.Basic

namespace Erdos132.BoundedPolynomialConfigurations

open Finset Erdos132.DiameterArc
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

private theorem nonzero_reduction {m p : ℕ} (f : MvPolynomial (Fin m) ℤ) (nonzero : f ≠ 0)
    (small : ∀ s, (MvPolynomial.coeff s f).natAbs < p) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) f ≠ 0 := by
  intro vanishes
  apply nonzero
  ext s
  have hcast : ((MvPolynomial.coeff s f : ℤ) : ZMod p) = 0 := by
    simpa only [MvPolynomial.coeff_map,MvPolynomial.coeff_zero,Int.coe_castRingHom]
      using congrArg (MvPolynomial.coeff s) vanishes
  have div := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  have h := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (by simpa using small s)
  simpa only [MvPolynomial.coeff_zero] using h

private theorem degree_reduction_le {m p : ℕ} (f : MvPolynomial (Fin m) ℤ) :
    (MvPolynomial.map (Int.castRingHom (ZMod p)) f).totalDegree ≤ f.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

/-- The number of rare lengths grows without bound for bounded-degree,
bounded-coefficient integer polynomial coordinate differences in any number
of algebraically independent real parameters. The site threshold depends
only on the two uniform bounds and the requested rare count. -/
theorem eventually_many_rare (b H r : ℕ) :
    ∃ N : ℕ, ∀ (m : ℕ) (A : Finset Plane)
      (coord : Plane → MvPolynomial (Fin m) ℤ × MvPolynomial (Fin m) ℤ)
      (emb : MvPolynomial (Fin m) ℤ →+* ℝ),
      N ≤ A.card → Function.Injective emb →
      (∀ x ∈ A, emb (coord x).1 = x 0 ∧ emb (coord x).2 = x 1) →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y →
        let f := (coord x).1-(coord y).1
        let g := (coord x).2-(coord y).2
        f.totalDegree ≤ b ∧ g.totalDegree ≤ b ∧
        ∀ s, (MvPolynomial.coeff s f).natAbs ≤ H ∧ (MvPolynomial.coeff s g).natAbs ≤ H) →
      r < (rareDistances A).card := by
  classical
  have unit : IsUnit (3 : ZMod 4) := by
    rw [show (3 : ZMod 4) = -1 by decide]
    exact isUnit_neg_one
  obtain ⟨p,hp,prime,hres⟩ := Nat.forall_exists_prime_gt_and_eq_mod unit
    (max H (max b (2*b*r)))
  let : Fact p.Prime := ⟨prime⟩
  have inert : p % 4 = 3 := calc
    p % 4 = (p : ZMod 4).val := (ZMod.val_natCast 4 p).symm
    _ = (3 : ZMod 4).val := congrArg ZMod.val hres
    _ = 3 := by decide
  have hH : H < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hbr : max b (2*b*r) < p := lt_of_le_of_lt (le_max_right _ _) hp
  have hb : b < p := lt_of_le_of_lt (le_max_left _ _) hbr
  have hpr : 2*b*r < p := lt_of_le_of_lt (le_max_right _ _) hbr
  have aniso (u v : ZMod p) (h : u^2+v^2=0) : u=0 ∧ v=0 := by
    have eq : u^2 = -(v^2) := by linear_combination h
    constructor
    · by_contra hu
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hu eq inert
    · by_contra hv
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hv eq inert
  refine ⟨p^2+1,?_⟩
  intro m A coord emb hsize inj coordinates bounded
  let red := MvPolynomial.map (Int.castRingHom (ZMod p)) (σ := Fin m)
  have size : (Fintype.card (ZMod p))^2 < A.card := by
    rw [ZMod.card]
    omega
  have bound := PolynomialCoordinateBounds.field_card_le_twice_coordinate_degree
    A coord emb inj coordinates aniso size red b (by simpa only [ZMod.card] using hb)
  have hcount : p ≤ 2*b*(rareDistances A).card := by
    rw [← ZMod.card p]
    apply bound
    intro x hx y hy hne
    let f := (coord x).1 - (coord y).1
    let g := (coord x).2 - (coord y).2
    obtain ⟨df,dg,coeffs⟩ := bounded x hx y hy hne
    change (red f≠0 ∨ red g≠0) ∧ (red f).totalDegree≤b ∧ (red g).totalDegree≤b
    refine ⟨?_, (degree_reduction_le (p := p) f).trans df,
      (degree_reduction_le (p := p) g).trans dg⟩
    have nontrivial : f ≠ 0 ∨ g ≠ 0 := by
      by_contra! h
      have eq0 : x 0 = y 0 := (coordinates x hx).1.symm.trans
        ((congrArg emb (sub_eq_zero.mp h.1)).trans (coordinates y hy).1)
      have eq1 : x 1 = y 1 := (coordinates x hx).2.symm.trans
        ((congrArg emb (sub_eq_zero.mp h.2)).trans (coordinates y hy).2)
      apply hne
      apply dist_eq_zero.mp
      apply sq_eq_zero_iff.mp
      calc
        dist x y ^ 2 = (x 0-y 0)^2+(x 1-y 1)^2 := PlanarGram.sqDist_coords x y
        _ = 0 := by simp [eq0,eq1]
    rcases nontrivial with fne | gne
    · exact Or.inl (nonzero_reduction f fne (fun s => lt_of_le_of_lt (coeffs s).1 hH))
    · exact Or.inr (nonzero_reduction g gne (fun s => lt_of_le_of_lt (coeffs s).2 hH))
  by_contra contra
  have hle := Nat.le_of_not_gt contra
  exact hpr.not_ge (hcount.trans (Nat.mul_le_mul_left (2*b) hle))

end Erdos132.BoundedPolynomialConfigurations

#print axioms Erdos132.BoundedPolynomialConfigurations.eventually_many_rare
