module

public import CongruenceDiameter
public import PlanarGram
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Tactic.LinearCombination

public section
namespace Erdos132.ResidueFieldDiameters

open Finset Erdos132.DiameterArc
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- A sufficiently small residue field in which the sum of two squares is
anisotropic detects a rare length with both coordinate differences in the kernel. -/
theorem rare_in_residue_kernel {K F : Type*} [CommRing K] [Field F] [Fintype F]
    (A : Finset Plane) (coord : Plane → K × K) (emb : K →+* ℝ) (red : K →+* F)
    (inj : Function.Injective emb)
    (coordinates : ∀ x ∈ A, emb (coord x).1 = x 0 ∧ emb (coord x).2 = x 1)
    (anisotropic : ∀ u v : F, u^2+v^2=0 → u=0 ∧ v=0)
    (size : (Fintype.card F)^2 < A.card) :
    ∃ d ∈ rareDistances A, ∃ u v : K, emb (u^2+v^2)=d^2 ∧ red u=0 ∧ red v=0 := by
  classical
  let tag (x : Plane) : F × F := (red (coord x).1, red (coord x).2)
  let good (d : ℝ) : Prop := ∃ u v : K, emb (u^2+v^2)=d^2 ∧ red u=0 ∧ red v=0
  have finite_bound : (univ : Finset (F × F)).card < A.card := by
    simpa only [card_univ,Fintype.card_prod,pow_two] using size
  have coll : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ tag x = tag y :=
    exists_ne_map_eq_of_card_lt_of_maps_to finite_bound (fun x _ => mem_univ (tag x))
  refine CongruenceDiameter.exists_rare_of_collision A tag good ?_ coll
  intro x hx y hy _
  let u := (coord x).1 - (coord y).1
  let v := (coord x).2 - (coord y).2
  have hxy : emb (u^2+v^2) = dist x y ^ 2 := calc
    emb (u^2+v^2) = (x 0-y 0)^2 + (x 1-y 1)^2 := by
      simp only [u,v,map_add,map_pow,map_sub,(coordinates x hx).1,(coordinates x hx).2,
        (coordinates y hy).1,(coordinates y hy).2]
    _ = dist x y ^ 2 := (PlanarGram.sqDist_coords x y).symm
  constructor
  · rintro ⟨a,b,hab,ha,hb⟩
    have hK : u^2+v^2 = a^2+b^2 := inj (hxy.trans hab.symm)
    have hF : (red u)^2+(red v)^2=0 := by
      simpa only [map_add,map_pow,ha,hb,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
        using congrArg red hK
    obtain ⟨hu,hv⟩ := anisotropic _ _ hF
    apply Prod.ext
    · exact sub_eq_zero.mp (by simpa only [u,map_sub] using hu)
    · exact sub_eq_zero.mp (by simpa only [v,map_sub] using hv)
  · intro htag
    refine ⟨u,v,hxy,?_,?_⟩
    · change red ((coord x).1 - (coord y).1)=0
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.fst htag)
    · change red ((coord x).2 - (coord y).2)=0
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.snd htag)

/-- Each small inert rational prime divides both components of a rare
integer displacement and its square divides the corresponding squared length. -/
theorem rare_integer_square_multiple (A : Finset Plane) (coord : Plane → ℤ × ℤ)
    (coordinates : ∀ x ∈ A, ((coord x).1 : ℝ)=x 0 ∧ ((coord x).2 : ℝ)=x 1)
    (p : ℕ) [Fact p.Prime] (inert : p % 4 = 3) (size : p^2<A.card) :
    ∃ d ∈ rareDistances A, ∃ s : ℤ, (s : ℝ)=d^2 ∧ (p : ℤ)^2 ∣ s := by
  classical
  have anisotropic (u v : ZMod p) (h : u^2+v^2=0) : u=0 ∧ v=0 := by
    have eq : u^2 = -(v^2) := by linear_combination h
    constructor
    · by_contra hu
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hu eq inert
    · by_contra hv
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hv eq inert
  have hcard : (Fintype.card (ZMod p))^2 < A.card := by simpa only [ZMod.card] using size
  obtain ⟨d,hd,u,v,hval,hu,hv⟩ := rare_in_residue_kernel A coord
    (Int.castRingHom ℝ) (Int.castRingHom (ZMod p)) Int.cast_injective coordinates anisotropic hcard
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv
  refine ⟨d,hd,u^2+v^2,hval,a^2+b^2,?_⟩
  rw [ha,hb]
  ring

end Erdos132.ResidueFieldDiameters

#print axioms Erdos132.ResidueFieldDiameters.rare_in_residue_kernel
#print axioms Erdos132.ResidueFieldDiameters.rare_integer_square_multiple
