import MixedGram
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! The five-site mixed Gram determinant at a common odd squared-distance scale.
All that is used from geometry is the ordinary rank-two Gram identity. -/
open Finset
open scoped Classical
namespace Erdos132.SignedOddSquared
open PlanarGram

private def rows : Fin 3 → Fin 5 := ![1,2,3]
private def cols : Fin 3 → Fin 5 := ![1,2,4]

private def det {R : Type*} [CommRing R] (m : Fin 3 → Fin 3 → R) :=
  m 0 0*(m 1 1*m 2 2-m 1 2*m 2 1) -
  m 0 1*(m 1 0*m 2 2-m 1 2*m 2 0) +
  m 0 2*(m 1 0*m 2 1-m 1 1*m 2 0)

private def mixed {R : Type*} [CommRing R] (q : Fin 5 → Fin 5 → R) :=
  det fun i j => q 0 (rows i)+q 0 (cols j)-q (rows i) (cols j)

private theorem map_mixed {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (q : Fin 5 → Fin 5 → R) :
    f (mixed q)=mixed (fun i j => f (q i j)) := by
  simp only [mixed,det,map_add,map_sub,map_mul]

private theorem scale_mixed {R : Type*} [CommRing R] (s : R) (q : Fin 5 → Fin 5 → R) :
    mixed (fun i j => s*q i j)=s^3*mixed q := by
  unfold mixed det
  ring

private theorem residue : mixed (fun i j : Fin 5 => if i=j then (0:ZMod 2) else 1)=1 := by
  decide

theorem no_five (P : Fin 5 → Plane) (s : ℝ) (nz : s≠0) (q : Fin 5 → Fin 5 → ℤ)
    (sq : ∀i j,sqDist (P i) (P j)=s*(q i j:ℝ))
    (par : ∀i j,(q i j:ZMod 2)=(if i=j then 0 else 1)) : False := by
  have geometric : mixed (fun i j => sqDist (P i) (P j))=0 :=
    MixedGram.minor_zero (P 0) (fun i => P (rows i)) (fun j => P (cols j))
  rw [show (fun i j => sqDist (P i) (P j))=(fun i j => s*(q i j:ℝ)) from funext
    (fun i => funext (sq i)),scale_mixed] at geometric
  have real_zero := (mul_eq_zero.mp geometric).resolve_left (pow_ne_zero 3 nz)
  have cast_zero : ((mixed q:ℤ):ℝ)=0 := (map_mixed (Int.castRingHom ℝ) q).trans real_zero
  have integral : mixed q=0 := by exact_mod_cast cast_zero
  have eq : (fun i j : Fin 5 => (q i j:ZMod 2))=(fun i j => if i=j then 0 else 1) :=
    funext (fun i => funext (par i))
  have impossible : (1:ZMod 2)=0 := by
    calc
      1=mixed (fun i j : Fin 5 => if i=j then (0:ZMod 2) else 1) := residue.symm
      _=mixed (fun i j => (q i j:ZMod 2)) := congrArg mixed eq.symm
      _=((mixed q:ℤ):ZMod 2) := (map_mixed (Int.castRingHom (ZMod 2)) q).symm
      _=0 := by rw [integral,Int.cast_zero]
  exact one_ne_zero impossible

/-- At most four sites have all their squared distances in one common
scale times the odd integers. The indexed version applies to any chosen
finite subset of a complex coordinate chart without knowing an order on it. -/
theorem card_le_four {ι : Type*} (S : Finset ι) (P : ι→Plane) (s : ℝ) (nz : s≠0)
    (odd : ∀x∈S,∀y∈S,x≠y→∃t:ℤ,sqDist (P x) (P y)=s*(2*(t:ℝ)+1)) : S.card≤4 := by
  classical
  by_contra! many
  have bound : 5≤Fintype.card ↥S := by simpa only [Fintype.card_coe] using many
  let e := Fintype.equivFin ↥S
  let point (i : Fin 5) : ↥S := e.symm (Fin.castLE bound i)
  have inj : Function.Injective point := by
    intro i j eq
    have h : Fin.castLE bound i=Fin.castLE bound j := e.symm.injective eq
    exact Fin.ext (congrArg Fin.val h)
  have values (i j : Fin 5) : ∃z : ℤ,
      sqDist (P (point i)) (P (point j))=s*(z:ℝ) ∧
      (z:ZMod 2)=(if i=j then 0 else 1) := by
    by_cases h : i=j
    · subst j
      exact ⟨0,by simp [sqDist],by simp⟩
    · have ne : (point i).val≠(point j).val := fun same => h (inj (Subtype.ext same))
      obtain ⟨t,eq⟩ := odd _ (point i).property _ (point j).property ne
      refine ⟨2*t+1,?_,?_⟩
      · simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one] using eq
      · simp only [if_neg h,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat]
        rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
  choose q sq par using values
  exact no_five (fun i => P (point i)) s nz q sq par

theorem card_le_four_two {ι : Type*} (S : Finset ι) (P : ι→Plane) (s : ℝ) (nz : s≠0)
    (two : ∀x∈S,∀y∈S,x≠y→sqDist (P x) (P y)=s ∨ sqDist (P x) (P y)=3*s) :
    S.card≤4 := by
  apply card_le_four S P s nz
  intro x mx y my xy
  rcases two x mx y my xy with first|third
  · exact ⟨0,by simpa using first⟩
  · refine ⟨1,?_⟩
    rw [third]
    norm_num <;> ring

end Erdos132.SignedOddSquared
#print axioms Erdos132.SignedOddSquared.no_five
#print axioms Erdos132.SignedOddSquared.card_le_four
#print axioms Erdos132.SignedOddSquared.card_le_four_two
