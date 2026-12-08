import CappedElevenBasics
import ConstantDistanceMoment

noncomputable section
namespace Erdos132.CappedEleven

open Finset Erdos132.FieldTables
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Erdos132.ConstantDistanceMoment (moment center few_radii_of_equal_moments)
open scoped BigOperators

/-- Diagonal sentinel 3, with the three actual colours numbered 0 through 2. -/
private def heptTag : Fin 7 → Fin 7 → Nat :=
  ![![3,0,0,1,2,2,1],
    ![0,3,1,0,2,1,2],
    ![0,1,3,2,1,2,0],
    ![1,0,2,3,1,0,2],
    ![2,2,1,1,3,0,0],
    ![2,1,2,0,0,3,1],
    ![1,2,0,2,0,1,3]]

private def heptValue (R : Nat → ℝ) (k : Nat) : ℝ :=
  if k = 3 then 0 else (R k)^2

private theorem heptUpperTable :
    ∀ i j : Fin 7, i < j →
      heptTag i j = (colour (k:=4) 0x101021148a04a440 i j).val ∧ heptTag i j < 3 := by
  decide +kernel

private theorem heptDiagonal : ∀ i : Fin 7, heptTag i i = 3 := by decide +kernel
private theorem heptSymmetric : ∀ i j : Fin 7, heptTag i j = heptTag j i := by decide +kernel

private theorem heptRowSum (R : Nat → ℝ) (i : Fin 7) :
    (∑ j : Fin 7, heptValue R (heptTag i j)) = 2*((R 0)^2+(R 1)^2+(R 2)^2) := by
  fin_cases i <;> simp [Fin.sum_univ_succ,heptValue,heptTag] <;> ring

/-- The physical heptagon has the same squared-distance moment at each vertex. -/
theorem hept_equal_moments {A : Finset Plane} {x : Nat → Plane} {R : Nat → ℝ}
    (ctx : Context A 7 x R)
    (core : ∀ i j : Fin 7, i < j →
      sqDist (x i.val) (x j.val) = (R (colour (k:=4) 0x101021148a04a440 i j).val)^2) :
    ∀ a ∈ physicalCore 7 x, ∀ b ∈ physicalCore 7 x,
      moment (physicalCore 7 x) a = moment (physicalCore 7 x) b := by
  classical
  let site (i : Fin 7) := x i.val
  let B := physicalCore 7 x
  have inj : Function.Injective site := by
    intro i j h
    apply Fin.ext
    by_contra ne
    exact ctx.distinct i.val i.isLt j.val j.isLt ne h
  have enumerated : B = Finset.univ.image site := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,eq⟩ := mem_physicalCore.mp ha
      exact mem_image.mpr ⟨⟨i,hi⟩,mem_univ _,eq⟩
    · intro ha
      obtain ⟨i,_,eq⟩ := mem_image.mp ha
      exact mem_physicalCore.mpr ⟨i.val,i.isLt,eq⟩
  have above (i j : Fin 7) (ij : i < j) :
      sqDist (site i) (site j) = heptValue R (heptTag i j) := by
    obtain ⟨tag,short⟩ := heptUpperTable i j ij
    have ne : heptTag i j ≠ 3 := by omega
    simpa only [heptValue,if_neg ne,tag,site] using core i j ij
  have entry (i j : Fin 7) : sqDist (site i) (site j) = heptValue R (heptTag i j) := by
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact above i j lt
    · simp [sqDist,heptDiagonal,heptValue]
    · rw [heptSymmetric i j]
      simpa only [sqDist,dist_comm (site i) (site j)] using above j i gt
  have row (i : Fin 7) : moment B (site i) = 2*((R 0)^2+(R 1)^2+(R 2)^2) := by
    unfold moment
    rw [enumerated,Finset.sum_image (fun a _ b _ eq => inj eq)]
    calc
      _ = ∑ j : Fin 7, heptValue R (heptTag i j) :=
        Finset.sum_congr rfl (fun j _ => entry i j)
      _ = _ := heptRowSum R i
  have regular : ∀ a ∈ B, ∀ b ∈ B, moment B a = moment B b := by
    intro a ha b hb
    rw [enumerated] at ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact (row i).trans (row j).symm
  exact regular

/-- The centroid is a physical circumcenter, for any numbering of the core.
Taking the observer chart's permutation preserves the same witness. -/
theorem hept_center_reindexed {A : Finset Plane} {x : Nat → Plane} {R : Nat → ℝ}
    (ctx : Context A 7 x R)
    (core : ∀ i j : Fin 7, i < j →
      sqDist (x i.val) (x j.val) = (R (colour (k:=4) 0x101021148a04a440 i j).val)^2)
    (order : Fin 7 → Fin 7) :
    ∃ o : Plane, ∀ i j : Fin 7,
      sqDist o (x (order i).val) = sqDist o (x (order j).val) := by
  classical
  let B := physicalCore 7 x
  have here (i : Fin 7) : x i.val ∈ B := mem_physicalCore.mpr ⟨i.val,i.isLt,rfl⟩
  have present : B.Nonempty := ⟨x 0,here 0⟩
  refine ⟨center B,?_⟩
  intro i j
  have same := (Erdos132.ConstantDistanceMoment.moment_iff B present
    (x (order i).val) (x (order j).val)).mp
    (hept_equal_moments ctx core _ (here (order i)) _ (here (order j)))
  exact congrArg (fun d : ℝ => d^2)
    ((dist_comm _ _).trans (same.trans (dist_comm _ _)))

/-- Every observer with at most three radii to the seven root sites is their
centroid. The four exterior sites of a capped deletion cannot all be that point. -/
theorem hept_excludes_of_three_radii {A : Finset Plane} {x : Nat → Plane} {R : Nat → ℝ}
    (ctx : Context A 7 x R)
    (core : ∀ i j : Fin 7, i < j →
      sqDist (x i.val) (x j.val) = (R (colour (k:=4) 0x101021148a04a440 i j).val)^2)
    (few : ∀ p ∈ A \ physicalCore 7 x, ((physicalCore 7 x).image (dist p)).card ≤ 3) :
    False := by
  classical
  let B := physicalCore 7 x
  let O := A \ B
  have regular : ∀ a ∈ B, ∀ b ∈ B, moment B a = moment B b := hept_equal_moments ctx core
  have size : B.card = 7 := core_card ctx
  have present : B.Nonempty := card_pos.mp (by omega)
  have shared (p : Plane) (hp : p ∈ O) : p = center B := by
    let S := B.image (dist p)
    have small : S.card ≤ 3 := few p hp
    have cover (a : Plane) (ha : a ∈ B) : dist a p ∈ S :=
      mem_image.mpr ⟨a,ha,dist_comm p a⟩
    exact (few_radii_of_equal_moments B B present regular p S cover (by omega)).1
  have bound : O ⊆ {center B} := by
    intro p hp
    exact mem_singleton.mpr (shared p hp)
  have cardO : O.card = 4 := by
    change (A \ physicalCore 7 x).card = 4
    rw [card_sdiff_of_subset ctx.inSet,ctx.size,core_card ctx]
  have contra := card_le_card bound
  rw [card_singleton,cardO] at contra
  omega

#print axioms Erdos132.CappedEleven.hept_equal_moments
#print axioms Erdos132.CappedEleven.hept_center_reindexed
#print axioms Erdos132.CappedEleven.hept_excludes_of_three_radii
end Erdos132.CappedEleven
