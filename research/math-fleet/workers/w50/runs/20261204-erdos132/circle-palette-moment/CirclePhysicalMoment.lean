import CirclePhysicalRadiusGrowth
import CirclePaletteMoment
import CirclePaletteIncidence

namespace Erdos132.CircleSignedGrid
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.CircleOutlierBudget (spokes spoke_size)
open Erdos132.TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Exact Euclidean second-moment refinements. Count all occupied
positive outsider radii, including arbitrarily many observers. -/
theorem observed_moment_growth (A B : Finset Plane) (sub : B⊆A) (o : Plane) (r : ℝ)
    (rp : 0<r) (circle : ∀b∈B,dist b o=r) (many : 3≤B.card) :
    let s := (outsiderRadii A o r).card
    let D := (spectrum A).card
    let d := (spectrum B).card
    (s*B.card≤4*D ∨ B.card^8≤1760^3*D^3*d^4) ∧
      (s*B.card≤20*D ∨ B.card^8≤(20*D)^7) := by
  classical
  let T := outsiderRadii A o r
  let U := T.attach
  let pick (i : {d // d∈T}) := (mem_image.mp i.property).choose
  have spec (i : {d // d∈T}) :
      pick i∈A ∧ pick i≠o ∧ dist (pick i) o≠r ∧ dist (pick i) o=i.val := by
    have h := (mem_image.mp i.property).choose_spec
    exact ⟨(mem_filter.mp h.1).1,(mem_filter.mp h.1).2.1,(mem_filter.mp h.1).2.2,h.2⟩
  let P := U.image pick
  have pi (i : {d // d∈T}) : pick i∈P := mem_image_of_mem _ (mem_attach _ _)
  have unique (i j : {d // d∈T}) (eq : dist (pick i) o=dist (pick j) o) : i=j :=
    Subtype.ext ((spec i).2.2.2.symm.trans (eq.trans (spec j).2.2.2))
  have away : ∀p∈P,p≠o := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact (spec i).2.1
  have diff : ∀p∈P,∀q∈P,p≠q → dist p o≠dist q o := by
    intro p hp q hq ne eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    exact ne (congrArg pick (unique i j eq))
  obtain ⟨I,cubic,pairs⟩ := exists_intersection_bound B P o r rp circle many away diff
  let row (i : {d // d∈T}) := spokes B (pick i)
  have included (i : {d // d∈T}) (_ : i∈U) : row i⊆spectrum A := by
    intro d hd
    obtain ⟨b,hb,eq⟩ := mem_image.mp hd
    have ne : b≠pick i := fun same => (spec i).2.2.1 (same ▸ circle b hb)
    exact mem_image.mpr ⟨(b,pick i),mem_offDiag.mpr ⟨sub hb,(spec i).1,ne⟩,eq⟩
  have shared (i : {d // d∈T}) (_ : i∈U) (j : {d // d∈T}) (_ : j∈U) (ne : i≠j) :
      (row i ∩ row j).card≤I :=
    pairs _ (pi i) _ (pi j) (fun same => ne (unique i j (congrArg (fun p => dist p o) same)))
  let a := ∑i∈U,(row i).card
  have mass : U.card*B.card≤2*a := calc
    _ = ∑_i∈U,B.card := by simp
    _ ≤ ∑i∈U,2*(row i).card := sum_le_sum (fun i _ => spoke_size B o r circle (spec i).2.1)
    _ = _ := by rw [mul_sum]
  have moment := Erdos132.CirclePaletteMoment.palette_moment U (spectrum A) row included I shared
  have cap : U.card*(U.card-1)≤U.card^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have weaker : a^2≤(spectrum A).card*(a+U.card^2*I) :=
    moment.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _))
  have old : spectrum B⊆spectrum A := by
    intro d hd
    obtain ⟨v,hv,eq⟩ := mem_image.mp hd
    obtain ⟨x,y,ne⟩ := mem_offDiag.mp hv
    exact mem_image.mpr ⟨v,mem_offDiag.mpr ⟨sub x,sub y,ne⟩,eq⟩
  simpa only [U,card_attach,T] using Erdos132.CirclePaletteMoment.calibrated B.card (spectrum A).card
    (spectrum B).card U.card I a (card_le_card old) mass weaker cubic

/-- With the canonical rare budget the uniform numerical constant is 20. -/
theorem rare_moment_growth (A B : Finset Plane) (sub : B⊆A) (o : Plane) (r : ℝ)
    (rp : 0<r) (circle : ∀b∈B,dist b o=r) (many : 3≤B.card) :
    let s := (outsiderRadii A o r).card
    let F := (rareDistances A).card+A.card/2
    (s*B.card≤4*F ∨ B.card^8≤1760^3*F^3*(spectrum B).card^4) ∧
      (s*B.card≤20*F ∨ B.card^8≤(20*F)^7) := by
  classical
  let F := (rareDistances A).card+A.card/2
  have size := card_le_card sub
  have budget : (spectrum A).card<F := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  obtain ⟨mixed,uniform⟩ := observed_moment_growth A B sub o r rp circle many
  constructor
  · rcases mixed with few|large
    · exact Or.inl (few.trans (Nat.mul_le_mul_left _ budget.le))
    · exact Or.inr (large.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left budget.le 3))))
  · rcases uniform with few|large
    · exact Or.inl (few.trans (Nat.mul_le_mul_left _ budget.le))
    · exact Or.inr (large.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 20 budget.le) 7))

end Erdos132.CircleSignedGrid
#print axioms Erdos132.CircleSignedGrid.observed_moment_growth
#print axioms Erdos132.CircleSignedGrid.rare_moment_growth
