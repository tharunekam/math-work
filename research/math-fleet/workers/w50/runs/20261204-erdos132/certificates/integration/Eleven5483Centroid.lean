import ConstantDistanceMoment
import FieldExceptionalSpokes
import ExceptionalSignatureData
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace Erdos132.ElevenRoot5483Circle
open Finset Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldTables Erdos132.FieldTables.Exceptional
open Erdos132.FieldTables.Exceptional.Signature (old spoke)
open Erdos132.FieldTables.Exceptional.Signature.Data (word5483)
open Erdos132.ConstantDistanceMoment
open scoped BigOperators Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def row (i j : Fin 7) : ℕ := if i=j then 4 else old word5483 i j

private theorem balanced (i : Fin 7) : (List.ofFn (row i)).Perm (List.ofFn (row 0)) := by
  have h : ∀ j : Fin 7,(List.ofFn (row j)).Perm (List.ofFn (row 0)) := by decide +kernel
  exact h i

/-- Six equal spokes plus the one diameter would put every old site at the
same distance from the observer. Each of the three old lengths occurs twice
in each old vertex row, so all seven sites lie on a single centroid circle. -/
theorem constant_new_false {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ}
    (ctx : ElevenCoreContext A 7 x R)
    (base : ∀i j : Fin 7,i≠j → dist (x i.val) (x j.val)=R (old word5483 i j))
    (p : Plane) (m : Fin 7) (spokes : ∀i : Fin 7,dist p (x i.val)=R (spoke m.val 4095 i.val)) : False := by
  classical
  let f : Fin 7→Plane := fun i=>x i.val
  let B := (Finset.univ : Finset (Fin 7)).image f
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact ctx.distinct i.val i.isLt j.val j.isLt (fun h=>ne (Fin.ext h)) eq
  have inB (i : Fin 7) : f i∈B := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have many : B.card=7 := by simp [B,Finset.card_image_of_injective _ inj]
  let value (c : ℕ) : ℝ := if c=4 then 0 else (R c)^2
  have short : ∀i j : Fin 7,i≠j → old word5483 i j<4 := by decide +kernel
  have actual (i j : Fin 7) : sqDist (f i) (f j)=value (row i j) := by
    by_cases eq : i=j
    · subst j
      simp [sqDist,row,value]
    · have notFour := (short i j eq).ne
      simp only [row,if_neg eq,value,if_neg notFour]
      exact congrArg (fun d : ℝ=>d^2) (base i j eq)
  have momentRow (i : Fin 7) : moment B (f i)=((List.ofFn (row i)).map value).sum := by
    unfold moment
    dsimp only [B]
    rw [Finset.sum_image (fun a _ b _ h=>inj h)]
    simp only [actual,List.map_ofFn,Function.comp_def,Fin.sum_ofFn]
  have equalRow (i j : Fin 7) : moment B (f i)=moment B (f j) := by
    rw [momentRow,momentRow]
    exact (((balanced i).trans (balanced j).symm).map value).sum_eq
  have regular : ∀u∈B,∀v∈B,moment B u=moment B v := by
    intro u hu v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact equalRow i j
  have dich : ∀a i : Fin 7,spoke a.val 4095 i.val=3 ∨ spoke a.val 4095 i.val=4 := by decide +kernel
  let palette : Finset ℝ := {R 3,R 4}
  have covers : ∀z∈B,dist z p∈palette := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    rw [dist_comm]
    change dist p (x i.val)∈palette
    rw [spokes i]
    rcases dich m i with hit|hit <;> simp [palette,hit]
  have sizeP : palette.card≤2 := by
    dsimp only [palette]
    exact (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨_,d,uniform⟩ := few_radii_of_equal_moments B B ⟨f 0,inB 0⟩ regular p palette covers (by omega)
  have exists3 : ∀a : Fin 7,∃j : Fin 7,spoke a.val 4095 j.val=3 := by decide +kernel
  obtain ⟨j,hj⟩ := exists3 m
  have atPin : spoke m.val 4095 m.val=4 := by simp [spoke]
  have diff : R 4=R 3 := calc
    R 4=dist p (f m) := by simpa only [atPin] using (spokes m).symm
    _=dist (f m) p := dist_comm _ _
    _=d := uniform _ (inB m)
    _=dist (f j) p := (uniform _ (inB j)).symm
    _=dist p (f j) := dist_comm _ _
    _=R 3 := by simpa only [hj] using spokes j
  exact (ctx.top 3 (by decide)).ne diff.symm

end Erdos132.ElevenRoot5483Circle
#print axioms Erdos132.ElevenRoot5483Circle.constant_new_false
