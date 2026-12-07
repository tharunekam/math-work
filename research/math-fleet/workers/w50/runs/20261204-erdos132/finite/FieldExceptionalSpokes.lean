import FieldExceptionalEncoding
import FieldExceptionalSingletons
import FieldExceptionalLeafGeometry
import Mathlib.Data.Finset.Card

namespace Erdos132.FieldTables.Exceptional
open Finset
open scoped Classical
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldTables
open Erdos132.FieldTables.Exceptional.Signature

/-- A genuine singleton diameter spoke yields the base-four replacement
code, with all original distances (including its unique diameter) identified. -/
theorem singleton_spokes {A : Finset Plane} {n : Nat} {x : Nat → Plane} {R : Nat → ℝ}
    (c : ElevenCoreContext A (n+1) x R) {p : Plane}
    (inside : p∈A) (outside : p∉physicalCore (n+1) x)
    (single : ((physicalCore (n+1) x).filter (fun b => dist p b=R 4)).card=1) :
    ∃ m : Fin (n+1),∃ t<4^n,∀ i : Fin (n+1),dist p (x i.val)=R (spoke m.val t i.val) := by
  classical
  let B := physicalCore (n+1) x
  have insideB (i : Fin (n+1)) : x i.val∈B := mem_physicalCore.mpr ⟨i.val,i.isLt,rfl⟩
  obtain ⟨b,one⟩ := Finset.card_eq_one.mp single
  have picked : b∈B.filter (fun b => dist p b=R 4) := by
    change b∈(physicalCore (n+1) x).filter _
    rw [one]
    simp
  obtain ⟨j,hj,eq⟩ := mem_physicalCore.mp (mem_filter.mp picked).1
  let m : Fin (n+1) := ⟨j,hj⟩
  have dm : dist p (x m.val)=R 4 := eq.symm ▸ (mem_filter.mp picked).2
  have measure (i : Fin (n+1)) : ∃ k≤4,dist p (x i.val)=R k :=
    c.measured p inside _ (c.inSet (insideB i)) (fun eq => outside (eq.symm ▸ insideB i))
  let f := fun i : Fin (n+1) => Classical.choose (measure i)
  have data (i : Fin (n+1)) : f i≤4 ∧ dist p (x i.val)=R (f i) := Classical.choose_spec (measure i)
  have centre : f m=4 := by
    by_contra h
    have lt : f m<4 := by have := (data m).1; omega
    exact (c.top (f m) lt).ne ((data m).2.symm.trans dm)
  have short (i : Fin (n+1)) (ne : i≠m) : f i<4 := by
    by_contra! large
    have e : f i=4 := by have := (data i).1; omega
    have hit : x i.val∈B.filter (fun b => dist p b=R 4) :=
      mem_filter.mpr ⟨insideB i,e ▸ (data i).2⟩
    change x i.val∈(physicalCore (n+1) x).filter _ at hit
    rw [one,Finset.mem_singleton] at hit
    have same : x i.val=x m.val := hit.trans eq.symm
    exact c.distinct _ i.isLt _ m.isLt (fun h => ne (Fin.ext h)) same
  obtain ⟨t,bt,h⟩ := encode_singleton m f centre short
  exact ⟨m,t,bt,fun i => (data i).2.trans (congrArg R (h i).symm)⟩

/-- Replace the uniquely diameter-adjacent core site by the exterior point
and retain all original labels on the resulting short-coloured diagram. -/
theorem replacement_chart {A : Finset Plane} {n : Nat} {x : Nat → Plane} {R : Nat → ℝ}
    (c : ElevenCoreContext A n x R) {p : Plane} (inA : p∈A) (outside : p∉physicalCore n x)
    (word : Nat) (m : Fin n) (t : Nat)
    (base : ∀ i j : Fin n,i≠j → dist (x i.val) (x j.val)=R (old word i j))
    (star : ∀ i : Fin n,dist p (x i.val)=R (spoke m.val t i.val)) :
    ∃ g : Fin n ↪ Plane,(∀ i,g i∈A) ∧
      ∀ i j : Fin n,i≠j → dist (g i) (g j)=R (replaced word m t i j) := by
  classical
  have oldIn (i : Fin n) : x i.val∈physicalCore n x := mem_physicalCore.mpr ⟨i.val,i.isLt,rfl⟩
  let g (i : Fin n) := if i=m then p else x i.val
  have inj : Function.Injective g := by
    intro i j eq
    by_cases hi : i=m <;> by_cases hj : j=m
    · exact hi.trans hj.symm
    · have h : p=x j.val := by simpa [g,hi,hj] using eq
      exact False.elim (outside (h.symm ▸ oldIn j))
    · have h : x i.val=p := by simpa [g,hi,hj] using eq
      exact False.elim (outside (h ▸ oldIn i))
    · have h : x i.val=x j.val := by simpa [g,hi,hj] using eq
      by_contra ne
      exact c.distinct _ i.isLt _ j.isLt (fun v => ne (Fin.ext v)) h
  refine ⟨⟨g,inj⟩,?_,?_⟩
  · intro i
    change g i∈A
    by_cases h : i=m <;> simp only [g,h,if_true,if_false]
    · exact inA
    · exact c.inSet (oldIn i)
  · intro i j ne
    change dist (g i) (g j)=_
    by_cases hi : i=m <;> by_cases hj : j=m
    · exact False.elim (ne (hi.trans hj.symm))
    · simpa only [g,replaced,hi,hj,if_true,if_false] using star j
    · simpa only [g,replaced,hi,hj,if_true,if_false,dist_comm (x i.val) p] using star i
    · simpa only [g,replaced,hi,hj,if_true,if_false] using base i j ne

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.singleton_spokes
#print axioms Erdos132.FieldTables.Exceptional.replacement_chart
