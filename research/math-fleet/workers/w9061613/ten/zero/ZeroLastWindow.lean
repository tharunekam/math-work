import ZeroPhysicalEdge
import PhysicalExceptionalEdges
namespace PentominoZeroEdge
open OMA.S_oeis_a214294
open PentominoShallowDiagonal (Cell triple)
open PentominoPhysical

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem empty451 : PentominoStateSet.keys (frontier 19 451 22)=[] := by decide +kernel

private theorem profile451 : triple 451=[(0,3),(3,2),(1,12)] := by decide +kernel
private theorem rotate451 : transposed 451=539 := by decide +kernel

theorem window451 {n : Nat} (large : 22≤n) {F : Finset (Finset Cell)} (pack : IsPacking n F)
    (shape : ∀ x<22,∀ y<19,defect (n:=n) F (x,y) ↔ (x,y)∈triple 451) : False := by
  obtain ⟨active,unique,_,holes⟩ := physical_sweep pack
  have reached := finite_reach (d:=19) (i:=451) (m:=22) (physicalFront active 19) (front_zero active) (by
    intro x hx
    have mask : rowMask 19 x (defect (n:=n) F)=row 19 451 x := by
      apply same_mask
      intro y hy
      rw [shape x hx y hy]
      have raw : catalogue 451=triple 451 := rfl
      rw [raw]
      constructor
      · intro h
        refine ⟨?_,h⟩
        rw [profile451] at h
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
        omega
      · exact And.right
    rw [←mask]
    apply physical_successor _ unique
    exact fun y hy=>holes 19 x y (by omega) (by omega) hy)
  have member := PentominoStateSet.has_keys reached
  simp [empty451] at member

theorem final_window {n i : Nat} (large : 22≤n) {F : Finset (Finset Cell)} (pack : IsPacking n F)
    (exception : i=451 ∨ i=539) (shape : ∀ x<22,∀ y<22,defect (n:=n) F (x,y) ↔ (x,y)∈triple i) : False := by
  rcases exception with rfl|rfl
  · exact window451 large pack (fun x hx y hy=>shape x hx y (by omega))
  · apply window451 large (transpose_packing pack)
    intro x hx y hy
    rw [transposed_defect,shape y (by omega) x hx]
    by_cases a : x<15 ∧ y<15
    · have h := (transpose_rules ⟨451,by decide⟩).2 ⟨y,a.2⟩ ⟨x,a.1⟩
      simpa only [rotate451,catalogue,show 539<576 by decide,show 451<576 by decide,if_true] using h
    · have left : (y,x)∉triple 539 := fun h=>by
        have bounds := (PentominoShallowDiagonal.point_bounds.1 ⟨539,by decide⟩).2.2 _ h
        omega
      have right : (x,y)∉triple 451 := fun h=> a ((PentominoShallowDiagonal.point_bounds.1 ⟨451,by decide⟩).2.2 _ h)
      exact iff_of_false left right

end PentominoZeroEdge
#print axioms PentominoZeroEdge.empty451
#print axioms PentominoZeroEdge.final_window
