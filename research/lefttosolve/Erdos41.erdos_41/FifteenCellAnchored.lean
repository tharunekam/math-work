module
prelude
public import CommonIncrementBlocks
public import FifteenCellCliquesUpstream
public import StructuralUpstream

@[expose] public section
namespace Erdos41.FifteenCellAnchored

/-- Spend the signed analytic displacement once to prescribe the starting
vertex, then apply the local fifteen-cell construction to the common neighbors. -/
theorem anchored (a : Nat → Nat) (rising : StrictMono a)
    (valid : NtupleCondition (Set.range a) 3) (b k t : Nat) (tp : 0<t)
    (fits : 15^k≤t*17769884893) :
    ∃xs : List Nat,xs.length=2^k+1 ∧ b∈xs ∧
      (∀x∈xs,b≤x ∧ x≤b+t*35202141973725) ∧
      xs.Pairwise (fun x y => x<y ∧ (y-x)^3<a y-a x) := by
  have uq : ListTripleBridge.Unique (fun x => ∃i,a i=x) :=
    (Erdos41.list_B3_iff_upstream (fun x => ∃i,a i=x)).mpr valid
  obtain ⟨i,ip,room,edge⟩ := CommonIncrementBlocks.rectangle a
    (fun _ _ lt => rising lt) uq b t 0 (15^k) tp (by simpa only [Nat.zero_add] using fits)
  simp only [Nat.add_zero] at room
  obtain ⟨xs,nx,sx,px⟩ := FifteenCellCliquesUpstream.every_window a rising valid k (b+i)
  refine ⟨b::xs,?_,by simp,?_,?_⟩
  · simp only [List.length_cons,nx]
  · intro x hx
    rcases List.mem_cons.mp hx with eq|mem
    · subst x
      exact ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
    · have support := sx x mem
      omega
  · refine List.Pairwise.cons ?_ px
    intro x hx
    have range := sx x hx
    have arg : x-(b+i)≤15^k := by omega
    have win := edge 0 (x-(b+i)) (Nat.le_refl 0) arg
    simp only [Nat.add_zero] at win
    have restore : b+i+(x-(b+i))=x := by omega
    rw [restore] at win
    exact ⟨by omega,win⟩

end Erdos41.FifteenCellAnchored
#print axioms Erdos41.FifteenCellAnchored.anchored
