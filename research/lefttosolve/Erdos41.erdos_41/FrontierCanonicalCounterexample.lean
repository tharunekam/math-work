module
prelude
public import FrontierCanonicalPath
public import FrontierIndex

@[expose] public section
namespace Erdos41.FrontierCanonicalCounterexample

/-- Unbounded finite survival is equivalent to an infinite B₃ sequence
meeting all deadlines, in a core-only proof via the least viable child. -/
theorem exact (d : Nat → Nat) :
    FrontierViability.Viable d 0 [] ↔ ∃ f : Nat → Nat,
      (∀i j,i<j → f i<f j) ∧ (∀i, f i≤d (i+1)) ∧
        PrefixTransplant.B3 (fun a => ∃i,f i=a) := by
  constructor
  · intro alive
    have emptyB : PrefixTransplant.B3 (fun a => a∈([] : List Nat)) := by
      intro u v hu _ hl _ _
      cases u with
      | nil => simp at hl
      | cons a as => exact False.elim (by simpa using hu a (by simp))
    let s : FrontierCanonicalPath.Node d := ⟨0,[],by simp,emptyB,alive⟩
    have data := FrontierCanonicalPath.infinite s
    exact ⟨FrontierCanonicalPath.seq s,data.1,
      fun i => by simpa only [s,Nat.zero_add] using data.2.1 i,data.2.2⟩
  · rintro ⟨f,strict,limit,hb⟩ n
    cases ans : FrontierCandidates.empty d n 0 [] with
    | false => rfl
    | true =>
      apply False.elim ((FrontierIndex.empty_iff d n).mp ans ?_)
      let g (i : Fin n) : Fin (d (i.val+1)+1) := ⟨f i.val, Nat.lt_succ_of_le (limit i.val)⟩
      refine ⟨g,fun i j h => strict i.val j.val h,?_⟩
      have sub (a : Nat) (ha : ∃i,(g i).val=a) : ∃j,f j=a := by
        obtain ⟨i,rfl⟩ := ha
        exact ⟨i.val,rfl⟩
      intro u v hu hv
      exact hb u v (fun a ha => sub a (hu a ha)) (fun a ha => sub a (hv a ha))

end Erdos41.FrontierCanonicalCounterexample
#print axioms Erdos41.FrontierCanonicalCounterexample.exact
