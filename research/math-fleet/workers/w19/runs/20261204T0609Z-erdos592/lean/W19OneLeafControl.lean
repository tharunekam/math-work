/- SPDX-License-Identifier: Apache-2.0
A root selecting one retained top child, followed only by zero interior
digits, has one actual cut in every increasing physical read. The lemma
also supplies a lawful way to continue an arbitrary physical script.
-/
import W19EmptyTrace
namespace W19OneLeafControl
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19ControlShape W19MarkedCuts
  W19ShapeCodec W19PhysicalRecordTable W19GlobalTurns

theorem zeroRead {A : Type} (p : Script A) (floor : ℕ) : ∃ s x,
    Reads p s x ∧ (floor::s.filterMap Event.number).Pairwise (·<·) ∧
      ∀ n∈s.filterMap countEvent,n=0 := by
  induction p generalizing floor with
  | done x => exact ⟨[],x,.done x,by simp,by simp⟩
  | cut p ih =>
    obtain ⟨s,x,read,sorted,z⟩ := ih floor
    exact ⟨.cut::s,x,.cut read,sorted,z⟩
  | architect next ih =>
    obtain ⟨s,x,read,sorted,z⟩ := ih 0 floor
    refine ⟨.architect 0::s,x,.architect read,sorted,?_⟩
    intro n hn
    exact (List.mem_cons.mp hn).elim id (z n)
  | builder next ih =>
    obtain ⟨s,x,read,sorted,z⟩ := ih (floor+1) (floor+1)
    refine ⟨.builder (floor+1)::s,x,.builder read,?_,z⟩
    change (floor::(floor+1)::s.filterMap Event.number).Pairwise (·<·)
    apply List.pairwise_cons.mpr
    refine ⟨?_,sorted⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hs
    · exact Nat.lt_succ_self _
    · exact (Nat.lt_succ_self _).trans ((List.pairwise_cons.mp sorted).1 _ hs)

theorem oneCut {s : List Event} {x : V} (read : Reads (node 1 (sub 2)) s x)
    (sort : (0::s.filterMap Event.number).Pairwise (·<·))
    (zeros : ∀ n∈s.filterMap countEvent,n=0) : s.count .cut=1 := by
  have rootRead : Reads (root 2) (.architect 1::s) x := .architect read
  obtain ⟨t,positiveTable,recEq,cutEq⟩ := actual rootRead sort
  change 1::s.filterMap countEvent=digits t at recEq
  have lengthOne : t.length=1 := (List.cons.inj recEq).1.symm
  obtain ⟨group,rfl⟩ := List.length_eq_one_iff.mp lengthOne
  have he : s.filterMap countEvent=(group.length-1)::group.map (fun n => n-1) := by
    simpa only [digits,List.flatMap_cons,List.flatMap_nil,List.append_nil] using (List.cons.inj recEq).2
  have positiveGroup := positiveTable group (by simp)
  have hg : group.length-1=0 := zeros _ (he ▸ List.mem_cons_self)
  have hg' : 0<group.length := List.length_pos_iff.mpr positiveGroup.1
  have lg : group.length=1 := by omega
  obtain ⟨n,rfl⟩ := List.length_eq_one_iff.mp lg
  have hn : n-1=0 := zeros _ (he ▸ (by simp))
  have hp := positiveGroup.2 n (by simp)
  have hn1 : n=1 := by omega
  simpa [leafCount,hn1] using cutEq

/-- Retain the exact continuation immediately after a particular cut.
Every new lawful read of that continuation can reuse the same prior cells. -/
theorem afterCut {A : Type} (p : Script A) (pre tail : List Event) (x : A)
    (h : Reads p (pre++(.cut::tail)) x) :
    ∃ rest : Script A,∀ us y,Reads rest us y → Reads p (pre++(.cut::us)) y := by
  induction pre generalizing p with
  | nil =>
    cases h with
    | cut h => exact ⟨_,fun _ _ hr => .cut hr⟩
  | cons e pre ih =>
    cases h with
    | architect h =>
      obtain ⟨q,hq⟩ := ih _ h
      exact ⟨q,fun t y hh => .architect (hq t y hh)⟩
    | builder h =>
      obtain ⟨q,hq⟩ := ih _ h
      exact ⟨q,fun t y hh => .builder (hq t y hh)⟩
    | cut h =>
      obtain ⟨q,hq⟩ := ih _ h
      exact ⟨q,fun t y hh => .cut (hq t y hh)⟩

end W19OneLeafControl
