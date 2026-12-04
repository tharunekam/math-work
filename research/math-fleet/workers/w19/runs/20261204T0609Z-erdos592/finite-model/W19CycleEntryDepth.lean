/- SPDX-License-Identifier: Apache-2.0
At the final source move entering a directed three-cycle, the previous
sink's incident game is precisely the one with the earlier observed depth.
-/
import W19DirectedCycle
namespace W19CycleEntryDepth
open W19PredictedHeader W19LateCursorStack W19BalancedFrontier W19ObservedFrontier
  W19BalancedDescent W19ExclusiveDescent W19TournamentGame W19DirectedCycle W19MarkedCuts

def Before (x y : Option ℕ) : Prop := ∃ j,x=some j ∧ ∀ n,y=some n → j<n

private theorem bound (d : ℕ) (b : Bool) (fs : List (List HeaderReader)) {j}
    (e : sideDepth d b fs=some j) : d≤j := by
  induction fs generalizing d with
  | nil => contradiction
  | cons w ws ih =>
    simp only [sideDepth] at e
    split at e
    · cases e; exact le_rfl
    · exact (Nat.le_succ _).trans (ih _ e)

private theorem headReads (n m : ℕ) (r : HeaderReader) (rs : List HeaderReader)
    (e : overlap n m=r::rs) (b : Bool) : (r::rs).any (fun x => x.reads b)=r.reads b := by
  cases n with
  | zero =>
    cases m with
    | zero => contradiction
    | succ m =>
      change List.replicate (m+1) .second=r::rs at e
      rw [List.replicate_succ] at e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      cases b <;> simp [HeaderReader.reads]
  | succ n =>
    cases m with
    | zero =>
      change List.replicate (n+1) .first=r::rs at e
      rw [List.replicate_succ] at e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      cases b <;> simp [HeaderReader.reads]
    | succ m =>
      change .both::overlap n m=r::rs at e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      cases b <;> simp [HeaderReader.reads]

theorem projectedDepth (d : ℕ) {fs : List (List HeaderReader)} (g : Balanced fs) {j r rest}
    (found : seek d fs=some (j,r,rest)) (b : Bool) :
    (r.reads b=true → sideDepth d b fs=some j) ∧
    (r.reads b=false → ∀ n,sideDepth d b fs=some n → j<n) := by
  induction fs generalizing d with
  | nil => contradiction
  | cons w ws ih =>
    cases w with
    | nil => exact ih (d+1) (fun a h => g a (List.mem_cons_of_mem _ h)) found
    | cons t ts =>
      change some (d,t,ts::ws)=some (j,r,rest) at found
      obtain ⟨rfl,e⟩ := Prod.mk.inj (Option.some.inj found)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨a,c,h⟩ := g (t::ts) List.mem_cons_self
      have hit := headReads a c t ts h.symm b
      constructor
      · intro good
        simp only [sideDepth,hit,good,ite_true]
      · intro bad n hn
        have later : sideDepth (d+1) b ws=some n := by simpa only [sideDepth,hit,bad,Bool.false_eq_true,if_false] using hn
        exact Nat.lt_of_succ_le (bound _ _ _ later)

def sinkSide {H} (s : Board H) : Owner → Bool
  | .a => s.bcLeft | .b => s.acLeft | .c => s.abLeft

theorem entry_reader {H} {s : Board H} {r u o} (src : source s o) (cy : Cyclic (update s r u o)) :
    r=if sinkSide s o then HeaderReader.second else HeaderReader.first := by
  cases o <;> cases r <;> cases h : s.abLeft <;> cases h' : s.acLeft <;> cases h'' : s.bcLeft <;>
    simp [Cyclic,source,update,HeaderReader.reads,sinkSide,h,h',h''] at *

theorem earlierSink {H} {s : Board H} {r u o} (src : source s o)
    (actual : PartialHandoff (seat s o) u r) (cy : Cyclic (update s r u o)) :
    Before ((seat s o).depth (sinkSide s o)) ((seat s o).depth (!(sinkSide s o))) := by
  obtain ⟨j,rest,hh⟩ := actual.1
  have hd := projectedDepth 0 (seat s o).balanced hh
  have er := entry_reader src cy
  cases e : sinkSide s o with
  | false =>
    have er' : r=.first := by simpa [e] using er
    rw [er'] at hd
    exact ⟨j,(hd false).1 rfl,(hd true).2 rfl⟩
  | true =>
    have er' : r=.second := by simpa [e] using er
    rw [er'] at hd
    exact ⟨j,(hd true).1 rfl,(hd false).2 rfl⟩

theorem readEarlier {H} {s : Board H} {r u o} (src : source s o)
    (actual : PartialHandoff (seat s o) u r) (cy : Cyclic (update s r u o))
    {l v} (hl : Reads ((seat s o).view (sinkSide s o)) l v)
    (sl : (0::l.filterMap Event.number).Pairwise (·<·))
    {t w} (ht : Reads ((seat s o).view (!(sinkSide s o))) t w)
    (st : (0::t.filterMap Event.number).Pairwise (·<·)) : Before (firstDepth l) (firstDepth t) := by
  rw [actualObservation _ _ _ hl sl,actualObservation _ _ _ ht st]
  exact earlierSink src actual cy
end W19CycleEntryDepth
