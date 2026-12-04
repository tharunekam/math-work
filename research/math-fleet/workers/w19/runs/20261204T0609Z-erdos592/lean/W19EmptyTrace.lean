/- SPDX-License-Identifier: Apache-2.0
A genuine counterexample to any unconditional one-extra-left-cut rule:
both raw rank-three roots may have zero retained children and return false.
The unmarked physical data are read with strictly increasing Builder values.
-/
import W19ActualCutBalance
namespace W19EmptyTrace
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19MarkedCuts W19ControlShape
  W19WeaveTokens W19ActualTraceCover

theorem plainRead {A : Type} (p : Script A) (plain : Plain p) (floor : ℕ) :
    ∃ s x,Reads p s x ∧ (floor::s.filterMap Event.number).Pairwise (·<·) := by
  induction p generalizing floor with
  | done x => exact ⟨[],x,.done x,by simp⟩
  | cut _ _ | architect _ _ => exact plain.elim
  | builder f ih =>
    obtain ⟨s,x,hs,hi⟩ := ih (floor+1) (plain _) (floor+1)
    refine ⟨.builder (floor+1)::s,x,.builder hs,?_⟩
    change (floor::(floor+1)::s.filterMap Event.number).Pairwise (·<·)
    apply List.pairwise_cons.mpr
    refine ⟨?_,hi⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl | htail
    · exact Nat.lt_succ_self _
    · exact (Nat.lt_succ_self _).trans ((List.pairwise_cons.mp hi).1 _ htail)

private theorem finiteBound (s : List ℕ) : ∃ n,∀ x∈s,x≤n := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons a s ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨max a n,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (hn x hx).trans (le_max_right _ _)

private theorem drainLeft (l r : List Event) (hl : Event.cut ∉ l) (hr : Event.cut ∉ r) :
    Weave true l r (l++r) false := by
  induction l with
  | nil => exact .finishLeft hr
  | cons e l ih =>
    apply Weave.leftMove
    · intro he
      exact hl (he ▸ List.mem_cons_self)
    · exact ih (fun hc => hl (List.mem_cons_of_mem _ hc))

theorem zeroZero (floor : ℕ) :
    ∃ t : Trace floor,t.side=false ∧ t.leftEvents.count .cut=0 ∧ t.rightEvents.count .cut=0 := by
  let p := node 0 (sub 2)
  have plain : Plain p := subFalsePlain 3
  obtain ⟨l,x,hl,sl⟩ := plainRead p plain floor
  obtain ⟨N,hn⟩ := finiteBound (floor::l.filterMap Event.number)
  obtain ⟨r,y,hr,sr⟩ := plainRead p plain N
  have lz := plainNoCuts p plain hl
  have rz := plainNoCuts p plain hr
  let ls := Event.architect 0::l
  let rs := Event.architect 0::r
  have lc : ls.count .cut=0 := by simpa [ls] using lz
  have rc : rs.count .cut=0 := by simpa [rs] using rz
  have sorted : ((floor::l.filterMap Event.number)++r.filterMap Event.number).Pairwise (·<·) :=
    List.pairwise_append.mpr ⟨sl,(List.pairwise_cons.mp sr).2,
      fun a ha b hb => (hn a ha).trans_lt ((List.pairwise_cons.mp sr).1 b hb)⟩
  refine ⟨⟨x,y,false,ls,rs,ls++rs,.architect hl,.architect hr,
    drainLeft _ _ (List.count_eq_zero.mp lc) (List.count_eq_zero.mp rc),?_⟩,rfl,lc,rc⟩
  rw [List.filterMap_append]
  exact sorted

end W19EmptyTrace
