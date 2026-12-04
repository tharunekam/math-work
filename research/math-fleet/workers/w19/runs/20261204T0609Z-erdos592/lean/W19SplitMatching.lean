/- SPDX-License-Identifier: Apache-2.0
A countably infinite matching, with witnesses all at the same sufficiently
late physical child and exact record pair.
-/
import W19SplitFreshEdges
namespace W19SplitMatching
open W19MarkedCuts W19GlobalTurns W19ActualTraceCover W19SplitGrowthWitness W19SplitTracePrefix
  W19FamilyReduction W19GamePrediction W19IncreasingRecordBarrier W19FixedOrEscaping
  W19StrictRecordGrowth W19UnmarkedInsideObstruction W19SplitFreshEdges
noncomputable section

theorem matching {G : SimpleGraph V} {g h : ℕ→ℕ} {floor p kids c}
    (live : Supported (markedInside G) g h floor p kids c) (strict : StrictMono (g∘h))
    (n : ℕ) (hn : Encodable.encode p≤n)
    (big : 6*((addressEvents g (rootGame floor) p).filterMap Event.number).length+14 <
      weight (c (Encodable.encode p))+(n-Encodable.encode p)) :
    ∃ t : ℕ→Trace floor,
      (∀ i,G.Adj (t i).x (t i).y ∧ (t i).side=true ∧ record (t i).label=c n ∧
        ∃ suffix,(t i).allEvents=addressEvents g (rootGame floor) p ++ .builder ((g∘h) n)::suffix) ∧
      ∀ i j,i<j →
        (t i).x≠(t j).x ∧ (t i).x≠(t j).y ∧ (t i).y≠(t j).x ∧ (t i).y≠(t j).y := by
  let yes (bad : List V) := fixed_child_fresh live strict n hn big bad
  let pick (bad : List V) : Trace floor := (yes bad).choose
  let seen : ℕ→List V := Nat.rec [] (fun _ s => (pick s).x :: (pick s).y :: s)
  let t (i : ℕ) := pick (seen i)
  have step (i : ℕ) : seen (i+1)=(t i).x::(t i).y::seen i := rfl
  have mem (i j : ℕ) (ij : i<j) : (t i).x∈seen j ∧ (t i).y∈seen j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [step]
      by_cases eq : i=j
      · subst j; simp
      · obtain ⟨x,y⟩ := ih (by omega)
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ y)⟩
  refine ⟨t,fun i => ?_,fun i j ij => ?_⟩
  · obtain ⟨edge,side,rec',_,_,prefixEq⟩ := (yes (seen i)).choose_spec
    exact ⟨edge,side,rec',prefixEq⟩
  · obtain ⟨_,_,_,nx,ny,_⟩ := (yes (seen j)).choose_spec
    obtain ⟨hx,hy⟩ := mem i j ij
    exact ⟨fun e => nx (e ▸ hx),fun e => ny (e ▸ hx),fun e => nx (e ▸ hy),fun e => ny (e ▸ hy)⟩

end
end W19SplitMatching
