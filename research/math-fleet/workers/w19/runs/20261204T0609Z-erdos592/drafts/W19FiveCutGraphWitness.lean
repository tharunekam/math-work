/- SPDX-License-Identifier: Apache-2.0
A triangle-free graph with an original winning inside root payoff has a
further winning subpayoff and an actual successful trace with at least
five left cuts and four right cuts.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import W19InsideFiveCuts
namespace W19FiveCutGraphWitness
open W19LateBranchRules W19GlobalTurns W19CursorTransfer W19ActualTraceCover
  W19FamilyReduction W19InsideFiveCuts

theorem unavoidable (g : SimpleGraph V) (hg : g.CliqueFree 3) (P : Pay V V)
    (bad : ¬P none) (edge : ∀ ls x rs y b,P (some ((ls,x),(rs,y),b)) → g.Adj x y)
    (f : ℕ → ℕ) (hf : StrictMono f) (floor : ℕ) (win : RootWin f P floor)
    (inside : ∀ t : Trace floor, P t.label → t.side=true) :
    ∃ h : ℕ → ℕ, StrictMono h ∧ RootWin (f∘h) (Large P) floor ∧
      ∃ t : Trace floor, P t.label ∧ t.side=true ∧
        5≤t.leftEvents.count .cut ∧ 4≤t.rightEvents.count .cut := by
  have noTriangle : ¬Triangle P := by
    rintro ⟨a,b,c,l,r,l',r',l'',r'',s,p,q,v⟩
    have xy := edge _ _ _ _ _ p
    have xz := edge _ _ _ _ _ q
    have yz := edge _ _ _ _ _ v
    exact g.isIndepSet_neighborSet_of_triangleFree hg a xy xz yz.ne yz
  obtain ⟨h,hh,hw⟩ := thin P bad noTriangle f hf floor win
  obtain ⟨t,ht⟩ := witness (Large P) (fun hz => bad hz.1) (f∘h) floor hw
  have hs := inside t ht.1
  exact ⟨h,hh,hw,t,ht.1,hs,large_cuts t ht hs⟩
end W19FiveCutGraphWitness
