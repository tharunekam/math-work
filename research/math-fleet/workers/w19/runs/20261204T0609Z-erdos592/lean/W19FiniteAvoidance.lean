/- SPDX-License-Identifier: Apache-2.0
A winning root payoff on a triangle-free graph can survive thinning while
avoiding every paired record in an arbitrary finite checked certificate list.
This applies whether or not the original payoff has bounded shape support.
-/
import W19CertifiedCover
namespace W19FiniteAvoidance
open W19PlainFinish W19CursorTransfer W19ControlShape W19RecordedChoice W19GamePrediction
  W19GlobalTurns W19LateBranchRules W19FamilyReduction W19CertifiedCover W19ExactWord

def Outside (entries : List Entry) (P : Pay V V) (z : Result) : Prop :=
  P z ∧ ∀ e∈entries, ¬Covers e z

theorem avoid (entries : List Entry) (hc : entries.all Checks=true) (P : Pay V V)
    (bad : ¬P none) (noTriangle : ¬Triangle P) (f : ℕ→ℕ) (hf : StrictMono f)
    (floor : ℕ) (win : RootWin f P floor) :
    ∃ h : ℕ→ℕ, StrictMono h ∧ RootWin (f∘h) (Outside entries P) floor := by
  classical
  let hit (z : Result) := ∃ e∈entries, Covers e z
  let label (z : Result) := decide (hit z)
  let p := markCounts (root 2) []
  let t := increasing (p.interleave p) floor
  obtain ⟨h,hh,c,w⟩ := chooseLabel t P label f win
  cases c with
  | false =>
    refine ⟨h,hh,LabelledGame.outcomeTrue_mono t ?_ (f∘h) w⟩
    intro z hz
    obtain ⟨hp,he⟩ := hz
    have absent : ¬hit z := of_decide_eq_false he
    exact ⟨hp,fun e hmem hcov => absent ⟨e,hmem,hcov⟩⟩
  | true =>
    let Q : Pay V V := fun z => P z ∧ label z=true
    have tq := W19CertifiedCover.list entries hc Q (fun q => bad q.1)
      (fun z q => of_decide_eq_true q.2) (f∘h) (hf.comp hh) floor w
    obtain ⟨a,b,c,l,r,l',r',l'',r'',s,p,q,v⟩ := tq
    exact (noTriangle ⟨a,b,c,l,r,l',r',l'',r'',s,p.1,q.1,v.1⟩).elim

theorem triangleFree (entries : List Entry) (hc : entries.all Checks=true) (P : Pay V V)
    (bad : ¬P none) (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (win : RootWin f P floor)
    (E : V → V → Prop) (edge : ∀ ls x rs y b,P (some ((ls,x),(rs,y),b)) → E x y)
    (free : ∀ x y z,E x y → E x z → ¬E y z) :
    ∃ h : ℕ→ℕ, StrictMono h ∧ RootWin (f∘h) (Outside entries P) floor := by
  apply avoid entries hc P bad _ f hf floor win
  rintro ⟨x,y,z,_,_,_,_,_,_,_,xy,xz,yz⟩
  exact free x y z (edge _ _ _ _ _ xy) (edge _ _ _ _ _ xz) (edge _ _ _ _ _ yz)

end W19FiniteAvoidance
