/- SPDX-License-Identifier: Apache-2.0
A finite family of accepted words rules out one winning root payoff whose
successful labels are covered by their paired Architect records. Thinning
chooses the single record pair used by the subsequent physical replay.
-/
import W19ExactWord
namespace W19CertifiedCover
open W19PlainFinish W19CursorTransfer W19ControlShape W19RecordedChoice W19WeaveTokens
  W19GlobalTurns W19LateBranchRules W19FamilyReduction W19ExactChoices W19ExactWord

structure Entry where
  leftRecord : List ℕ
  rightRecord : List ℕ
  word : List W19ExactBoard.Event

def Checks (e : Entry) := accepts e.leftRecord e.rightRecord e.word

def Covers (e : Entry) : Result → Prop
  | none => False
  | some ((ls,_),(rs,_),_) => ls=e.leftRecord ∧ rs=e.rightRecord

/-- Only one initial game is needed. The original payoff may contain any
number of successful labels sharing each record pair. The finite index type
may be empty; a winning play combined with the cover supplies an index. -/
theorem finite {ι : Type} [Finite ι] (entries : ι→Entry) (checked : ∀ i, Checks (entries i)=true)
    (P : Pay V V) (bad : ¬P none) (cover : ∀ z, P z → ∃ i, Covers (entries i) z)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (win : RootWin f P floor) : Triangle P := by
  classical
  let p := markCounts (root 2) []
  let t := increasing (p.interleave p) floor
  obtain ⟨x,y,b,_,_,_,accepted,_,_,_,_⟩ := completePairPosition f P bad p p floor win
  obtain ⟨fallback,_⟩ := cover (some (x,y,b)) accepted
  let label : Result → ι := fun z => if h : P z then (cover z h).choose else fallback
  have exactLabel (z : Result) (hz : P z) : Covers (entries (label z)) z := by
    simp only [label,dif_pos hz]
    exact (cover z hz).choose_spec
  obtain ⟨h,hh,i,w⟩ := chooseLabel t P label f win
  let Q : Pay V V := fun z => P z ∧ label z=i
  have supported : ∀ ls x rs y b, Q (some ((ls,x),(rs,y),b)) →
      ls=(entries i).leftRecord ∧ rs=(entries i).rightRecord := by
    intro ls a rs b s ok
    have e := exactLabel _ ok.1
    rw [ok.2] at e
    exact e
  let g : Family := ⟨f∘h,hf.comp hh,(entries i).leftRecord,(entries i).rightRecord,
    Q,fun q => bad q.1,supported⟩
  obtain ⟨a,b,c,s,hab,hac,hbc⟩ := certificate g (entries i).word (checked i) floor w
  exact ⟨a,b,c,_,_,_,_,_,_,s,hab.1,hac.1,hbc.1⟩

theorem finite_edges {ι : Type} [Finite ι] (entries : ι→Entry) (checked : ∀ i, Checks (entries i)=true)
    (P : Pay V V) (bad : ¬P none) (cover : ∀ z, P z → ∃ i, Covers (entries i) z)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (win : RootWin f P floor) (E : V → V → Prop)
    (edge : ∀ ls x rs y s, P (some ((ls,x),(rs,y),s)) → E x y) :
    ∃ x y z, E x y ∧ E x z ∧ E y z := by
  obtain ⟨x,y,z,_,_,_,_,_,_,_,xy,xz,yz⟩ := finite entries checked P bad cover f hf floor win
  exact ⟨x,y,z,edge _ _ _ _ _ xy,edge _ _ _ _ _ xz,edge _ _ _ _ _ yz⟩

/-- A directly computable certificate list. Duplicate entries and the empty
list require no auxiliary assumptions. -/
theorem list (entries : List Entry) (checked : entries.all Checks=true)
    (P : Pay V V) (bad : ¬P none)
    (cover : ∀ z,P z → ∃ e∈entries, Covers e z) (f : ℕ→ℕ) (hf : StrictMono f)
    (floor : ℕ) (win : RootWin f P floor) : Triangle P := by
  apply finite (fun i : Fin entries.length => entries.get i) _ P bad _ f hf floor win
  · intro i
    exact List.all_eq_true.mp checked _ (List.get_mem ..)
  · intro z hp
    obtain ⟨e,he,hz⟩ := cover z hp
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
    exact ⟨i,hi ▸ hz⟩

end W19CertifiedCover
