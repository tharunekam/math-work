/- SPDX-License-Identifier: Apache-2.0
Counts and readCountHistory from the accepted Erdős 591 proof by
@aliuyar1234, upstream 618a8ba165fb9d0097808c5bf546444d1790f289.
A proper reached Architect choice extends a real winning transcript in
the terminal language, on either endpoint. This is a causal necessity,
not a claim that any selected future prefix is reachable.
-/
import W19ShapeCodec
import W19WeaveTokens
namespace W19RecordedChoice
open W19GamePrediction W19PlainFinish W19PlainFinish.Script W19MarkedCuts W19ShapeCodec W19WeaveTokens

def markCounts {A : Type} (p : Script A) (past : List ℕ) : Script (List ℕ × A) :=
  match p with
  | .done x => .done (past,x)
  | .architect t => .architect fun n => markCounts (t n) (past ++ [n])
  | .builder t => .builder fun n => markCounts (t n) past
  | .cut t => .cut (markCounts t past)

theorem readCountHistory {A : Type} (p : Script A) (past : List ℕ)
    {s ns x} (h : Reads (markCounts p past) s (ns,x)) :
    Reads p s x ∧ ns = past ++ s.filterMap countEvent := by
  induction p generalizing past s with
  | done a =>
    cases h
    exact ⟨.done _,by simp⟩
  | cut p ih =>
    cases h with
    | cut h =>
      obtain ⟨hp,he⟩ := ih past h
      exact ⟨.cut hp,he⟩
  | architect t ih =>
    cases h with
    | architect h =>
      obtain ⟨hp,he⟩ := ih _ _ h
      exact ⟨.architect hp,by simpa [countEvent,List.append_assoc] using he⟩
  | builder t ih =>
    cases h with
    | builder h =>
      obtain ⟨hp,he⟩ := ih _ _ h
      exact ⟨.builder hp,he⟩


/-- A chosen left digit on a winning branch has a genuine accepted trace
extending precisely the history already recorded plus this digit. -/
theorem leftChoiceWitness {A B : Type} (f : ℕ → ℕ)
    (P : Option ((List ℕ × A) × B × Bool) → Prop) (bad : ¬ P none)
    (p : Script A) (q : Script B) (past : List ℕ) (n floor : ℕ)
    (win : PairTurn f P true (markCounts p (past ++ [n])) q floor) :
    ∃ x y side l r s, P (some ((past ++ n :: l.filterMap countEvent,x),y,side)) ∧
      Reads p l x ∧ Reads q r y ∧ Weave true l r s side ∧
      (floor :: s.filterMap Event.number).Pairwise (· < ·) := by
  obtain ⟨⟨hist,x⟩,y,side,l,r,s,h,hl,hr,hw,hf⟩ := completePairPosition f P bad _ _ floor win
  obtain ⟨hl',he⟩ := readCountHistory _ _ hl
  subst hist
  exact ⟨x,y,side,l,r,s,by simpa only [List.append_assoc,List.singleton_append] using h,hl',hr,hw,hf⟩

theorem rightChoiceWitness {A B : Type} (f : ℕ → ℕ)
    (P : Option (A × (List ℕ × B) × Bool) → Prop) (bad : ¬ P none)
    (p : Script A) (q : Script B) (past : List ℕ) (n floor : ℕ)
    (win : PairTurn f P false p (markCounts q (past ++ [n])) floor) :
    ∃ x y side l r s, P (some (x,(past ++ n :: r.filterMap countEvent,y),side)) ∧
      Reads p l x ∧ Reads q r y ∧ Weave false l r s side ∧
      (floor :: s.filterMap Event.number).Pairwise (· < ·) := by
  obtain ⟨x,⟨hist,y⟩,side,l,r,s,h,hl,hr,hw,hf⟩ := completePairPosition f P bad (.cut p) _ floor win
  obtain ⟨hr',he⟩ := readCountHistory _ _ hr
  subst hist
  cases hl with
  | cut hl =>
    cases hw with
    | leftMove ne _ => exact (ne rfl).elim
    | leftCut hw =>
      exact ⟨x,y,side,_,r,s,by simpa only [List.append_assoc,List.singleton_append] using h,hl,hr',hw,hf⟩

/-- Terminal-language constraints exclude every forbidden digit, rather
than merely guaranteeing that some legal digit has a successful run. -/
theorem leftChoiceAllowed {A B : Type} (f : ℕ → ℕ)
    (P : Option ((List ℕ × A) × B × Bool) → Prop) (bad : ¬ P none)
    (p : Script A) (q : Script B) (past : List ℕ) (n floor : ℕ)
    (allowed : ℕ → Prop)
    (only : ∀ suffix x y b, P (some ((past ++ n :: suffix,x),y,b)) → allowed n)
    (win : PairTurn f P true (markCounts p (past ++ [n])) q floor) : allowed n := by
  obtain ⟨x,y,b,l,_,_,h,_,_,_,_⟩ := leftChoiceWitness f P bad p q past n floor win
  exact only _ x y b h

theorem rightChoiceAllowed {A B : Type} (f : ℕ → ℕ)
    (P : Option (A × (List ℕ × B) × Bool) → Prop) (bad : ¬ P none)
    (p : Script A) (q : Script B) (past : List ℕ) (n floor : ℕ)
    (allowed : ℕ → Prop)
    (only : ∀ suffix x y b, P (some (x,(past ++ n :: suffix,y),b)) → allowed n)
    (win : PairTurn f P false p (markCounts q (past ++ [n])) floor) : allowed n := by
  obtain ⟨x,y,b,_,r,_,h,_,_,_,_⟩ := rightChoiceWitness f P bad p q past n floor win
  exact only _ x y b h
end W19RecordedChoice
