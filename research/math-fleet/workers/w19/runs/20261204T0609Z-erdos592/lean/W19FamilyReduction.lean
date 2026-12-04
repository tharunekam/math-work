/- SPDX-License-Identifier: Apache-2.0
Thin a single family-supported winning game by its terminal parameter. The
unbounded part has a triangle by the three-game replay. Every remaining
possibility has one of four fixed complete records on both endpoints.
-/
import W19IndependentLateReplay
namespace W19FamilyReduction
open W19PlainFinish W19CursorTransfer W19ControlShape W19RecordedChoice W19GamePrediction
  W19GlobalTurns W19LateControlDigits W19LateBranchRules W19IndependentLateReplay

abbrev Result := Option ((List ℕ × V) × (List ℕ × V) × Bool)

def Triangle (P : Pay V V) := ∃ (a b c : V) (i j k l m n : List ℕ) (s : Bool),
  P (some ((i,a),(j,b),s)) ∧ P (some ((k,a),(l,c),true)) ∧ P (some ((m,b),(n,c),true))

def Singleton (P : Pay V V) (k : ℕ) := ∀ ls x rs y b, P (some ((ls,x),(rs,y),b)) →
    ls=leftDigits k ∧ rs=rightDigits k

def RootWin (f : ℕ→ℕ) (P : Pay V V) (floor : ℕ) :=
  PairTurn f P true (markCounts (root 2) []) (markCounts (root 2) []) floor

def bucket : Result → Fin 5
  | none => 0
  | some (_, (hs,_), _) => ⟨min ((hs[4]?.getD 0)-5) 4,by omega⟩

theorem bucket_value (k : ℕ) (ls : List ℕ) (x y : V) (s : Bool) :
    (bucket (some ((ls,x),(rightDigits k,y),s))).val=min k 4 := by
  simp [bucket,rightDigits]

theorem chooseLabel {L C : Type} [Finite C] (t : LabelledGame L) (P : L → Prop)
    (color : L → C) (f : ℕ → ℕ) (h : (t.score P).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ c, (t.score (fun z => P z ∧ color z=c)).outcome (f∘g) true := by
  have forget {A : Type} (q : LabelledGame A) (G : A → Prop) (past : List ℕ) :
      ((LabelledGame.recordHistory q past).score (fun z => G z.2))=q.score G := by
    induction q generalizing past with
    | terminal => rfl
    | architect t ih => exact congrArg PairGame.architect (funext fun n => ih n _)
    | builder t ih => exact congrArg PairGame.builder (funext fun n => ih n _)
  obtain ⟨g,hg,c,w⟩ := LabelledGame.predictFiniteHistory t P (fun _ z => color z) f h
  exact ⟨g,hg,c,by rw [← forget t (fun z => P z ∧ color z=c) []]; exact w⟩

theorem reduceFamily (P : Pay V V) (hP : Promised P 0) (bad : ¬P none) (f : ℕ→ℕ)
    (hf : StrictMono f) (floor : ℕ) (win : RootWin f P floor) :
    Triangle P ∨ ∃ (i : Fin 4) (h : ℕ→ℕ) (Q : Pay V V), StrictMono h ∧
      (∀ z, Q z → P z) ∧ Singleton Q i.val ∧ RootWin (f∘h) Q floor := by
  let t := increasing ((markCounts (root 2) []).interleave (markCounts (root 2) [])) floor
  obtain ⟨h,hh,c,w⟩ := chooseLabel t P bucket f win
  let Q : Pay V V := fun z => P z ∧ bucket z=c
  have bound (ls : List ℕ) (x : V) (rs : List ℕ) (y : V) (s : Bool)
      (ok : Q (some ((ls,x),(rs,y),s))) :
      ∃ k, ls=leftDigits k ∧ rs=rightDigits k ∧ min k 4=c.val := by
    obtain ⟨k,_,hl,hr⟩ := hP _ _ _ _ _ ok.1
    exact ⟨k,hl,hr,by simpa only [hr,bucket_value] using congrArg Fin.val ok.2⟩
  by_cases high : c.val=4
  · left
    have q0 : Promised Q 0 := fun a b d e s hq => hP a b d e s hq.1
    have q4 : Promised Q 4 := by
      intro a b d e s hq
      obtain ⟨k,hl,hr,hk⟩ := bound a b d e s hq
      exact ⟨k,by omega,hl,hr⟩
    have badQ : ¬Q none := fun hn => bad hn.1
    let G : Game := ⟨f∘h,hf.comp hh,Q,Q,Q,q0,q0,q4,badQ,badQ,badQ⟩
    obtain ⟨_,_,_,a,b,d,s,hab,had,hbd⟩ := replay G floor floor floor w w w
    exact ⟨a,b,d,_,_,_,_,_,_,s,hab.1,had.1,hbd.1⟩
  · right
    refine ⟨⟨c.val,by have := c.isLt; omega⟩,h,Q,hh,fun _ z => z.1,?_,w⟩
    intro ls x rs y s ok
    obtain ⟨k,hl,hr,hk⟩ := bound ls x rs y s ok
    have eq : k=c.val := by omega
    exact ⟨eq ▸ hl,eq ▸ hr⟩

end W19FamilyReduction
