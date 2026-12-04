/- SPDX-License-Identifier: Apache-2.0
A route whose masks are the unions of its physical children is accepted
by the existing fixed-record checker on each corresponding record prefix.
-/
import W19MaskedOwnerTree
import W19ExactEmissions
namespace W19MaskedRouteReplay
open W19PredictedHeader W19MarkedCuts W19MaskedOwnerTree W19RecordedRoute W19GlobalTurns
  W19ExactChoices W19ExactRoute W19ExactInstruction W19ExactEmissions W19LateCursorStack

def entry (marked : Bool) (n : ℕ) : List ℕ := if marked then [n-1] else []

def word {d j} (p : Route d j) (b : Bool) (r : HeaderReader) : List ℕ :=
  match p with
  | .stay => []
  | .down t sib k => entry (r.reads b) (headerCount b (t::sib)) ++ word k b t

def Consistent {d j} (p : Route d j) (b : Bool) (r : HeaderReader) : Prop :=
  match p with
  | .stay => True
  | .down t sib k => ((0<headerCount b (t::sib)) ↔ r.reads b=true) ∧ Consistent k b t

theorem matchHead (past rest : List ℕ) (n : ℕ) : Matches (past++n::rest) past n=true := by
  apply decide_eq_true
  congr 1
  induction past with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.cons_append,List.length_cons,List.drop_succ_cons] using ih

theorem heardWord (past : List ℕ) (ok : Bool) (n : ℕ) : heard past ok n=past++entry ok n := by
  cases ok <;> simp [heard,entry]

theorem historyWord {d j} (p : Route d j) (b : Bool) (r : HeaderReader) (past : List ℕ) :
    history p b r past = past++word p b r := by
  induction p generalizing r past with
  | stay => simp [history,word]
  | down t sib p ih => simp [history,word,ih,heardWord,List.append_assoc]

theorem permits {d j} (p : Route d j) (b : Bool) (r : HeaderReader)
    (good : Consistent p b r) (past tail : List ℕ) :
    allowed p b (past ++ word p b r ++ tail) past r=true := by
  induction p generalizing r past with
  | stay => rfl
  | down t sib p ih =>
    obtain ⟨pos,rest⟩ := good
    simp only [allowed,Bool.and_eq_true_iff]
    constructor
    · cases mark : r.reads b with
      | false =>
        have z := Nat.eq_zero_of_not_pos (fun h => Bool.noConfusion ((pos.mp h).symm.trans mark))
        simpa [valid] using z
      | true =>
        simp only [valid,decide_eq_true (pos.mpr mark),Bool.true_and,word,mark,entry,if_true,
          List.append_assoc,List.cons_append]
        apply matchHead
    · rw [heardWord,word,← List.append_assoc past]
      exact ih t rest _

theorem throughRecord {d} (p : Route d 0) (r : HeaderReader) (ps : W19PrefixLive.Plans)
    (lp rp l a : List ℕ) (ok : ∀ b,Consistent p b r)
    (left : ∃ tail,lp=l++word p false r++tail) (right : ∃ tail,rp=a++word p true r++tail) :
    through p r ps l a lp rp=some ⟨lastTag p r,
      ⟨frames p ps,l++word p false r,a++word p true r⟩⟩ := by
  obtain ⟨lt,rfl⟩ := left
  obtain ⟨rt,rfl⟩ := right
  simp only [through,permits _ _ _ (ok false),permits _ _ _ (ok true),true_and,ite_true,historyWord]

/-- Invoke the genuine fresh command, retaining the checked output state
and its leaf mask. The two future suffixes can differ without restriction. -/
theorem fresh (t : HeaderReader) (sib : List HeaderReader) (p : Route 2 0)
    (lp rp : List ℕ) (ok : ∀ b,Consistent p b t)
    (left : ∃ tail,lp=[headerCount false (t::sib)]++word p false t++tail)
    (right : ∃ tail,rp=[headerCount true (t::sib)]++word p true t++tail) :
    fire none (.fresh t sib p) (lastTag p t) lp rp=some
      ⟨frames p [sib],[headerCount false (t::sib)]++word p false t,[headerCount true (t::sib)]++word p true t⟩ := by
  have rootMatched (b : Bool) (rec : List ℕ)
      (h : ∃ tail,rec=[headerCount b (t::sib)]++word p b t++tail) :
      Matches rec [] (headerCount b (t::sib))=true := by
    obtain ⟨tail,rfl⟩ := h
    exact matchHead [] (word p b t++tail) _
  have rootL := rootMatched false lp left
  have rootR := rootMatched true rp right
  change ((check (.fresh t sib p) lp rp).bind _) = _
  rw [show check (.fresh t sib p) lp rp = through p t [sib] [headerCount false (t::sib)] [headerCount true (t::sib)] lp rp by
    simp only [check,rootL,rootR,and_self,ite_true]]
  rw [throughRecord p t _ _ _ _ _ ok left right]
  simp

/-- Invoke the genuine later command. The caller supplies the position of
the next nonempty sibling in its physical stack; all deeper quotas follow
from the descendant-union condition and the original record prefix. -/
theorem again (from_ : Opened) (xs : Layers) (r : HeaderReader) (ps : W19PrefixLive.Plans)
    (lp rp : List ℕ) (found : seek 0 from_.plans = some (xs.length,r,ps))
    (ok : ∀ b,Consistent (ladder xs) b r)
    (left : ∃ tail,lp=from_.l++word (ladder xs) false r++tail)
    (right : ∃ tail,rp=from_.r++word (ladder xs) true r++tail) :
    fire (some from_) (.again xs) (lastTag (ladder xs) r) lp rp=some
      ⟨frames (ladder xs) ps,from_.l++word (ladder xs) false r,from_.r++word (ladder xs) true r⟩ := by
  change ((check (.again from_ xs) lp rp).bind _) = _
  rw [show check (.again from_ xs) lp rp = through (ladder xs) r ps from_.l from_.r lp rp by
    simp only [check,found,ite_true]]
  rw [throughRecord (ladder xs) r _ _ _ _ _ ok left right]
  simp
end W19MaskedRouteReplay
