prelude
import WordSubstitution

namespace Rule30Control

local infixl:65 " ⊻ " => Bool.xor

def descend : List Gate → List Gate
  | [] => []
  | ⟨0,_⟩::gs => descend gs
  | ⟨i+1,s⟩::gs => ⟨i,s⟩::descend gs

theorem descend_valid (w : Nat) : ∀ gs : List Gate, All (Gate.valid (w+1)) gs →
    All (Gate.valid w) (descend gs)
  | [], _ => by intro g hg; cases hg
  | ⟨0,_⟩::gs,h => descend_valid w gs (fun v hv => h _ (.tail _ hv))
  | ⟨i+1,s⟩::gs,h => by
    intro v hv
    cases hv with
    | head =>
      have g := h _ (.head _)
      exact ⟨by change i+1+s.length=w; have hh : i+1+1+s.length=w+1 := g.1; omega,g.2⟩
    | tail _ ht => exact descend_valid w gs (fun u hu => h _ (.tail _ hu)) v ht

def pullWord : List Gate → List Support → List Support
  | [], ms => ms
  | g::gs, ms => pullWord gs (pull g ms)

theorem pull_word_value (w : Nat) : ∀ gs, All (Gate.valid w) gs → ∀ ms, law w ms →
    ∀ x, valueList (pullWord gs ms) x = valueList ms (word gs x)
  | [],_,_,_,_ => rfl
  | g::gs,h,ms,hm,x => by
    have hv := h g (.head _)
    exact (pull_word_value w gs (fun _ hh => h _ (.tail _ hh)) _ (pull_legal w g hv ms hm) x).trans
      (pull_value w g hv ms hm (word gs x))

theorem pull_word_law (w : Nat) : ∀ gs, All (Gate.valid w) gs → ∀ ms, law w ms → law w (pullWord gs ms)
  | [],_,_,hm => hm
  | g::gs,h,ms,hm => pull_word_law w gs (fun _ hh => h _ (.tail _ hh)) _ (pull_legal w g (h g (.head _)) ms hm)

def topTerms : List Gate → List Support
  | [] => []
  | ⟨0,m⟩::gs => topTerms gs ++ pullWord (descend gs) [m]
  | ⟨_+1,_⟩::gs => topTerms gs

private theorem singletonLaw (w : Nat) (m : Support) (h : m.length=w ∧ legal m) : law w [m] := by
  intro z hz
  cases hz with
  | head => exact h
  | tail _ hh => cases hh

private theorem appendLaw (w : Nat) : ∀ l r, law w l → law w r → law w (l++r)
  | [],_,_,h => h
  | x::xs,r,hl,hr => by
    intro z hz
    cases hz with
    | head => exact hl _ (.head _)
    | tail _ ht => exact appendLaw w xs r (fun v hv => hl _ (.tail _ hv)) hr z ht

private theorem rootLaw {w : Nat} {m : Support} (h : Gate.valid (w+1) ⟨0,m⟩) :
    law w [m] := singletonLaw w m ⟨by have hh : 0+1+m.length=w+1 := h.1; omega,h.2⟩

theorem top_legal (w : Nat) : ∀ gs, All (Gate.valid (w+1)) gs → law w (topTerms gs)
  | [],_ => by intro z hz; cases hz
  | ⟨0,m⟩::gs,h => by
    have ht : All (Gate.valid (w+1)) gs := fun v hv => h _ (.tail _ hv)
    exact appendLaw w _ _ (top_legal w gs ht)
      (pull_word_law w _ (descend_valid w gs ht) _ (rootLaw (h _ (.head _))))
  | ⟨_+1,_⟩::gs,h => top_legal w gs (fun v hv => h _ (.tail _ hv))

private theorem combine3 (a b c : Bool) : (a ⊻ b) ⊻ c = a ⊻ (b ⊻ (c ⊻ false)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem split_word (w : Nat) : ∀ gs, All (Gate.valid (w+1)) gs → ∀ x,
    word gs x = prepend (x 0 ⊻ valueList (topTerms gs) (tail x)) (word (descend gs) (tail x))
  | [],_,x => by
    change x = prepend (x 0 ⊻ false) (tail x)
    have h : x 0 ⊻ false=x 0 := by cases x 0 <;> rfl
    rw [h]
    funext i; cases i <;> rfl
  | ⟨0,m⟩::gs,h,x => by
    have ht : All (Gate.valid (w+1)) gs := fun v hv => h _ (.tail _ hv)
    change lowerShear 0 m (word gs x) = prepend (x 0 ⊻ valueList (topTerms gs ++ _) (tail x)) _
    rw [split_word w gs ht x,list_append,pull_word_value w _ (descend_valid w gs ht) _ (rootLaw (h _ (.head _)))]
    exact congrArg (fun b => prepend b (word (descend gs) (tail x))) (combine3 _ _ _)
  | ⟨i+1,s⟩::gs,h,x => by
    change lowerShear (i+1) s (word gs x) = _
    rw [split_word w gs (fun v hv => h _ (.tail _ hv)) x]
    rfl

theorem normal_of_word : ∀ w gs, All (Gate.valid w) gs → normal w (word gs)
  | 0,[],_ => rfl
  | 0,g::gs,h => by
    have hh := (h g (.head gs)).1
    omega
  | w+1,gs,h =>
    ⟨word (descend gs),topTerms gs,normal_of_word w _ (descend_valid w gs h),
      top_legal w gs h,funext (split_word w gs h)⟩

theorem normal_iff_physical_gates (w : Nat) (f : Input → Input) :
    normal w f ↔ ∃ gs : List Gate, All (Gate.valid w) gs ∧ word gs=f := by
  constructor
  · exact represents_legal_normal w f
  · rintro ⟨gs,h,rfl⟩
    exact normal_of_word w gs h

#print axioms split_word
#print axioms normal_of_word
#print axioms normal_iff_physical_gates

end Rule30Control
