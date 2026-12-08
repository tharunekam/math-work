prelude
import ControlGroupNormalForm

namespace Rule30Control

local infixl:65 " ⊻ " => Bool.xor

def tag (g : Gate) : Bool := decide (g.support=alternating true g.support.length)

def coordinate : Nat → Gate → Bool
  | 0,⟨0,s⟩ => tag ⟨0,s⟩
  | 0,⟨_+1,_⟩ => false
  | _+1,⟨0,_⟩ => false
  | i+1,⟨j+1,s⟩ => coordinate i ⟨j,s⟩

private theorem alt_length (b : Bool) (n : Nat) : (alternating b n).length=n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact congrArg (·+1) (ih (!b))

private theorem root_single (w : Nat) (m : Support) (h : Gate.valid (w+1) ⟨0,m⟩) :
    law w [m] := by
  have hh : 0+1+m.length=w+1 := h.1
  intro z hz
  cases hz with
  | head => exact ⟨by omega,h.2⟩
  | tail _ hx => cases hx

private theorem read_one (w : Nat) (m : Support) (hw : m.length=w) :
    readANF (alternating true w) (valueList [m]) = tag ⟨0,m⟩ := by
  have one : valueList [m] = value m := by
    funext x
    change value m x ⊻ false = value m x
    cases value m x <;> rfl
  rw [one,read_monomial _ _ ((alt_length true w).trans hw.symm)]
  unfold tag
  simp only [hw]
  by_cases h : m=alternating true w
  · simp [h]
  · simp [h,Ne.symm h]

theorem read_word_root (w : Nat) : ∀ gs, All (Gate.valid (w+1)) gs →
    readANF (alternating true w) (valueList (topTerms gs)) = signature (coordinate 0) gs
  | [],_ => read_zero _
  | ⟨i+1,s⟩::gs,h => by
    change readANF _ (valueList (topTerms gs)) = false ⊻ signature (coordinate 0) gs
    rw [read_word_root w gs (fun v hv => h _ (.tail _ hv))]
    cases signature (coordinate 0) gs <;> rfl
  | ⟨0,m⟩::gs,h => by
    have ht : All (Gate.valid (w+1)) gs := fun v hv => h _ (.tail _ hv)
    have dv := descend_valid w gs ht
    have hl : law w [m] := root_single w m (h _ (.head _))
    have hm := (hl m (.head _)).1
    have app : valueList (topTerms gs ++ pullWord (descend gs) [m]) =
       fun x => valueList (topTerms gs) x ⊻ valueList [m] (word (descend gs) x) := by
      funext x
      rw [list_append,pull_word_value w _ dv _ hl]
    change readANF _ (valueList (topTerms gs ++ pullWord (descend gs) [m])) =
      tag ⟨0,m⟩ ⊻ signature (coordinate 0) gs
    rw [app,read_add,read_word_root w gs ht,invariant_word w _ dv _ hl,read_one w m hm]
    cases signature (coordinate 0) gs <;> cases tag ⟨0,m⟩ <;> rfl

private theorem sig_desc (j : Nat) : ∀ gs, signature (coordinate j) (descend gs) =
    signature (coordinate (j+1)) gs
  | [] => rfl
  | ⟨0,m⟩::gs => by
    change signature (coordinate j) (descend gs) = false ⊻ signature (coordinate (j+1)) gs
    rw [sig_desc j gs]
    cases signature (coordinate (j+1)) gs <;> rfl
  | ⟨i+1,m⟩::gs => congrArg (fun b => coordinate j ⟨i,m⟩ ⊻ b) (sig_desc j gs)

theorem coordinate_respects : ∀ (w j : Nat), j<w → respects w (coordinate j)
  | 0,_,h => False.elim (by omega)
  | w+1,0,_ => by
    intro l r hl hr he
    have eq : valueList (topTerms l) = valueList (topTerms r) := by
      funext x
      have h := congrArg (fun f : Input → Input => f (prepend false x) 0) he
      change word l (prepend false x) 0 = word r (prepend false x) 0 at h
      rw [split_word w l hl,split_word w r hr] at h
      change false ⊻ valueList (topTerms l) x = false ⊻ valueList (topTerms r) x at h
      simpa using h
    rw [←read_word_root w l hl,←read_word_root w r hr,eq]
  | w+1,j+1,h => by
    intro l r hl hr he
    have eq : word (descend l) = word (descend r) := by
      funext x
      have h := congrArg (fun f : Input → Input => tail (f (prepend false x))) he
      change tail (word l (prepend false x)) = tail (word r (prepend false x)) at h
      rw [split_word w l hl,split_word w r hr] at h
      exact h
    rw [←sig_desc j l,←sig_desc j r]
    exact coordinate_respects w j (by omega) _ _ (descend_valid w l hl) (descend_valid w r hr) eq

#print axioms read_word_root
#print axioms coordinate_respects

end Rule30Control
