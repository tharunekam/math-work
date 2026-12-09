prelude
import FiniteControlAction

namespace Rule30Control

def beyond : Nat → Input → Input
  | 0,x => x
  | n+1,x => beyond n (tail x)

theorem same_inputs : ∀ (w : Nat) (x y : Input), pack w x=pack w y →
    beyond w x=beyond w y → x=y
  | 0,_,_,_,h => h
  | w+1,x,y,h,hb => by
    have h0 : x 0=y 0 := congrArg Prod.snd h
    have ht : tail x=tail y := same_inputs w _ _ (congrArg Prod.fst h) hb
    funext j
    cases j with
    | zero => exact h0
    | succ j => exact congrFun ht j

theorem fixed_exterior : ∀ w (f : Input → Input), normal w f → ∀ x,
    beyond w (f x)=beyond w x
  | 0,_,h,_ => congrFun h _
  | w+1,_,h,x => by
    obtain ⟨lower,ms,hl,hm,rfl⟩ := h
    exact fixed_exterior w lower hl (tail x)

theorem action_faithful (w : Nat) (f g : Input → Input) (hf : normal w f) (hg : normal w g)
    (he : action w f=action w g) : f=g := by
  funext x
  have h := congrFun he (pack w x)
  rw [pack_action w f hf,pack_action w g hg] at h
  exact same_inputs w _ _ h ((fixed_exterior w f hf x).trans (fixed_exterior w g hg x).symm)

def back : List Gate → Input → Input
  | [],x => x
  | g::gs,x => back gs (lowerShear g.offset g.support x)

theorem cancels_forward : ∀ gs x, word gs (back gs x)=x
  | [],_ => rfl
  | g::gs,x => by
    change lowerShear g.offset g.support (word gs (back gs (lowerShear g.offset g.support x))) = x
    rw [cancels_forward,shear_involution]

theorem cancels_backward : ∀ gs x, back gs (word gs x)=x
  | [],_ => rfl
  | g::gs,x => by
    change back gs (lowerShear g.offset g.support (lowerShear g.offset g.support (word gs x))) = x
    rw [shear_involution,cancels_backward]

theorem inverse_word (gs : List Gate) : ∃ rs : List Gate, (∀ g, g ∈ rs → g ∈ gs) ∧
    word rs=back gs := by
  induction gs with
  | nil => exact ⟨[],⟨fun _ h => h,rfl⟩⟩
  | cons g gs ih =>
    obtain ⟨rs,hr,hf⟩ := ih
    refine ⟨rs++[g],?_,?_⟩
    · intro v hv
      have split : ∀ l : List Gate, v ∈ l++[g] → v ∈ l ∨ v=g := by
        intro l
        induction l with
        | nil =>
          intro h
          cases h with
          | head => exact Or.inr rfl
          | tail _ hh => cases hh
        | cons x xs ih =>
          intro h
          cases h with
          | head => exact Or.inl (.head _)
          | tail _ hh => exact (ih hh).imp (fun hz => .tail _ hz) id
      rcases split rs hv with h|h
      · exact .tail _ (hr _ h)
      · subst v
        exact .head _
    · funext x
      rw [word_append,hf]
      rfl

#print axioms action_faithful
#print axioms inverse_word
#print axioms cancels_forward
#print axioms cancels_backward

end Rule30Control
