prelude
import ControlGroupNormalForm
import IdleBlock

namespace Rule30Control

open Rule30Idle (Bits)

local infixl:65 " ⊻ " => Bool.xor

def pack : (w : Nat) → Input → Bits w
  | 0,_ => ()
  | w+1,x => (pack w (tail x),x 0)

def unpack : (w : Nat) → Bits w → Input
  | 0,_ => fun _ => false
  | w+1,(b,t) => prepend t (unpack w b)

theorem pack_unpack : ∀ w (b : Bits w), pack w (unpack w b)=b
  | 0,() => rfl
  | w+1,(b,t) => congrArg (fun z => (z,t)) (pack_unpack w b)

def action (w : Nat) (f : Input → Input) (b : Bits w) : Bits w :=
  pack w (f (unpack w b))

theorem value_local : ∀ (m : Support) (x y : Input),
    pack m.length x = pack m.length y → value m x = value m y
  | [],_,_,_ => rfl
  | b::m,x,y,h => by
    have h0 : x 0=y 0 := congrArg Prod.snd h
    have ht : pack m.length (tail x)=pack m.length (tail y) := congrArg Prod.fst h
    change (((!b) || x 0) && value m (tail x)) = (((!b) || y 0) && value m (tail y))
    rw [h0,value_local m _ _ ht]

theorem list_local (w : Nat) : ∀ ms, law w ms → ∀ x y,
    pack w x=pack w y → valueList ms x=valueList ms y
  | [],_,_,_,_ => rfl
  | m::ms,h,x,y,hp => by
    have hw := (h m (.head _)).1
    have hm := value_local m x y (hw ▸ hp)
    have ht := list_local w ms (fun _ hh => h _ (.tail _ hh)) x y hp
    change value m x ⊻ valueList ms x = value m y ⊻ valueList ms y
    rw [hm,ht]

theorem action_triangular : ∀ (w : Nat) (f : Input → Input), normal w f →
    Rule30Idle.triangular w (action w f)
  | 0,_,_ => True.intro
  | w+1,f,h => by
    obtain ⟨lower,ms,hl,_,he⟩ := h
    refine ⟨action w lower,fun b => valueList ms (unpack w b),action_triangular w lower hl,?_⟩
    subst f
    funext b
    obtain ⟨b,t⟩ := b
    rfl

theorem pack_action : ∀ (w : Nat) (f : Input → Input), normal w f → ∀ x,
    action w f (pack w x) = pack w (f x)
  | 0,_,_,_ => rfl
  | w+1,f,h,x => by
    obtain ⟨lower,ms,hl,hm,he⟩ := h
    subst f
    change (action w lower (pack w (tail x)),x 0 ⊻ valueList ms (unpack w (pack w (tail x)))) =
      (pack w (lower (tail x)),x 0 ⊻ valueList ms (tail x))
    rw [pack_action w lower hl,list_local w ms hm _ (tail x) (pack_unpack w _)]

theorem action_comp (w : Nat) (f g : Input → Input) (hf : normal w f) :
    action w (f ∘ g) = action w f ∘ action w g := by
  funext x
  exact (pack_action w f hf (g (unpack w x))).symm

theorem group_word_exponent (w : Nat) (gs : List Gate) (hl : All (Gate.valid w) gs)
    (x : Bits w) : Rule30Idle.iter (action w (word gs)) (2^w) x = x :=
  Rule30Idle.triangular_period w _ (action_triangular w _ (normal_of_word w gs hl)) x

#print axioms pack_action
#print axioms action_comp
#print axioms group_word_exponent

end Rule30Control
