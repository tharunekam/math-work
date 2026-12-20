prelude
import DrivenMapNormal
import WordCharacterCoordinates

namespace Rule30PhysicalMask

open Rule30Control (Support Input Gate All word alternating readANF valueList
  topTerms signature coordinate descend prepend tail)
open Rule30Character (Row Signal trajectory coefficient)

private theorem alt_physical : ∀ (w : Nat) (f : Row → Bool),
    physicalD (alternating true w) f = Rule30Character.alt w f
  | 0,_ => rfl
  | 1,_ => rfl
  | w+2,f => by
    have ll : (alternating false (w+1)).length=w+1 := by
      have length : ∀ (b : Bool) (k : Nat), (alternating b k).length=k := by
        intro b k
        induction k generalizing b with
        | zero => rfl
        | succ k ih => exact congrArg (·+1) (ih (!b))
      exact length _ _
    change physicalD (alternating true w) (Rule30Character.diff (alternating false (w+1)).length f) = _
    rw [ll,alt_physical]
    rfl

private theorem alt_len (w : Nat) (b : Bool) : (alternating b w).length=w := by
  induction w generalizing b with
  | zero => rfl
  | succ w ih => exact congrArg (·+1) (ih (!b))

theorem measured_coefficient (p q : Signal) (n w : Nat) :
    readANF (alternating true w) (fun x => trajectory p q (graft w (fun _ => false) x) n w) =
      coefficient p q n w := by
  have h := measured_partial (alternating true w) (fun a => trajectory p q a n w) (fun _ => false)
  rw [alt_len,alt_physical] at h
  have eq : graft w (fun _ => false) (fun _ => false) = Rule30Character.zero := by
    funext i; simp [graft,Rule30Character.zero]
  rw [eq] at h
  exact h

private theorem sig_descend (i : Nat) : ∀ gs : List Gate,
    signature (coordinate i) (descend gs) = signature (coordinate (i+1)) gs
  | [] => rfl
  | ⟨0,m⟩::gs => by
    change signature (coordinate i) (descend gs) = false.xor (signature (coordinate (i+1)) gs)
    rw [sig_descend i gs]
    cases signature (coordinate (i+1)) gs <;> rfl
  | ⟨j+1,m⟩::gs => congrArg (fun b => (coordinate i ⟨j,m⟩).xor b) (sig_descend i gs)

theorem driven_word_coordinates (p q : Signal) (n : Nat) :
    ∀ w gs, All (Gate.valid w) gs → word gs=drivenMap p q n w → ∀ i, i<w →
    signature (coordinate i) gs = coefficient p q n (w-(i+1))
  | 0,_,_,_,i,h => by omega
  | w+1,gs,hv,he,0,_ => by
    have eq : valueList (topTerms gs) =
        (fun x => trajectory p q (graft w (fun _ => false) x) n w) := by
      funext x
      have h := congrArg (fun f : Input → Input => f (prepend false x) 0) he
      change word gs (prepend false x) 0 = drivenMap p q n (w+1) (prepend false x) 0 at h
      rw [Rule30Control.split_word w gs hv] at h
      change false.xor (valueList (topTerms gs) x) =
        trajectory p q (graft (w+1) (fun _ => false) (prepend false x)) n w at h
      rw [top_split] at h
      have hx : tail (prepend false x)=x := by funext i; rfl
      rw [hx] at h
      simpa only [prepend,Bool.false_xor] using h
    rw [←Rule30Control.read_word_root w gs hv,eq,measured_coefficient]
    simp
  | w+1,gs,hv,he,i+1,hi => by
    have eq : word (descend gs)=drivenMap p q n w := by
      funext x
      have h := congrArg (fun f : Input → Input => tail (f (prepend false x))) he
      change tail (word gs (prepend false x)) = tail (drivenMap p q n (w+1) (prepend false x)) at h
      rw [Rule30Control.split_word w gs hv] at h
      exact h
    rw [←sig_descend]
    have h := driven_word_coordinates p q n w (descend gs) (Rule30Control.descend_valid w gs hv)
      eq i (by omega)
    exact h.trans (congrArg (coefficient p q n) (by omega))

#print axioms measured_coefficient
#print axioms driven_word_coordinates

end Rule30PhysicalMask
