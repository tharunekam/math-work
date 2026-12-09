prelude
import CharacterPairing
import PulsePropagation

namespace Rule30Pulse

open Rule30Character (coefficient Signal)
open Rule30ControlSpan (Vec impulse leader combine)
local infixl:65 " ⊻ " => Bool.xor

/-- Any finite mod-two linear functional killed by all length-T controls
vanishes on all vectors as soon as the two parity chains fit in T ticks. -/
theorem affine_physical_spanning (w T : Nat) (size : w≤2*T) (F : Vec → Bool)
    (linear : ∀ x y : Vec, F (fun j => x j ⊻ y j)=F x ⊻ F y)
    (locality : ∀ x y : Vec, (∀ j, j<w → x j=y j) → F x=F y)
    (constant : Bool) (vanish : ∀ p q : Signal, F (coefficient p q T)=constant) : ∀ v, F v=false := by
  have z : F (fun _ => false)=false := by
    have h := linear (fun _ => false) (fun _ => false)
    change F (fun _ => false) = (F (fun _ => false) ⊻ F (fun _ => false)) at h
    cases he : F (fun _ => false) <;> simp_all
  have hp : ∀ k, k<T → ∀ odd : Bool, F (impulse (if odd then 1 else 0) k)=false := by
    intro k hk odd
    let s := T-(k+1)
    have eq : (s+1)+k=T := by dsimp [s]; omega
    have h := propagated_pulse s k odd
    rw [eq] at h
    rw [←h]
    change F (fun j => coefficient (pulseP s) (pulseQ s odd) T j ⊻ coefficient baseP baseQ T j) = false
    rw [linear,vanish,vanish]
    cases constant <;> rfl
  have hl : ∀ i, i<w → F (leader i)=false := by
    intro i hi
    have hk : i/2<T := by omega
    by_cases even : i%2=0
    · have eq : i=2*(i/2) := by omega
      conv => lhs; arg 1; rw [eq]
      rw [Rule30ControlSpan.even_leader]
      exact hp (i/2) hk false
    · have eq : i=2*(i/2)+1 := by omega
      conv => lhs; arg 1; rw [eq]
      rw [Rule30ControlSpan.odd_leader]
      exact hp (i/2) hk true
  have hc : ∀ ls : List Nat, (∀ i, i∈ls → i<w) → F (combine ls)=false := by
    intro ls
    induction ls with
    | nil => intro _; exact z
    | cons i ls ih =>
      intro h
      change F (fun j => leader i j ⊻ combine ls j)=false
      rw [linear,hl i (h i (.head _)),ih (fun j hj => h j (.tail _ hj))]
      rfl
  intro v
  obtain ⟨ls,hv,hr⟩ := Rule30ControlSpan.represent w v
  rw [←locality (combine ls) v (fun j hj => (hr j).trans (if_pos hj))]
  exact hc ls hv

#print axioms affine_physical_spanning

end Rule30Pulse
