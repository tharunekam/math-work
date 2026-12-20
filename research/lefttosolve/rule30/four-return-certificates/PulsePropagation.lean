prelude
import ControlCharacter
import ControlSpan

namespace Rule30Pulse

open Rule30Character
open Rule30ControlSpan

local infixl:65 " ⊻ " => Bool.xor

abbrev delta (p q p' q' : Signal) (n : Nat) : Vec :=
  fun j => coefficient p q n j ⊻ coefficient p' q' n j

private theorem cancel (a b x : Bool) : (a ⊻ x) ⊻ (b ⊻ x) = a ⊻ b := by
  cases a <;> cases b <;> cases x <;> rfl

private theorem crossed (a b c d : Bool) : (a ⊻ c) ⊻ (b ⊻ d) = (a ⊻ b) ⊻ (c ⊻ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem negcrossed (a b c d : Bool) : (a ⊻ !c) ⊻ (b ⊻ !d) = (a ⊻ b) ⊻ (c ⊻ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem equal_control (p q p' q' : Signal) (n : Nat)
    (hp : p n = p' n) (hq : q n = q' n) :
    delta p q p' q' (n+1) = advance (delta p q p' q' n) := by
  funext j
  match j with
  | 0 =>
    change coefficient p q (n+1) 0 ⊻ coefficient p' q' (n+1) 0 = _
    rw [root_step, root_step, hp, hq]
    exact cancel _ _ _
  | 1 =>
    change coefficient p q (n+1) 1 ⊻ coefficient p' q' (n+1) 1 = _
    rw [second_step, second_step, hq]
    exact cancel _ _ _
  | 2 =>
    change coefficient p q (n+1) 2 ⊻ coefficient p' q' (n+1) 2 = _
    rw [third_step, third_step]
    exact negcrossed _ _ _ _
  | j+3 =>
    change coefficient p q (n+1) (j+3) ⊻ coefficient p' q' (n+1) (j+3) = _
    rw [higher_step, higher_step]
    exact crossed _ _ _ _

def pulseP (s : Nat) : Signal := fun n => decide (s ≠ n)
def pulseQ (s : Nat) (odd : Bool) : Signal := fun n => decide (s = n) && odd
abbrev baseP : Signal := fun _ => true
abbrev baseQ : Signal := fun _ => false

private theorem past (s : Nat) (odd : Bool) (n : Nat) (hn : n ≤ s) :
    ∀ j, coefficient (pulseP s) (pulseQ s odd) n j = coefficient baseP baseQ n j := by
  induction n with
  | zero =>
    intro j
    rw [initial,initial]
  | succ n ih =>
    have h : s ≠ n := by omega
    have prev := ih (by omega)
    intro j
    match j with
    | 0 =>
      rw [root_step,root_step,prev,show pulseP s n=true from decide_eq_true h,
        show pulseQ s odd n=false by simp [pulseQ,h]]
    | 1 => simp only [second_step, prev, pulseQ, h, decide_false]; rfl
    | 2 => simp only [third_step,prev]
    | j+3 => simp only [higher_step,prev]

theorem one_pulse (s : Nat) (odd : Bool) :
    delta (pulseP s) (pulseQ s odd) baseP baseQ (s+1) = atom (if odd then 1 else 0) := by
  have prev := past s odd s (Nat.le_refl s)
  funext j
  match j with
  | 0 =>
    simp only [delta,root_step,prev,pulseP,pulseQ,baseP,baseQ,atom]
    cases odd <;> cases coefficient (fun _ => true) (fun _ => false) s 0 <;> simp
  | 1 =>
    simp only [delta,second_step,prev,pulseQ,baseQ,atom]
    cases odd <;> cases coefficient baseP (fun _ => false) s 1 <;> simp
  | 2 =>
    simp only [delta,third_step,prev]
    cases odd <;> simp [atom] <;> omega
  | j+3 =>
    simp only [delta,higher_step,prev]
    cases odd <;> simp [atom] <;> omega

theorem propagated_pulse (s k : Nat) (odd : Bool) :
    delta (pulseP s) (pulseQ s odd) baseP baseQ ((s+1)+k) =
      impulse (if odd then 1 else 0) k := by
  induction k with
  | zero => exact one_pulse s odd
  | succ k ih =>
    have h : s ≠ s+1+k := by omega
    change delta _ _ _ _ ((s+1+k)+1) = advance _
    rw [equal_control (n:=s+1+k) (hp:=by simp [pulseP,baseP,h])
           (hq:=by simp [pulseQ,baseQ,h]), ih]

#print axioms equal_control
#print axioms one_pulse
#print axioms propagated_pulse

end Rule30Pulse
