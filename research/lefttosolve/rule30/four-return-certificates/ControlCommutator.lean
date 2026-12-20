prelude
import ControlShearSemantics

namespace Rule30Control

local infixl:65 " ⊻ " => Bool.xor

private theorem prepend_eta (a : Input) : prepend (a 0) (tail a) = a := by
  funext j
  cases j <;> rfl

private theorem twice_bit (a x : Bool) : (a ⊻ x) ⊻ x = a := by
  cases a <;> cases x <;> rfl

private theorem pair_bit (a x y : Bool) : (a ⊻ x) ⊻ y = a ⊻ (x ⊻ y) := by
  cases a <;> cases x <;> cases y <;> rfl

theorem shear_involution : ∀ (i : Nat) (s : Support) (a : Input),
    lowerShear i s (lowerShear i s a) = a
  | 0, s, a => by
    change prepend ((a 0 ⊻ value s (tail a)) ⊻ value s (tail a)) (tail a) = a
    rw [twice_bit,prepend_eta]
  | i+1, s, a => by
    change prepend (a 0) (lowerShear i s (lowerShear i s (tail a))) = a
    rw [shear_involution i s (tail a),prepend_eta]

/-- Every nonalternating legal shear is the commutator of two individual
legal shears. All four factors act on the original physical input. -/
theorem commutator_at (u m s : Support) (i : Nat)
    (difference : ∀ a, value m (lowerShear i s a) ⊻ value m a = value u a) :
    ∀ (b : Nat) (a : Input),
      lowerShear b m (lowerShear (b+i+1) s (lowerShear b m
        (lowerShear (b+i+1) s a))) = lowerShear b u a := by
  intro b
  induction b with
  | zero =>
    intro a
    simp only [Nat.zero_add]
    change prepend (((a 0) ⊻ value m (lowerShear i s (tail a))) ⊻
        value m (lowerShear i s (lowerShear i s (tail a))))
      (lowerShear i s (lowerShear i s (tail a))) =
      prepend (a 0 ⊻ value u (tail a)) (tail a)
    rw [shear_involution, pair_bit,difference]
  | succ b ih =>
    intro a
    rw [show b+1+i+1=(b+i+1)+1 by omega]
    exact congrArg (prepend (a 0)) (ih (tail a))

structure Gate where
  offset : Nat
  support : Support

def Gate.valid (width : Nat) (g : Gate) : Prop :=
  g.offset + 1 + g.support.length = width ∧ legal g.support

def word : List Gate → Input → Input
  | [], a => a
  | g::gs, a => lowerShear g.offset g.support (word gs a)

def signature (charge : Gate → Bool) : List Gate → Bool
  | [] => false
  | g::gs => charge g ⊻ signature charge gs

/-- A parity assignment on elementary gates defines a character when it
has the same value on any two physical realizations of the same map. -/
def respects (width : Nat) (charge : Gate → Bool) : Prop :=
  ∀ l r : List Gate, (∀ g, g ∈ l → Gate.valid width g) →
    (∀ g, g ∈ r → Gate.valid width g) → word l = word r →
      signature charge l = signature charge r

theorem vanishing_charge (width : Nat) (charge : Gate → Bool) (h : respects width charge)
    (g : Gate) (hg : Gate.valid width g)
    (hne : g.support ≠ alternating true g.support.length) : charge g = false := by
  obtain ⟨m,hl,hc⟩ := all_others_changed g.support hg.2 hne
  obtain ⟨i,s,hlen,hs,hd⟩ := realizes_change m g.support hc
  have hw := change_length m g.support hc
  let a : Gate := ⟨g.offset,m⟩
  let b : Gate := ⟨g.offset+i+1,s⟩
  have ga : Gate.valid width a := ⟨by change g.offset+1+m.length=width; rw [hw,hg.1],hl⟩
  have gb : Gate.valid width b := ⟨by
    change g.offset+i+1+1+s.length=width
    have := hg.1
    omega,hs⟩
  have iden : word [a,b,a,b] = word [g] :=
    funext fun x => commutator_at _ _ _ _ hd _ x
  have lv : ∀ z, z ∈ [a,b,a,b] → Gate.valid width z := by
    intro z hz
    cases hz with
    | head => exact ga
    | tail _ h1 => cases h1 with
      | head => exact gb
      | tail _ h2 => cases h2 with
        | head => exact ga
        | tail _ h3 => cases h3 with
          | head => exact gb
          | tail _ h4 => cases h4
  have rv : ∀ z, z ∈ [g] → Gate.valid width z := by
    intro z hz
    cases hz with
    | head => exact hg
    | tail _ hh => cases hh
  have cnt := h [a,b,a,b] [g] lv rv iden
  change (charge a ⊻ (charge b ⊻ (charge a ⊻ (charge b ⊻ false)))) = charge g ⊻ false at cnt
  cases ha : charge a <;> cases hb : charge b <;> cases hc' : charge g <;> simp_all

theorem character_determined (width : Nat) (χ ψ : Gate → Bool)
    (hc : respects width χ) (hd : respects width ψ)
    (halternating : ∀ g, Gate.valid width g → g.support = alternating true g.support.length →
      χ g = ψ g) (g : Gate) (hg : Gate.valid width g) : χ g = ψ g := by
  by_cases eq : g.support = alternating true g.support.length
  · exact halternating g hg eq
  · exact (vanishing_charge width χ hc g hg eq).trans (vanishing_charge width ψ hd g hg eq).symm

#print axioms shear_involution
#print axioms commutator_at
#print axioms vanishing_charge
#print axioms character_determined

end Rule30Control
