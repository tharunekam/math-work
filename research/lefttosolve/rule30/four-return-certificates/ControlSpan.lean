prelude
import Init.Omega

namespace Rule30ControlSpan

abbrev Vec := Nat → Bool

def atom (i : Nat) : Vec := fun j => decide (i=j)

def advance (v : Vec) : Vec
  | 0 => v 0
  | 1 => v 1
  | j+2 => v (j+2) ^^ v j

def impulse (site : Nat) : Nat → Vec
  | 0 => atom site
  | n+1 => advance (impulse site n)

def leader : Nat → Vec
  | 0 => atom 0
  | 1 => atom 1
  | j+2 => advance (leader j)

theorem even_leader : ∀ t, leader (2*t) = impulse 0 t
  | 0 => rfl
  | t+1 => by
    rw [show 2*(t+1)=2*t+2 by omega]
    exact congrArg advance (even_leader t)

theorem odd_leader : ∀ t, leader (2*t+1) = impulse 1 t
  | 0 => rfl
  | t+1 => by
    rw [show 2*(t+1)+1=(2*t+1)+2 by omega]
    exact congrArg advance (odd_leader t)

theorem vanishes_above : ∀ i j, i < j → leader i j = false
  | 0, j, h => by simp [leader,atom,show 0≠j by omega]
  | 1, j, h => by simp [leader,atom,show 1≠j by omega]
  | i+2, 0, h => False.elim (by omega)
  | i+2, 1, h => False.elim (by omega)
  | i+2, j+2, h => by
    change (leader i (j+2) ^^ leader i j) = false
    rw [vanishes_above i (j+2) (by omega), vanishes_above i j (by omega)] <;> rfl

theorem diagonal_true : ∀ j, leader j j = true
  | 0 => rfl
  | 1 => rfl
  | j+2 => by
    change (leader j (j+2) ^^ leader j j) = true
    rw [vanishes_above j (j+2) (by omega),diagonal_true j] <;> rfl

def combine : List Nat → Vec
  | [] => fun _ => false
  | i::is => fun j => leader i j ^^ combine is j

private theorem cancel (a b : Bool) : (a ^^ (b ^^ a)) = b := by
  cases a <;> cases b <;> rfl

/-- The two physical input responses span every finite list of target characters. -/
theorem represent (w : Nat) : ∀ target : Vec, ∃ is : List Nat,
    (∀ i, i ∈ is → i < w) ∧ ∀ j, combine is j = (if j < w then target j else false) := by
  induction w with
  | zero =>
    intro target
    refine ⟨[], ?_, ?_⟩
    · intro _ h
      cases h
    · intro j
      simp [combine]
  | succ w ih =>
    intro target
    cases h : target w with
    | false =>
      obtain ⟨is, hi, hv⟩ := ih target
      refine ⟨is, ?_, ?_⟩
      · intro i hm
        exact Nat.lt_succ_of_lt (hi i hm)
      · intro j
        rw [hv]
        by_cases hj : j<w
        · simp [hj,show j<w+1 by omega]
        · by_cases eq : j=w
          · subst j
            simp [h]
          · simp [hj,show ¬j<w+1 by omega]
    | true =>
      let adjusted : Vec := fun j => target j ^^ leader w j
      obtain ⟨is, hi, hv⟩ := ih adjusted
      refine ⟨w::is, ?_, ?_⟩
      · intro i hm
        cases hm with
        | head => omega
        | tail _ hm => exact Nat.lt_succ_of_lt (hi i hm)
      · intro j
        change (leader w j ^^ combine is j) = _
        rw [hv]
        by_cases hj : j<w
        · simp only [if_pos hj,if_pos (show j<w+1 by omega),adjusted]
          exact cancel _ _
        · by_cases eq : j=w
          · subst j
            simp [h,diagonal_true]
          · have gt : w<j := by omega
            simp [hj,show ¬j<w+1 by omega,vanishes_above w j gt]

#print axioms even_leader
#print axioms odd_leader
#print axioms diagonal_true
#print axioms represent

end Rule30ControlSpan
