import Init
import Init.Omega

namespace Rule30Character

abbrev Row := Nat → Bool
abbrev Signal := Nat → Bool
abbrev Observable := Row → Bool

def trajectory (p q : Signal) (a : Row) : Nat → Row
  | 0 => a
  | n+1 => fun j => match j with
    | 0 => trajectory p q a n 0 ^^ (p n || q n)
    | 1 => trajectory p q a n 1 ^^ (q n || trajectory p q a n 0)
    | i+2 => trajectory p q a n (i+2) ^^
        (trajectory p q a n i || trajectory p q a n (i+1))

def flip (i : Nat) (a : Row) : Row := fun j => if j=i then !(a j) else a j

def diff (i : Nat) (f : Observable) : Observable := fun a => f a ^^ f (flip i a)

/-- Evaluate the derivative at alternating initial sites below the target. -/
def alt : Nat → Observable → Observable
  | 0, f => f
  | 1, f => diff 0 f
  | j+2, f => alt j (diff (j+1) f)

def zero : Row := fun _ => false

def coefficient (p q : Signal) (n j : Nat) : Bool :=
  alt j (fun a => trajectory p q a n j) zero

private theorem regroup (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem complement_pair (a b : Bool) : ((!a) ^^ (!b)) = (a ^^ b) := by
  cases a <;> cases b <;> rfl

private theorem negate_forcing (a v : Bool) : ((!a) ^^ v) = !(a ^^ v) := by
  cases a <;> cases v <;> rfl

private theorem forcing_pair (a b c d : Bool) :
    (a ^^ (c || d)) ^^ (b ^^ (c || !d)) = (a ^^ b) ^^ (!c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem west_fixed (p q : Signal) (i : Nat) (a : Row) (n : Nat) :
    ∀ j, j<i → trajectory p q (flip i a) n j = trajectory p q a n j := by
  induction n with
  | zero =>
    intro j h
    simp [trajectory,flip,show j≠i by omega]
  | succ n ih =>
    intro j h
    cases j with
    | zero =>
      change trajectory p q (flip i a) n 0 ^^ _ = trajectory p q a n 0 ^^ _
      rw [ih 0 h]
    | succ j =>
      cases j with
      | zero =>
        change trajectory p q (flip i a) n 1 ^^ (q n || trajectory p q (flip i a) n 0) =
          trajectory p q a n 1 ^^ (q n || trajectory p q a n 0)
        rw [ih 1 h, ih 0 (by omega)]
      | succ j =>
        change trajectory p q (flip i a) n (j+2) ^^
            (trajectory p q (flip i a) n j || trajectory p q (flip i a) n (j+1)) =
          trajectory p q a n (j+2) ^^ (trajectory p q a n j || trajectory p q a n (j+1))
        rw [ih (j+2) h, ih j (by omega), ih (j+1) (by omega)]

private theorem own_bit (p q : Signal) (i : Nat) (a : Row) (n : Nat) :
    trajectory p q (flip i a) n i = !(trajectory p q a n i) := by
  induction n with
  | zero => simp [trajectory,flip]
  | succ n ih =>
    cases i with
    | zero =>
      change trajectory p q (flip 0 a) n 0 ^^ (p n || q n) =
        !(trajectory p q a n 0 ^^ (p n || q n))
      rw [ih]
      exact negate_forcing _ _
    | succ i =>
      cases i with
      | zero =>
        change trajectory p q (flip 1 a) n 1 ^^ (q n || trajectory p q (flip 1 a) n 0) =
          !(trajectory p q a n 1 ^^ (q n || trajectory p q a n 0))
        rw [ih, west_fixed p q 1 a n 0 (by omega)]
        exact negate_forcing _ _
      | succ i =>
        change trajectory p q (flip (i+2) a) n (i+2) ^^
            (trajectory p q (flip (i+2) a) n i || trajectory p q (flip (i+2) a) n (i+1)) =
          !(trajectory p q a n (i+2) ^^ (trajectory p q a n i || trajectory p q a n (i+1)))
        rw [ih, west_fixed p q (i+2) a n i (by omega), west_fixed p q (i+2) a n (i+1) (by omega)]
        exact negate_forcing _ _

private theorem alt_xor : ∀ (j : Nat) (f g : Observable) (a : Row),
    alt j (fun x => f x ^^ g x) a = alt j f a ^^ alt j g a
  | 0, _, _, _ => rfl
  | 1, _, _, _ => regroup _ _ _ _
  | j+2, f, g, a => by
    have eq : diff (j+1) (fun x => f x ^^ g x) =
        (fun x => diff (j+1) f x ^^ diff (j+1) g x) := by
      funext x
      exact regroup _ _ _ _
    change alt j (diff (j+1) (fun x => f x ^^ g x)) a = _
    rw [eq]
    exact alt_xor j _ _ a

private theorem alt_not : ∀ (j : Nat) (f : Observable) (a : Row),
    alt (j+1) (fun x => !(f x)) a = alt (j+1) f a
  | 0, _, _ => complement_pair _ _
  | j+1, f, a => by
    have eq : diff (j+1) (fun x => !(f x)) = diff (j+1) f := by
      funext x
      exact complement_pair _ _
    exact congrArg (fun g => alt j g a) eq

private theorem increment (p q : Signal) (n j : Nat) :
    diff (j+1) (fun a => trajectory p q a (n+1) (j+2)) =
      fun a => diff (j+1) (fun b => trajectory p q b n (j+2)) a ^^ !(trajectory p q a n j) := by
  funext a
  change (trajectory p q a n (j+2) ^^ (trajectory p q a n j || trajectory p q a n (j+1))) ^^
      (trajectory p q (flip (j+1) a) n (j+2) ^^
        (trajectory p q (flip (j+1) a) n j || trajectory p q (flip (j+1) a) n (j+1))) =
      (trajectory p q a n (j+2) ^^ trajectory p q (flip (j+1) a) n (j+2)) ^^ !(trajectory p q a n j)
  rw [west_fixed p q (j+1) a n j (by omega), own_bit]
  exact forcing_pair _ _ _ _

private theorem coefficient_step (p q : Signal) (n j : Nat) :
    coefficient p q (n+1) (j+2) =
      coefficient p q n (j+2) ^^ alt j (fun a => !(trajectory p q a n j)) zero := by
  change alt j (diff (j+1) (fun a => trajectory p q a (n+1) (j+2))) zero = _
  rw [increment,alt_xor] <;> rfl

theorem root_step (p q : Signal) (n : Nat) :
    coefficient p q (n+1) 0 = coefficient p q n 0 ^^ (p n || q n) := rfl

theorem second_step (p q : Signal) (n : Nat) :
    coefficient p q (n+1) 1 = coefficient p q n 1 ^^ !(q n) := by
  change (trajectory p q zero n 1 ^^ (q n || trajectory p q zero n 0)) ^^
      (trajectory p q (flip 0 zero) n 1 ^^ (q n || trajectory p q (flip 0 zero) n 0)) =
      (trajectory p q zero n 1 ^^ trajectory p q (flip 0 zero) n 1) ^^ !(q n)
  rw [own_bit]
  exact forcing_pair _ _ _ _

theorem third_step (p q : Signal) (n : Nat) :
    coefficient p q (n+1) 2 = coefficient p q n 2 ^^ !(coefficient p q n 0) :=
  coefficient_step p q n 0

theorem higher_step (p q : Signal) (n j : Nat) :
    coefficient p q (n+1) (j+3) = coefficient p q n (j+3) ^^ coefficient p q n (j+1) := by
  rw [coefficient_step p q n (j+1), alt_not] <;> rfl

private theorem alt_false : ∀ (j : Nat) (a : Row), alt j (fun _ => false) a = false
  | 0, _ => rfl
  | 1, _ => rfl
  | j+2, a => alt_false j a

theorem initial (p q : Signal) : ∀ j, coefficient p q 0 j = false
  | 0 => rfl
  | 1 => rfl
  | j+2 => by
    have eq : diff (j+1) (fun a : Row => a (j+2)) = (fun _ => false) := by
      funext a
      simp only [diff,flip,if_neg (show j+2≠j+1 by omega)]
      cases a (j+2) <;> rfl
    change alt j (diff (j+1) (fun a : Row => a (j+2))) zero = false
    rw [eq]
    exact alt_false j zero

#print axioms initial
#print axioms root_step
#print axioms second_step
#print axioms third_step
#print axioms higher_step

end Rule30Character
