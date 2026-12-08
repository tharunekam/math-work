import Init
import Init.Omega

namespace Rule30Pascal

abbrev Row := Int → Bool
abbrev Observable := Row → Bool

def orbit (a : Row) : Nat → Row
  | 0 => a
  | n+1 => fun j => orbit a n j ^^ (orbit a n (j-2) || orbit a n (j-1))

def flip (i : Int) (a : Row) : Row := fun j => if j=i then !(a j) else a j

def derivative (i : Int) (f : Observable) : Observable :=
  fun a => f a ^^ f (flip i a)

def mixed : Nat → Int → Observable → Observable
  | 0, j, f => derivative j f
  | k+1, j, f => mixed k (j-2) (derivative (j-1) f)

/-- The binary Pascal triangle, in time-first argument order. -/
def pascal : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _+1 => false
  | _+1, 0 => true
  | n+1, k+1 => pascal n (k+1) ^^ pascal n k

private theorem regroup (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem complement_pair (a b : Bool) : ((!a) ^^ (!b)) = (a ^^ b) := by
  cases a <;> cases b <;> rfl

private theorem cancel_pair (a : Bool) : (a ^^ a) = false := by cases a <;> rfl

private theorem bool_forcing (a b c d : Bool) :
    (a ^^ (c || d)) ^^ (b ^^ (c || !d)) = (a ^^ b) ^^ (!c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem unchanged (i : Int) (a : Row) (n : Nat) :
    ∀ j, j<i → orbit (flip i a) n j = orbit a n j := by
  induction n with
  | zero =>
    intro j h; simp [orbit,flip,show j≠i by omega]
  | succ n ih =>
    intro j h
    change orbit (flip i a) n j ^^ (orbit (flip i a) n (j-2) || orbit (flip i a) n (j-1)) =
      orbit a n j ^^ (orbit a n (j-2) || orbit a n (j-1))
    rw [ih j h, ih (j-2) (by omega), ih (j-1) (by omega)]

private theorem self_complement (i : Int) (a : Row) (n : Nat) :
    orbit (flip i a) n i = !(orbit a n i) := by
  induction n with
  | zero => simp [orbit,flip]
  | succ n ih =>
    change orbit (flip i a) n i ^^ (orbit (flip i a) n (i-2) || orbit (flip i a) n (i-1)) =
      !(orbit a n i ^^ (orbit a n (i-2) || orbit a n (i-1)))
    rw [ih, unchanged i a n (i-2) (by omega), unchanged i a n (i-1) (by omega)]
    cases orbit a n i <;> cases (orbit a n (i-2) || orbit a n (i-1)) <;> rfl

private theorem mixed_const (k : Nat) (j : Int) (b : Bool) (a : Row) :
    mixed k j (fun _ => b) a = false := by
  induction k generalizing j b a with
  | zero => exact cancel_pair b
  | succ k ih =>
    change mixed k (j-2) (fun _ => b ^^ b) a = false
    exact ih (j-2) (b ^^ b) a

private theorem mixed_xor (k : Nat) (j : Int) (f g : Observable) (a : Row) :
    mixed k j (fun x => f x ^^ g x) a = mixed k j f a ^^ mixed k j g a := by
  induction k generalizing j f g a with
  | zero => exact regroup _ _ _ _
  | succ k ih =>
    have law : derivative (j-1) (fun x => f x ^^ g x) =
        (fun x => derivative (j-1) f x ^^ derivative (j-1) g x) := by
      funext x; exact regroup _ _ _ _
    simp only [mixed,law]
    exact ih _ _ _ _

private theorem mixed_not (k : Nat) (j : Int) (f : Observable) (a : Row) :
    mixed k j (fun x => !(f x)) a = mixed k j f a := by
  cases k with
  | zero => exact complement_pair _ _
  | succ k =>
    have law : derivative (j-1) (fun x => !(f x)) = derivative (j-1) f := by
      funext x; exact complement_pair _ _
    simp only [mixed,law]

private theorem one_step (n : Nat) (j : Int) :
    derivative (j-1) (fun a => orbit a (n+1) j) =
    (fun a => derivative (j-1) (fun x => orbit x n j) a ^^ !(orbit a n (j-2))) := by
  funext a
  change (orbit a n j ^^ (orbit a n (j-2) || orbit a n (j-1))) ^^
    (orbit (flip (j-1) a) n j ^^ (orbit (flip (j-1) a) n (j-2) || orbit (flip (j-1) a) n (j-1))) =
    (orbit a n j ^^ orbit (flip (j-1) a) n j) ^^ !(orbit a n (j-2))
  rw [unchanged (j-1) a n (j-2) (by omega), self_complement (j-1) a n]
  exact bool_forcing _ _ _ _

theorem mixed_pascal (n k : Nat) (j : Int) (a : Row) :
    mixed k j (fun b => orbit b n j) a = pascal n k := by
  induction n generalizing k j a with
  | zero =>
    cases k with
    | zero =>
      change (a j ^^ flip j a j) = true
      simp only [flip,if_pos rfl]
      cases a j <;> rfl
    | succ k =>
      have untouched : derivative (j-1) (fun b => orbit b 0 j) = (fun _ => false) := by
        funext b
        change (b j ^^ flip (j-1) b j) = false
        simp only [flip, if_neg (show j≠j-1 by omega), cancel_pair]
      simp only [mixed,untouched,pascal,mixed_const]
  | succ n ih =>
    cases k with
    | zero =>
      change (orbit a (n+1) j ^^ orbit (flip j a) (n+1) j) = true
      rw [self_complement]
      cases orbit a (n+1) j <;> rfl
    | succ k =>
      change mixed k (j-2) (derivative (j-1) (fun b => orbit b (n+1) j)) a =
        pascal n (k+1) ^^ pascal n k
      rw [one_step,mixed_xor,mixed_not]
      have bigger : mixed k (j-2) (derivative (j-1) (fun b => orbit b n j)) a = pascal n (k+1) := ih (k+1) j a
      rw [bigger, ih k (j-2) a]

#print axioms mixed_pascal

end Rule30Pascal
