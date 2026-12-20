prelude
import Init.Omega

namespace Rule30MixedDerivative

private theorem xor_assoc' (a b c : Bool) : ((a ^^ b) ^^ c) = (a ^^ (b ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_zero (a : Bool) : (a ^^ false) = a := by
  cases a <;> rfl

def mixed (f : Bool → Bool → Bool) : Bool :=
  ((f false false ^^ f false true) ^^ f true false) ^^ f true true

private theorem mix_xor (f g : Bool → Bool → Bool) :
    mixed (fun x y => f x y ^^ g x y) = (mixed f ^^ mixed g) := by
  unfold mixed
  dsimp only
  cases f false false <;> cases f false true <;> cases f true false <;>
    cases f true true <;> cases g false false <;> cases g false true <;>
    cases g true false <;> cases g true true <;> rfl

private theorem or_on_four (a : Bool) (b : Bool → Bool) :
    mixed (fun x y => (x ^^ a) || (y ^^ b x)) = true := by
  unfold mixed
  dsimp only
  cases a <;> cases b false <;> cases b true <;> rfl

/-- The two western inputs are any common prescribed time sequences. -/
def west (p q : Nat → Bool) (x : Bool) : Nat → Bool
  | 0 => x
  | n + 1 => west p q x n ^^ (p n || q n)

def middle (p q : Nat → Bool) (x y : Bool) : Nat → Bool
  | 0 => y
  | n + 1 => middle p q x y n ^^ (q n || west p q x n)

def east (p q : Nat → Bool) (initial : Bool → Bool → Bool) (x y : Bool) : Nat → Bool
  | 0 => initial x y
  | n + 1 => east p q initial x y n ^^ (west p q x n || middle p q x y n)

def parity : Nat → Bool
  | 0 => false
  | n + 1 => parity n ^^ true

private theorem west_translation (p q : Nat → Bool) (x : Bool) (n : Nat) :
    west p q x n = (x ^^ west p q false n) := by
  induction n with
  | zero => exact (xor_zero x).symm
  | succ n ih =>
    simp only [west]
    rw [ih]
    exact xor_assoc' _ _ _

private theorem middle_translation (p q : Nat → Bool) (x y : Bool) (n : Nat) :
    middle p q x y n = (y ^^ middle p q x false n) := by
  induction n with
  | zero => exact (xor_zero y).symm
  | succ n ih =>
    simp only [middle]
    rw [ih]
    exact xor_assoc' _ _ _

theorem odd_neighbor_forcing (p q : Nat → Bool) (n : Nat) :
    mixed (fun x y => west p q x n || middle p q x y n) = true := by
  refine Eq.trans ?_ (or_on_four (west p q false n) (fun x => middle p q x false n))
  apply congrArg mixed
  funext x y
  exact (congrArg (fun z => z || middle p q x y n) (west_translation p q x n)).trans
    (congrArg (fun z => (x ^^ west p q false n) || z) (middle_translation p q x y n))

theorem mixed_derivative_time (p q : Nat → Bool) (initial : Bool → Bool → Bool) (n : Nat) :
    mixed (fun x y => east p q initial x y n) = (mixed initial ^^ parity n) := by
  induction n with
  | zero => exact (xor_zero (mixed initial)).symm
  | succ n ih =>
    change mixed (fun x y => east p q initial x y n ^^ (west p q x n || middle p q x y n)) =
      (mixed initial ^^ (parity n ^^ true))
    rw [mix_xor, ih, odd_neighbor_forcing]
    exact xor_assoc' _ _ _

theorem fixed_east (p q : Nat → Bool) (z : Bool) (n : Nat) :
    mixed (fun x y => east p q (fun _ _ => z) x y n) = parity n := by
  rw [mixed_derivative_time]
  cases z <;> cases parity n <;> rfl

#print axioms odd_neighbor_forcing
#print axioms mixed_derivative_time
#print axioms fixed_east


/-- Complete moving-front Rule 30 row on the integer lattice. -/
def orbit (seed : Int → Bool) : Nat → Int → Bool
  | 0 => seed
  | n + 1 => fun i => orbit seed n i ^^ (orbit seed n (i-2) || orbit seed n (i-1))

def perturb (seed : Int → Bool) (j : Int) (x y : Bool) (i : Int) : Bool :=
  if i = j then x else if i = j+1 then y else seed i

private theorem unchanged_west (seed : Int → Bool) (j : Int) (x y : Bool) (n : Nat) :
    ∀ i : Int, i < j → orbit (perturb seed j x y) n i = orbit seed n i := by
  induction n with
  | zero =>
    intro i hi
    simp [orbit, perturb, show i ≠ j by omega, show i ≠ j+1 by omega]
  | succ n ih =>
    intro i hi
    change (orbit (perturb seed j x y) n i ^^
      (orbit (perturb seed j x y) n (i-2) || orbit (perturb seed j x y) n (i-1))) =
      (orbit seed n i ^^ (orbit seed n (i-2) || orbit seed n (i-1)))
    rw [ih i hi, ih (i-2) (by omega), ih (i-1) (by omega)]

private theorem three_cells (seed : Int → Bool) (j : Int) (x y : Bool) (n : Nat) :
    let p := fun t => orbit seed t (j-2)
    let q := fun t => orbit seed t (j-1)
    let s := perturb seed j x y
    orbit s n j = west p q x n ∧
      orbit s n (j+1) = middle p q x y n ∧
      orbit s n (j+2) = east p q (fun _ _ => seed (j+2)) x y n := by
  dsimp only
  induction n with
  | zero =>
    simp [orbit, perturb, west, middle, east, show j+1≠j by omega,
      show j+2≠j by omega, show j+2≠j+1 by omega]
  | succ n ih =>
    rcases ih with ⟨hu,hv,hw⟩
    simp only [orbit, west, middle, east]
    rw [show j+1-2=j-1 by omega, show j+1-1=j by omega,
      show j+2-2=j by omega, show j+2-1=j+1 by omega]
    simp only [hu,hv,hw, unchanged_west seed j x y n (j-2) (by omega),
      unchanged_west seed j x y n (j-1) (by omega)] <;> exact ⟨True.intro, True.intro, True.intro⟩

theorem true_row_derivative (seed : Int → Bool) (j : Int) (n : Nat) :
    mixed (fun x y => orbit (perturb seed j x y) n (j+2)) = parity n := by
  refine Eq.trans ?_ (fixed_east (fun t => orbit seed t (j-2))
    (fun t => orbit seed t (j-1)) (seed (j+2)) n)
  apply congrArg mixed
  funext x y
  exact (three_cells seed j x y n).2.2

#print axioms true_row_derivative

end Rule30MixedDerivative
