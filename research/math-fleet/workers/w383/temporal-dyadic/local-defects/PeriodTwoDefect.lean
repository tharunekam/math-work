prelude
import Init.Omega

namespace Rule30PeriodTwoDefect

def tick (left center right : Bool) : Bool := left ^^ (center || right)

def bit : Bool → Nat
  | false => 0
  | true => 1

def whitePotential (west center : Bool) : Nat :=
  bit west + bit (!center)

def blackPotential (west center east : Bool) : Nat :=
  bit center + bit east + bit (west ^^ center ^^ east)

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

/-- The two changes in potential charge one spatial period-two mismatch to
three center observations of either color. -/
theorem white_step : ∀ l west center east : Bool,
    bit (l ^^ center) + whitePotential west center ≤
      3*bit (!center) + whitePotential (tick l west center) (tick west center east) := by decide

theorem black_step : ∀ l west center east r : Bool,
    bit (l ^^ center) + blackPotential west center east ≤ 3*bit center +
      blackPotential (tick l west center) (tick west center east) (tick center east r) := by decide

private theorem telescope (defect charge potential : Nat → Nat)
    (step : ∀ t, defect t + potential t ≤ 3*charge t + potential (t+1)) (n : Nat) :
    total defect n + potential 0 ≤ 3*total charge n + potential n := by
  induction n with
  | zero => simp only [total, Nat.mul_zero, Nat.zero_add, Nat.le_refl]
  | succ n ih =>
    have h := step n
    simp only [total, Nat.mul_add]
    omega

def Law (x : Nat → Int → Bool) : Prop :=
  ∀ t z, x (t+1) z = tick (x t (z-1)) (x t z) (x t (z+1))

/-- Exact finite-interval inequalities at every site of every Rule 30 orbit. -/
theorem interval (x : Nat → Int → Bool) (law : Law x) (a n : Nat) (z : Int) :
    let defect := fun i : Nat => bit (x (a+i) (z-2) ^^ x (a+i) z)
    let white := fun i : Nat => bit (!(x (a+i) z))
    let black := fun i : Nat => bit (x (a+i) z)
    let pw := fun i : Nat => whitePotential (x (a+i) (z-1)) (x (a+i) z)
    let pb := fun i : Nat => blackPotential (x (a+i) (z-1)) (x (a+i) z) (x (a+i) (z+1))
    (total defect n + pw 0 ≤ 3*total white n + pw n) ∧
      (total defect n + pb 0 ≤ 3*total black n + pb n) := by
  dsimp only
  constructor
  · apply telescope
    intro i
    rw [Nat.add_succ, law (a+i) (z-1), law (a+i) z,
      show z-1-1=z-2 by omega, show z-1+1=z by omega]
    exact white_step _ _ _ _
  · apply telescope
    intro i
    rw [Nat.add_succ, law (a+i) (z-1), law (a+i) z, law (a+i) (z+1),
      show z-1-1=z-2 by omega, show z-1+1=z by omega, show z+1-1=z by omega]
    exact black_step _ _ _ _ _

/-- For a singleton at time zero the endpoint costs are at most two white
units and one black unit, independently of the prefix length. -/
theorem singleton_prefix (x : Nat → Int → Bool) (law : Law x) (n : Nat)
    (west : x 0 (-1)=false) (center : x 0 0=true) (east : x 0 1=false) :
    let defect := fun i : Nat => bit (x i (-2) ^^ x i 0)
    total defect n ≤ 3*total (fun i => bit (!(x i 0))) n + 2 ∧
      total defect n ≤ 3*total (fun i => bit (x i 0)) n + 1 := by
  have hw : ∀ a b : Bool, whitePotential a b ≤ 2 := by decide
  have hb : ∀ a b c : Bool, blackPotential a b c ≤ 3 := by decide
  have h := interval x law 0 n 0
  dsimp only at h ⊢
  simp only [Nat.zero_add, Int.zero_sub, Int.zero_add] at h
  rw [west,center,east] at h
  have wp := hw (x n (-1)) (x n 0)
  have bp := hb (x n (-1)) (x n 0) (x n 1)
  change _ + 0 ≤ _ ∧ _ + 2 ≤ _ at h
  omega

end Rule30PeriodTwoDefect
#print axioms Rule30PeriodTwoDefect.white_step
#print axioms Rule30PeriodTwoDefect.black_step
#print axioms Rule30PeriodTwoDefect.interval
#print axioms Rule30PeriodTwoDefect.singleton_prefix
