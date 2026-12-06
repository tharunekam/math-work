module
public import Init
public section

universe u
namespace Erdos132.ProjectionSweep

def bitDist (a b : Bool) : Nat := if a=b then 0 else 1

private theorem bit_triangle (a b c : Bool) : bitDist a c ≤ bitDist a b+bitDist b c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Number of labelled sites with different sides of the median cut. -/
def changes {α : Type u} (P Q : α → Bool) : List α → Nat
  | [] => 0
  | a::xs => bitDist (P a) (Q a)+changes P Q xs

theorem changes_triangle {α : Type u} (P Q R : α → Bool) (xs : List α) :
    changes P R xs≤changes P Q xs+changes Q R xs := by
  induction xs with
  | nil => simp [changes]
  | cons a as ih =>
    have tri := bit_triangle (P a) (Q a) (R a)
    simp only [changes]
    omega

theorem all_changed {α : Type u} (P Q : α → Bool) (xs : List α)
    (opposite : ∀ x∈xs, P x≠Q x) : changes P Q xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have head := opposite a (by simp)
    have tail : ∀ x∈as, P x≠Q x := by
      intro x hx
      exact opposite x (by simp [hx])
    simp [changes,bitDist,head,ih tail,Nat.add_comm]

theorem changes_self {α : Type u} (P : α → Bool) (xs : List α) : changes P P xs=0 := by
  induction xs with
  | nil => rfl
  | cons a as ih => simpa [changes,bitDist] using ih

def prefixMass (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => prefixMass d k+d k

@[simp] theorem prefixMass_zero (d : Nat → Nat) : prefixMass d 0=0 := rfl

@[simp] theorem prefixMass_succ (d : Nat → Nat) (k : Nat) : prefixMass d (k+1)=prefixMass d k+d k := rfl

/-- Each move of depth d transports d sites from each side, hence at most 2d
in total. A reversed final order changes the side of every site. -/
theorem reversal_mass {α : Type u} (order : Nat → α → Bool) (xs : List α)
    (d : Nat → Nat) (step : ∀ k, changes (order k) (order (k+1)) xs≤2*d k)
    (T : Nat) (reverse : ∀ x∈xs, order 0 x≠order T x) :
    xs.length≤2*prefixMass d T := by
  have start := changes_self (order 0) xs
  have bound (k : Nat) : changes (order 0) (order k) xs≤2*prefixMass d k := by
    induction k with
    | zero => simp [prefixMass,start]
    | succ k ih =>
      have tri := changes_triangle (order 0) (order k) (order (k+1)) xs
      have st := step k
      simp only [prefixMass]
      omega
  simpa only [all_changed (order 0) (order T) xs reverse] using bound T

end Erdos132.ProjectionSweep

#print axioms Erdos132.ProjectionSweep.changes_triangle
#print axioms Erdos132.ProjectionSweep.all_changed
#print axioms Erdos132.ProjectionSweep.reversal_mass
