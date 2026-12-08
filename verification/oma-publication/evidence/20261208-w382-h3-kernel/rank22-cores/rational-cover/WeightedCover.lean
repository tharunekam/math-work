module
prelude
public import Lean
public section

namespace OMA.Erdos142Dense23.WeightedCover

/-- Sum nonnegative integer values at the first `n` physical positions. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => total f n + f n

theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_scale (k : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i => k * f i) n = k * total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Nat.mul_add]

theorem total_zero (n : Nat) : total (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih]

theorem total_mono {f g : Nat → Nat} (n : Nat) (h : ∀ i < n, f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have earlierTotal := ih (fun i hi => h i (by omega))
    have last := h n (by omega)
    simp only [total]
    omega

/-- One locally valid inequality and its nonnegative integer multiplicity. -/
structure Row where
  coeff : Nat → Nat
  rhs : Nat
  multiplicity : Nat

def lhs : List Row → Nat → Nat
  | [], _ => 0
  | row :: rest, i => row.multiplicity * row.coeff i + lhs rest i

def rhs : List Row → Nat
  | [] => 0
  | row :: rest => row.multiplicity * row.rhs + rhs rest

theorem combine (rows : List Row) (choice : Nat → Nat) (n : Nat)
    (valid : ∀ row ∈ rows, total (fun i => row.coeff i * choice i) n ≤ row.rhs) :
    total (fun i => lhs rows i * choice i) n ≤ rhs rows := by
  induction rows with
  | nil => simp [lhs, rhs, total_zero]
  | cons row rest ih =>
    have head := valid row (by simp)
    have tail := ih (fun r hr => valid r (by simp [hr]))
    have scaled := Nat.mul_le_mul_left row.multiplicity head
    simp only [lhs, rhs, Nat.add_mul, Nat.mul_assoc, total_add, total_scale]
    exact Nat.add_le_add scaled tail

/-- Integer weighted covering bounds the total choice on the target positions. -/
theorem selected_bound (rows : List Row) (choice target : Nat → Nat) (n d k : Nat)
    (valid : ∀ row ∈ rows, total (fun i => row.coeff i * choice i) n ≤ row.rhs)
    (covered : ∀ i < n, d * target i ≤ lhs rows i * choice i)
    (budget : rhs rows < d * (k + 1)) :
    total target n ≤ k := by
  have lower := total_mono n covered
  rw [total_scale] at lower
  have upper := combine rows choice n valid
  by_cases done : total target n ≤ k
  · exact done
  · have above : k+1 ≤ total target n := by omega
    have contradiction := Nat.mul_le_mul_left d above
    omega

end OMA.Erdos142Dense23.WeightedCover

#print axioms OMA.Erdos142Dense23.WeightedCover.selected_bound
