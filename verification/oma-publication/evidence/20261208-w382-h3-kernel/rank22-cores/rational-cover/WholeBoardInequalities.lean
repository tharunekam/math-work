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

/-- Occupied left sites and previously fixed right sites have known linear-form weight. -/
theorem selected_bound_with_credit (rows : List Row) (choice target credit : Nat → Nat)
    (n d k : Nat)
    (valid : ∀ row ∈ rows, total (fun i => row.coeff i * choice i) n ≤ row.rhs)
    (covered : ∀ i < n, d * target i + credit i ≤ lhs rows i * choice i)
    (budget : rhs rows < d * (k + 1) + total credit n) :
    total target n ≤ k := by
  have lower := total_mono n covered
  rw [total_add, total_scale] at lower
  have upper := combine rows choice n valid
  by_cases done : total target n ≤ k
  · exact done
  · have above : k+1 ≤ total target n := by omega
    have threshold := Nat.mul_le_mul_left d above
    omega

/-- How often a physical interval uses the given site. -/
def occurrence : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, i => (if i=x then 1 else 0) + occurrence xs i

def listed : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | x :: xs, value => value x + listed xs value

theorem indicator_total (value : Nat → Nat) (x n : Nat) :
    total (fun i => (if i=x then 1 else 0) * value i) n =
      if x<n then value x else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, ih]
    by_cases lt : x < n
    · have ne : n ≠ x := by omega
      have next : x < n+1 := by omega
      simp [lt, ne, next]
    · by_cases eq : n = x
      · subst x
        simp
      · have next : ¬ x < n+1 := by omega
        simp [lt, eq, next]

theorem list_as_total (xs : List Nat) (value : Nat → Nat) (n : Nat)
    (inside : ∀ x ∈ xs, x<n) :
    total (fun i => occurrence xs i * value i) n = listed xs value := by
  induction xs with
  | nil => simp [occurrence, listed, total_zero]
  | cons x xs ih =>
    have hx := inside x (by simp)
    have tail := ih (fun y hy => inside y (by simp [hy]))
    simp only [occurrence, listed, Nat.add_mul, total_add, indicator_total, if_pos hx, tail]

end OMA.Erdos142Dense23.WeightedCover

namespace OMA.Erdos142Dense23.AffineRows
open OMA.Erdos142Dense23.WeightedCover

/-- The registered four-term-progression-free predicate in physical board coordinates. -/
def Free (s : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a+3*d<n →
    s a=true → s (a+d)=true → s (a+2*d)=true → s (a+3*d)=true → False

def count (s : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if s i then 1 else 0) + count s (i+1) n

def window (a d : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => a :: window (a+d) d n

theorem affine_free {s : Nat → Bool} {N a d n : Nat} (h : Free s N) (pos : 0<d)
    (inside : ∀ j<n, a+d*j<N) : Free (fun j => s (a+d*j)) n := by
  intro i t step final p0 p1 p2 p3
  have rearrange (k : Nat) : a + d*i + k*(d*t) = a+d*(i+k*t) := by
    simp only [Nat.mul_add, Nat.add_assoc]
    rw [Nat.mul_left_comm]
  apply h (a+d*i) (d*t) (Nat.mul_pos pos step) (by rw [rearrange]; exact inside _ final) p0
  · simpa only [Nat.mul_add, Nat.add_assoc] using p1
  · rw [rearrange]; exact p2
  · rw [rearrange]; exact p3

theorem listed_window (s : Nat → Bool) (a d i n : Nat) :
    listed (window (a+d*i) d n) (fun x => if s x then 1 else 0) =
      count (fun j => s (a+d*j)) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have shift : a+d*i+d = a+d*(i+1) := by rw [Nat.mul_succ]; omega
    simp only [window, listed, count, shift, ih]

theorem window_inside (a d i n N : Nat)
    (inside : ∀ j<n, a+d*(i+j)<N) : ∀ x ∈ window (a+d*i) d n, x<N := by
  induction n generalizing i with
  | zero => simp [window]
  | succ n ih =>
    intro x hx
    rcases List.mem_cons.mp hx with first | later
    · subst x
      simpa using inside 0 (by omega)
    · have shift : a+d*i+d = a+d*(i+1) := by rw [Nat.mul_succ]; omega
      rw [shift] at later
      apply ih (i+1) _ x later
      intro j hj
      have here := inside (j+1) (by omega)
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using here

/-- A row in a packed certificate is valid by the ordinary progression-free interval cap. -/
theorem physical_row {s : Nat → Bool} {N a d n cap : Nat} (h : Free s N) (pos : 0<d)
    (inside : ∀ j<n, a+d*j<N)
    (bounded : ∀ board : Nat → Bool, Free board n → count board 0 n ≤ cap) :
    total (fun i => occurrence (window a d n) i * (if s i then 1 else 0)) N ≤ cap := by
  have hw : ∀ x ∈ window a d n, x<N := by
    simpa using window_inside a d 0 n N (by simpa using inside)
  rw [list_as_total _ _ _ hw]
  have hs := listed_window s a d 0 n
  simp only [Nat.mul_zero, Nat.add_zero] at hs
  rw [hs]
  exact bounded _ (affine_free h pos inside)

end OMA.Erdos142Dense23.AffineRows

#print axioms OMA.Erdos142Dense23.WeightedCover.selected_bound_with_credit
#print axioms OMA.Erdos142Dense23.AffineRows.physical_row
