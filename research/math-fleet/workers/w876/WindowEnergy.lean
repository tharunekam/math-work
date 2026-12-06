import Init

/-!
# The integer moment inequality for short-difference window counts

The scaled discrepancy identity proves Cauchy–Schwarz for a finite row
without division. The squared occupancy of rows can then be added while
retaining one shared upper bound on the short differences.
-/

namespace SidonWindow

private def mass : List Int → Int
  | [] => 0
  | a :: rest => a + mass rest

private def energy : List Int → Int
  | [] => 0
  | a :: rest => a*a + energy rest

private def discrepancy (n s : Int) : List Int → Int
  | [] => 0
  | a :: rest => (n*a-s)*(n*a-s) + discrepancy n s rest

private theorem discrepancy_expansion (xs : List Int) (n s : Int) :
    discrepancy n s xs =
      n*n*energy xs - 2*n*s*mass xs + (xs.length : Int)*s*s := by
  induction xs with
  | nil => simp [discrepancy, mass, energy]
  | cons a xs ih =>
    simp only [discrepancy, mass, energy, ih, List.length_cons, Int.natCast_add, Int.natCast_one]
    grind

private theorem discrepancy_nonneg (xs : List Int) (n s : Int) :
    0 ≤ discrepancy n s xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a xs ih =>
    change 0 ≤ (n*a-s)*(n*a-s) + discrepancy n s xs
    have sq : 0 ≤ (n*a-s)*(n*a-s) := by
      by_cases pos : 0 ≤ n*a-s
      · exact Int.mul_nonneg pos pos
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    omega

private theorem mass_eq_sum (xs : List Int) : mass xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [mass, ih]

private theorem energy_eq_sum (xs : List Int) : energy xs = (xs.map fun a => a*a).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [energy, ih]

theorem row_cauchy (xs : List Int) :
    (xs.sum)*(xs.sum) ≤ (xs.length : Int)*(xs.map (fun a => a*a)).sum := by
  have e := discrepancy_expansion xs (xs.length : Int) (mass xs)
  have h := discrepancy_nonneg xs (xs.length : Int) (mass xs)
  rw [e, mass_eq_sum, energy_eq_sum] at h
  cases xs with
  | nil => simp
  | cons a xs =>
    have hn : 0 < ((a :: xs).length : Int) := by simp
    by_cases goal : (a :: xs).sum * (a :: xs).sum ≤
        ((a :: xs).length : Int)*((a :: xs).map (fun z => z*z)).sum
    · exact goal
    exfalso
    have hprod := Int.mul_neg_of_pos_of_neg hn (show
      ((a :: xs).length : Int)*((a :: xs).map (fun z => z*z)).sum -
        (a :: xs).sum*(a :: xs).sum < 0 by omega)
    grind

/-- Short distances are indexed by their number of overlapping starts:
a distance d below H has weight k = H-d. -/
def weighted (r : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => weighted r n + ((n+1 : Nat) : Int)*r (n+1)

theorem triangular_weights_cap (r : Nat → Int) (n : Nat)
    (cap : ∀ k, r k ≤ 1) : 2*weighted r n ≤ (n : Int)*((n : Int)+1) := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    have last := Int.mul_le_mul_of_nonneg_left (cap (n+1))
      (Int.natCast_nonneg (n+1))
    simp only [Int.natCast_add, Int.natCast_one, Int.mul_one] at last
    simp only [weighted, Int.natCast_add, Int.natCast_one]
    grind

/-- For equal-width rows, combine the window mass and second-moment budgets
after clearing denominators. Each row includes the zero-occupancy starts. -/
theorem equal_width_window_bound (rows : List (Int × List Int)) (width h : Int)
    (hw : 0 ≤ width+h-1)
    (lengths : ∀ row ∈ rows, (row.2.length : Int) = width+h-1)
    (masses : ∀ row ∈ rows, row.2.sum = h*row.1)
    (budget : (rows.map fun row => (row.2.map fun a => a*a).sum).sum ≤
      h*(rows.map Prod.fst).sum + h*(h-1)) :
    h*h*(rows.map fun row => row.1*row.1).sum ≤
      (width+h-1)*(h*(rows.map Prod.fst).sum + h*(h-1)) := by
  have packed :
      h*h*(rows.map fun row => row.1*row.1).sum ≤
      (width+h-1)*(rows.map fun row => (row.2.map fun a => a*a).sum).sum := by
    clear budget
    induction rows with
    | nil => simp
    | cons row rest ih =>
      have l := lengths row (List.mem_cons_self ..)
      have m := masses row (List.mem_cons_self ..)
      have head := row_cauchy row.2
      rw [l, m] at head
      have tail := ih (fun r hr => lengths r (List.mem_cons_of_mem _ hr))
        (fun r hr => masses r (List.mem_cons_of_mem _ hr))
      simp only [List.map_cons, List.sum_cons]
      grind
  exact Int.le_trans packed (Int.mul_le_mul_of_nonneg_left budget hw)

/-- Integer starts of the H-site windows containing two ordered marks.
The last allowable start minus the first plus one gives H-(b-a) sites
when that expression is positive. -/
theorem shared_window_starts (a b t h : Int) (hab : a ≤ b) :
    ((t ≤ a ∧ a < t+h) ∧ (t ≤ b ∧ b < t+h)) ↔ (b-h+1 ≤ t ∧ t ≤ a) := by
  omega

/-- Assemble the window mass, the triangular overlap expansion and unique
short differences into the homogeneous energy estimate, with H=n+1. -/
theorem equal_width_from_short_differences (rows : List (Int × List Int)) (width n : Nat)
    (r : Nat → Int) (cap : ∀ k, r k ≤ 1)
    (lengths : ∀ row ∈ rows, (row.2.length : Int) = (width : Int)+(n : Int))
    (masses : ∀ row ∈ rows, row.2.sum = ((n : Int)+1)*row.1)
    (overlaps : (rows.map fun row => (row.2.map fun a => a*a).sum).sum =
      ((n : Int)+1)*(rows.map Prod.fst).sum + 2*weighted r n) :
    ((n : Int)+1)*((n : Int)+1)*(rows.map fun row => row.1*row.1).sum ≤
      ((width : Int)+(n : Int))*(((n : Int)+1)*(rows.map Prod.fst).sum + (n : Int)*((n : Int)+1)) := by
  have wh : (width : Int) + ((n : Int)+1) - 1 = (width : Int)+(n : Int) := by omega
  have hm : ((n : Int)+1)-1 = (n : Int) := by omega
  have hn := triangular_weights_cap r n cap
  have h := equal_width_window_bound rows (width : Int) ((n : Int)+1) (by omega)
    (fun row hr => (lengths row hr).trans wh.symm) masses (by
      rw [overlaps, hm, Int.mul_comm ((n : Int)+1) (n : Int)]
      omega)
  rw [wh, hm, Int.mul_comm ((n : Int)+1) (n : Int)] at h
  exact h

#print axioms shared_window_starts
#print axioms equal_width_from_short_differences

#print axioms row_cauchy
#print axioms triangular_weights_cap
#print axioms equal_width_window_bound

end SidonWindow
