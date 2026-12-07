import Init.Grind

namespace W101.DistinctOblongMass

def squares (xs : List Int) : Int := (xs.map (fun x => x*x)).sum

def displacement (x : Int) (xs : List Int) : Int :=
  (xs.map (fun y => (x-y)*(x-y))).sum

def pairs : List Int → Int
  | [] => 0
  | x :: xs => displacement x xs + pairs xs

private theorem displacement_formula (x : Int) (xs : List Int) :
    displacement x xs = (xs.length : Int)*x*x - 2*x*xs.sum + squares xs := by
  induction xs with
  | nil => simp [displacement, squares]
  | cons a xs ih =>
    simp only [displacement, squares, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ] at ih ⊢
    grind

theorem pairs_formula (xs : List Int) :
    pairs xs = (xs.length : Int)*squares xs-xs.sum*xs.sum := by
  induction xs with
  | nil => simp [pairs, squares]
  | cons a xs ih =>
    rw [pairs, displacement_formula, ih]
    simp only [squares, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ]
    grind

private theorem gap_square (a b : Int) (h : a ≠ b) : 1 ≤ (a-b)*(a-b) := by
  by_cases ab : a ≤ b
  · have nn := Int.mul_nonneg (show 0 ≤ b-a-1 by omega) (show 0 ≤ b-a+1 by omega)
    grind
  · have nn := Int.mul_nonneg (show 0 ≤ a-b-1 by omega) (show 0 ≤ a-b+1 by omega)
    grind

private theorem disjoint_displacement (a : Int) (xs : List Int) (h : a ∉ xs) :
    (xs.length : Int) ≤ displacement a xs := by
  induction xs with
  | nil => simp [displacement]
  | cons b xs ih =>
    have ab : a ≠ b := fun he => h (List.mem_cons.mpr (Or.inl he))
    have ht : a ∉ xs := fun he => h (List.mem_cons.mpr (Or.inr he))
    have tail := ih ht
    have step := gap_square a b ab
    simp only [displacement, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ] at tail ⊢
    omega

theorem pairs_lower (xs : List Int) (h : xs.Nodup) :
    (xs.length : Int)*((xs.length : Int)-1) ≤ 2*pairs xs := by
  induction xs with
  | nil => simp [pairs]
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h
    have step := disjoint_displacement a xs ha
    have tail := ih ht
    simp only [pairs, List.length_cons, Int.natCast_succ]
    grind

/-- Four times the number of tiles times their area exceeds the square of the
sum of their widths and heights. This holds for every distinct integer inventory
of at least three consecutive-sided oblongs. -/
theorem mass_strict (xs : List Int) (h : xs.Nodup) (n3 : 3 ≤ xs.length) :
    (2*xs.sum+(xs.length : Int))^2 < 4*(xs.length : Int)*(squares xs+xs.sum) := by
  have ident := pairs_formula xs
  have bound := pairs_lower xs h
  have pos := Int.mul_pos (show 0 < (xs.length : Int) by omega)
    (show 0 < (xs.length : Int)-2 by omega)
  grind

end W101.DistinctOblongMass

#print axioms W101.DistinctOblongMass.pairs_formula
#print axioms W101.DistinctOblongMass.pairs_lower
#print axioms W101.DistinctOblongMass.mass_strict

namespace W101.DistinctOblongMass

/-- Sum of the squares of the consecutive integers beginning at u. -/
private def baseline (u : Int) : Nat → Int
  | 0 => 0
  | n+1 => u*u + baseline (u+1) n

private theorem baseline_formula (u : Int) (n : Nat) :
    6*baseline u n = (n : Int)*(6*u*u + 6*u*((n : Int)-1) +
      ((n : Int)-1)*(2*(n : Int)-1)) := by
  induction n generalizing u with
  | zero => simp [baseline]
  | succ n ih =>
    rw [baseline, Int.natCast_succ]
    have step := ih (u+1)
    grind

/-- The j-th member of a strictly increasing integer inventory is at least
j units farther along than its first member. -/
private theorem displacement_rank (a u : Int) (xs : List Int) (hpos : 0 ≤ u)
    (hordered : xs.Pairwise (· < ·)) (hstart : ∀ x ∈ xs, a+u ≤ x) :
    baseline u xs.length ≤ displacement a xs := by
  induction xs generalizing u with
  | nil => simp [baseline, displacement]
  | cons b xs ih =>
    have hb := hstart b (List.mem_cons_self ..)
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hordered
    have hgap (x : Int) (hx : x ∈ xs) : a+(u+1) ≤ x := by
      have := hfirst x hx
      omega
    have tail := ih (u+1) (by omega) htail hgap
    have sq := Int.mul_nonneg (show 0 ≤ b-a-u by omega) (show 0 ≤ b-a+u by omega)
    simp only [List.length_cons, baseline, displacement, List.map_cons, List.sum_cons] at tail ⊢
    grind

/-- The variance numerator is minimized by consecutive, distinct integer labels.
The lower bound is attained. -/
theorem pairs_sharp (xs : List Int) (hordered : xs.Pairwise (· < ·)) :
    (xs.length : Int)^2*((xs.length : Int)^2-1) ≤ 12*pairs xs := by
  induction xs with
  | nil => simp [pairs]
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hordered
    have hstart (x : Int) (hx : x ∈ xs) : a+1 ≤ x := by
      have := ha x hx
      omega
    have step := displacement_rank a 1 xs (by decide) ht hstart
    have poly := baseline_formula 1 xs.length
    have tail := ih ht
    rw [pairs, List.length_cons, Int.natCast_succ]
    grind

/-- The exact deficit in the area/line-count bound holds for arbitrary strictly
increasing integer labels and specializes to equality on consecutive blocks. -/
theorem oblong_deficit (xs : List Int) (hordered : xs.Pairwise (· < ·)) :
    (xs.length : Int)^2*((xs.length : Int)^2-4) ≤
      12*(xs.length : Int)*(squares xs + xs.sum) - 3*(2*xs.sum+(xs.length : Int))^2 := by
  have ident := pairs_formula xs
  have lower := pairs_sharp xs hordered
  grind

end W101.DistinctOblongMass

#print axioms W101.DistinctOblongMass.pairs_sharp
#print axioms W101.DistinctOblongMass.oblong_deficit
