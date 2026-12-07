import Init.Grind

namespace W101.TranslatedBlocks

/-- Area of the consecutive oblongs with short sides t+1, ..., t+n. -/
def area (t : Int) : Nat → Int
  | 0 => 0
  | n + 1 => area t n + (t + (n : Int) + 1) * (t + (n : Int) + 2)

theorem area_formula (t : Int) (n : Nat) :
    12 * area t n = (n : Int) * (3 * (2 * t + (n : Int) + 2)^2 + (n : Int)^2 - 4) := by
  induction n with
  | zero => simp [area]
  | succ n ih =>
    rw [area, Int.natCast_succ]
    grind

/-- Each possible square determines an integral factor pair independent of the shift. -/
theorem shift_factors (n : Nat) (m t s : Int) (hsq : (n : Int) = m*m)
    (harea : area t n = s*s) :
    3 * ((2*s - m*(2*t + (n : Int) + 2)) * (2*s + m*(2*t + (n : Int) + 2))) =
      (n : Int) * ((n : Int)^2-4) := by
  have h := area_formula t n
  rw [harea] at h
  grind


private theorem square_mono (a b : Int) (ha : 0 ≤ a) (hab : a ≤ b) : a*a ≤ b*b := by
  have h := Int.mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ b+a by omega)
  grind

theorem lower_area (t : Int) (ht : 0 ≤ t) (n : Nat) :
    (n : Int)*(t+1)*(t+1) ≤ area t n := by
  induction n with
  | zero => simp [area]
  | succ n ih =>
    rw [area, Int.natCast_succ]
    have h := Int.mul_nonneg (show 0 ≤ (n : Int) by omega)
      (show 0 ≤ 2*t+(n : Int)+3 by omega)
    grind

/-- A line meeting at most the mean number of tiles meets fewer than √n tiles. -/
theorem sparse_line (n : Nat) (t s r : Int) (hn : 3 ≤ n) (_ht : 0 ≤ t) (hs : 0 < s)
    (hr : 0 ≤ r) (harea : area t n = s*s)
    (hmean : 2*s*r ≤ (n : Int)*(2*t+(n : Int)+2)) : r*r < (n : Int) := by
  apply Classical.byContradiction
  intro hlarge
  have h := area_formula t n
  rw [harea] at h
  have hmul := congrArg (fun a : Int => (n : Int)*a) h
  have hrp := Int.mul_nonneg (show 0 ≤ 2*s by omega) hr
  have hsq := square_mono _ _ hrp hmean
  have hs2 := Int.mul_pos hs hs
  have hi := Int.mul_nonneg (show 0 ≤ r*r-(n : Int) by omega) (show 0 ≤ s*s by omega)
  have hn2 := Int.mul_pos (show 0 < (n : Int) by omega) (show 0 < (n : Int) by omega)
  have hc := Int.mul_pos hn2 (Int.mul_pos (show 0 < (n : Int)-2 by omega)
      (show 0 < (n : Int)+2 by omega))
  grind

private theorem width_bound (N L r s : Int) (hN : 0 < N) (hL : 0 < L) (hs : 0 < s)
    (_hr : 0 ≤ r) (small : r*r < N) (lo : N*L*L ≤ s*s)
    (width : s ≤ r*(L+N)) : L < 2*N*N := by
  apply Classical.byContradiction
  intro hlarge
  have hs2 := square_mono _ _ (show 0 ≤ s by omega) width
  have hrest := Int.mul_nonneg (show 0 ≤ N-1-r*r by omega)
    (Int.mul_nonneg (show 0 ≤ L+N by omega) (show 0 ≤ L+N by omega))
  have grow := Int.mul_nonneg (show 0 ≤ L+2*N by omega) (show 0 ≤ L-2*N*N by omega)
  have pos2 := Int.mul_pos hN hN
  have pos3 := Int.mul_pos pos2 hN
  grind

/-- The mean is taken over all horizontal and vertical unit lines. A line attaining
it from below has width at most r times the longest side t+n+1. -/
theorem finite_shift (n : Nat) (t s r : Int) (hn : 3 ≤ n) (ht : 0 ≤ t) (hs : 0 < s)
    (hr : 0 ≤ r) (harea : area t n = s*s)
    (hmean : 2*s*r ≤ (n : Int)*(2*t+(n : Int)+2))
    (width : s ≤ r*(t+1+(n : Int))) : t+1 < 2*(n : Int)*(n : Int) := by
  have lower := lower_area t ht n
  rw [harea] at lower
  exact width_bound (n : Int) (t+1) r s (by omega) (by omega) hs hr
    (sparse_line n t s r hn ht hs hr harea hmean) lower width

end W101.TranslatedBlocks

#print axioms W101.TranslatedBlocks.area_formula
#print axioms W101.TranslatedBlocks.shift_factors

#print axioms W101.TranslatedBlocks.sparse_line
#print axioms W101.TranslatedBlocks.finite_shift
