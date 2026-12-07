prelude
import Init.Omega

/-!
For a finite set of four-point lines meeting both parts of a partition, each
line uses three mixed point-pairs, or four when it has two points of each
color. A pair of points lies on at most one line. The two incidence tables
below enumerate these lines and the points of each color.
-/
namespace MixedFourLines

def tally (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => tally n f + f n

private theorem tally_add (n : Nat) (f g : Nat → Nat) :
    tally n (fun i => f i + g i) = tally n f + tally n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tally, ih]; omega

private theorem tally_const (n a : Nat) : tally n (fun _ => a) = n * a := by
  induction n with
  | zero => simp [tally]
  | succ n ih => simp [tally, ih, Nat.succ_mul]

private theorem tally_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    tally n f = tally n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tally]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem tally_mono (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    tally n f ≤ tally n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem tally_swap (n m : Nat) (f : Nat → Nat → Nat) :
    tally n (fun i => tally m (f i)) =
    tally m (fun j => tally n (fun i => f i j)) := by
  induction n with
  | zero => simp [tally, tally_const]
  | succ n ih => simp only [tally, ih, tally_add]

private theorem tally_mul (n : Nat) (f : Nat → Nat) (a : Nat) :
    tally n (fun i => f i * a) = tally n f * a := by
  induction n with
  | zero => simp [tally]
  | succ n ih => simp [tally, ih, Nat.add_mul]

private theorem tally_mul_left (n : Nat) (a : Nat) (f : Nat → Nat) :
    tally n (fun i => a * f i) = a * tally n f := by
  simpa only [Nat.mul_comm a] using tally_mul n f a

/-- The total number of mixed point pairs on the listed lines is the sum of
the products of their two color degrees. The unit codegree condition gives
the planar bound. Its only geometric input is uniqueness of the joining line. -/
theorem mixed_pairs {r m L : Nat} (red blue : Nat → Nat → Nat)
    (hu : ∀ p, p < r → ∀ q, q < m →
      tally L (fun l => red l p * blue l q) ≤ 1) :
    tally L (fun l => tally r (red l) * tally m (blue l)) ≤ r * m := by
  calc
    _ = tally L (fun l => tally r (fun p => tally m (fun q => red l p * blue l q))) := by
      apply tally_congr; intro l hl
      simp only [tally_mul_left, tally_mul]
    _ = tally r (fun p => tally m (fun q => tally L (fun l => red l p * blue l q))) := by
      rw [tally_swap L r]
      apply tally_congr; intro p hp; exact tally_swap L m _
    _ ≤ tally r (fun _ => m) := by
      apply tally_mono; intro p hp
      have h := tally_mono m _ (fun _ => 1) (fun q hq => hu p hp q hq)
      simpa [tally_const] using h
    _ = _ := tally_const r m

/-- Each mixed four-point line uses three pairs, and each balanced two-two
line uses one additional pair. Thus the theorem counts the latter explicitly. -/
theorem mixed_four_line_bound {r m L : Nat} (red blue : Nat → Nat → Nat)
    (hfour : ∀ l, l < L → tally r (red l) + tally m (blue l) = 4)
    (hmixed : ∀ l, l < L → 0 < tally r (red l) ∧ 0 < tally m (blue l))
    (hu : ∀ p, p < r → ∀ q, q < m →
      tally L (fun l => red l p * blue l q) ≤ 1) :
    3 * L + tally L (fun l => if tally r (red l) = 2 then 1 else 0) ≤ r * m := by
  have hcell (a b : Nat) (h : a + b = 4) (ha : 0 < a) (hb : 0 < b) :
      3 + (if a = 2 then 1 else 0) = a * b := by
    have hcases : (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  calc
    _ = tally L (fun l => 3 + (if tally r (red l) = 2 then 1 else 0)) := by
      rw [tally_add, tally_const, Nat.mul_comm L 3]
    _ = _ := by
      apply tally_congr _ _ (fun l => tally r (red l) * tally m (blue l))
      intro l hl
      exact hcell _ _ (hfour l hl) (hmixed l hl).1 (hmixed l hl).2
    _ ≤ _ := mixed_pairs red blue hu

#print axioms mixed_four_line_bound
end MixedFourLines
