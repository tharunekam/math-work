prelude
import Init.Data.List.Lemmas
import Init.Omega
import Init.Data.AC
import Init.Data.Int.Pow
import Init.TacticsExtra

/-! Finite loss comparison for the quarter-dimensional Jacobsthal argument.
The inputs are integer capacities for actual groups of residue classes. -/

namespace WheelQuarterDimension

def sumFrom (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumFrom f start n + f (start + n)

private theorem sumFrom_split (f : Nat → Nat) (a n m : Nat) :
    sumFrom f a (n + m) = sumFrom f a n + sumFrom f (a + n) m := by
  induction m with
  | zero => simp [sumFrom]
  | succ m ih => simp [sumFrom, ih, Nat.add_assoc]

private theorem scaled_sum (f : Nat → Nat) (a d B n : Nat)
    (bound : ∀ i, i < n → d * f (a + i) ≤ B) :
    d * sumFrom f a n ≤ n * B := by
  induction n with
  | zero => simp [sumFrom]
  | succ n ih =>
    rw [sumFrom, Nat.mul_add, Nat.succ_mul]
    exact Nat.add_le_add (ih fun i hi => bound i (by omega)) (bound n (by omega))

/-- A block contains exactly fifteen times its first index. -/
theorem shell_loss (f : Nat → Nat) (j B : Nat)
    (bound : ∀ i, 16^j ≤ i → i < 16^(j+1) → 2^j * f i ≤ B) :
    sumFrom f (16^j) (15 * 16^j) ≤ 15 * (B * 8^j) := by
  have h := scaled_sum f (16^j) (2^j) B (15 * 16^j) (by
    intro i hi
    apply bound
    · omega
    · simp only [Nat.pow_succ]
      omega)
  have factor : 16^j = 2^j * 8^j := Nat.mul_pow 2 8 j
  have h' : 2^j * sumFrom f (16^j) (15 * 16^j) ≤ 2^j * (15 * (B * 8^j)) := by
    calc _ ≤ (15 * 16^j) * B := h
         _ = _ := by rw [factor]; ac_rfl
  exact Nat.le_of_mul_le_mul_left h' (Nat.pow_pos (by decide))

/-- Sharp geometric-series constant, counting every index once. -/
theorem dyadic_loss (f : Nat → Nat) (B r : Nat) (zero : f 0 = 0)
    (bound : ∀ j, j < r → ∀ i, 16^j ≤ i → i < 16^(j+1) → 2^j * f i ≤ B) :
    7 * sumFrom f 0 (16^r) + 15 * B ≤ 15 * (B * 8^r) := by
  induction r with
  | zero => simp [sumFrom, zero]
  | succ r ih =>
    have prev := ih fun j hj => bound j (by omega)
    have block := shell_loss f r B (bound r (by omega))
    have split : 16^(r+1) = 16^r + 15 * 16^r := by rw [Nat.pow_succ]; omega
    rw [split, sumFrom_split]
    simp only [Nat.zero_add, Nat.pow_succ]
    rw [← Nat.mul_assoc B (8^r) 8]
    omega

def live (groups : Nat → List (Nat × Nat)) (sites : List Nat) : Nat → List Nat
  | 0 => sites
  | i + 1 => (live groups sites i).filter fun x =>
      !(groups i).any fun row => x % row.1 == row.2 % row.1

def loss (groups : Nat → List (Nat × Nat)) (sites : List Nat) (i : Nat) : Nat :=
  (live groups sites i).length - (live groups sites (i + 1)).length

theorem count_deletions (groups : Nat → List (Nat × Nat)) (sites : List Nat) (n : Nat) :
    sumFrom (loss groups sites) 0 n + (live groups sites n).length = sites.length := by
  induction n with
  | zero => simp [sumFrom, live]
  | succ n ih =>
    have le : (live groups sites (n+1)).length ≤ (live groups sites n).length :=
      List.length_filter_le _ _
    simp only [sumFrom, Nat.zero_add, loss]
    omega

/-- At log-scale ratio 16^(-s), a lower coefficient proportional to its
square root dominates the quarter-dimensional tail, proportional to its
three-quarters power. The conclusion counts surviving actual sites. -/
theorem quarter_support_survivors (groups : Nat → List (Nat × Nat)) (sites : List Nat)
    (r s B C : Nat) (origin : groups 0 = [])
    (cap : ∀ j, j < r → ∀ i, 16^j ≤ i → i < 16^(j+1) → 2^j * loss groups sites i ≤ C * B)
    (stock : 2^s * (B * 8^r) ≤ sites.length) (margin : 3*C + 1 ≤ 2^s) :
    B * 8^r ≤ (live groups sites (16^r)).length := by
  have clear : sites.filter (fun _ => true) = sites := List.filter_eq_self.mpr (by simp)
  have hz : loss groups sites 0 = 0 := by simp [loss, live, origin, clear]
  have tail := dyadic_loss (loss groups sites) (C * B) r hz cap
  have exactCount := count_deletions groups sites (16^r)
  have lower := Nat.le_trans (Nat.mul_le_mul_right (B*8^r) margin) stock
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 3 C] at lower
  rw [Nat.mul_assoc C B] at tail
  omega

#print axioms shell_loss
#print axioms dyadic_loss
#print axioms count_deletions
#print axioms quarter_support_survivors

end WheelQuarterDimension
