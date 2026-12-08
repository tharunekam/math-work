import PrimePathBound

/-! The free cyclotomic product exceeds the Euler product of any single
admissible path from `2 * X - 1` when `X` is a sufficiently large odd
power of four. The forbidden depth-two vertex has the proper divisor five. -/
namespace PrimePathCyclotomic

open BranchPathGain BranchPathTail PrimePathBarrier

/-- A prime has no divisor strictly between one and itself. -/
def NoProperDivisor (v : Nat) : Prop := ∀ d, 1 < d → d < v → ¬ d ∣ v

/-- Compare the cyclotomic ratio to a geometric barrier of scale `B`.
The estimate is exact at `B = X` and `q = 3`. -/
theorem ratio_ge_barrier {B X q : Nat} (hX : 0 < X) (hB : B ≤ X) (hq : 3 ≤ q) :
    B * X * (X ^ q + 1) ≤ (B * (X - 1) + 1) * ((X + 1) * X ^ (q - 1)) := by
  have balance : (B * (X - 1) + 1) * (X + 1) = B * X * X + (X + 1 - B) := by
    apply Nat.add_right_cancel (m := B)
    rw [Nat.add_assoc, Nat.sub_add_cancel (by omega : B ≤ X + 1)]
    cases X with
    | zero => omega
    | succ x => simp only [Nat.succ_sub_one]; grind
  let Y := X ^ (q - 1)
  have powers : X * X ≤ Y := by
    have h := Nat.pow_le_pow_right (n := X) hX (by omega : 2 ≤ q - 1)
    simpa [Y, Nat.pow_succ] using h
  have extra : B * X ≤ (X + 1 - B) * Y := by
    calc
      B * X ≤ X * X := Nat.mul_le_mul_right X hB
      _ ≤ Y := powers
      _ = 1 * Y := (Nat.one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right Y (by omega)
  have power : X ^ q = X * Y := by
    calc
      _ = X ^ ((q - 1) + 1) := congrArg (X ^ ·) (by omega)
      _ = X * Y := Nat.pow_add_one' (m := X) (n := q - 1)
  change B * X * (X ^ q + 1) ≤ (B * (X - 1) + 1) * ((X + 1) * Y)
  rw [← Nat.mul_assoc, balance, Nat.add_mul, power, Nat.mul_add, Nat.mul_one]
  calc
    _ = B * X * X * Y + B * X := by rw [Nat.mul_assoc (B * X)]
    _ ≤ _ := Nat.add_le_add_left extra _

/-- Four to an odd power is minus one modulo five. -/
theorem odd_power_four {s : Nat} (hs : s % 2 = 1) : 4 ^ s % 5 = 4 := by
  have split : s = 2 * (s / 2) + 1 := by omega
  conv => lhs; rw [split, Nat.pow_succ, Nat.pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (4 ^ 2)]
  simp

/-- The minimal second successor of `2X−1` has the proper divisor five
whenever `X` lies in the residue class four modulo five and `X ≥ 8`. -/
theorem depth_two_divisor {X : Nat} (hX : 8 ≤ X) (hmod : X % 5 = 4) :
    5 ∣ (2 ^ 2 * ((2 * X - 1) - 1) + 1) ∧ 5 < 2 ^ 2 * ((2 * X - 1) - 1) + 1 := by
  change 5 ∣ (4 * ((2 * X - 1) - 1) + 1) ∧ 5 < 4 * ((2 * X - 1) - 1) + 1
  exact ⟨Nat.dvd_of_mod_eq_zero (by omega), by omega⟩

/-- Every path with no composite vertices has Euler product strictly below
the cyclotomic value. Both products count the starting and final vertex. -/
theorem single_path_lt {X q : Nat} (ss : List Step) (hX : 8 ≤ X) (hmod : X % 5 = 4)
    (hq : 3 ≤ q) (hall : AllVertices NoProperDivisor (2 * X - 1) ss) :
    eulerNumerator (2 * X - 1) ss * (X ^ q + 1) <
      eulerDenominator (2 * X - 1) ss * ((X + 1) * X ^ (q - 1)) := by
  obtain ⟨hdvd, hlt⟩ := depth_two_divisor hX hmod
  have hbad : ¬ NoProperDivisor (2 ^ 2 * ((2 * X - 1) - 1) + 1) :=
    fun h => h 5 (by decide) hlt hdvd
  have hb := PrimePathBound.euler_lt_at_forbidden ss (by omega : 1 < 2 * X - 1) hall hbad
  have hleft : 2 ^ 2 * ((2 * X - 1) - 1) + 1 = 8 * (X - 1) + 1 := by
    change 4 * ((2 * X - 1) - 1) + 1 = 8 * (X - 1) + 1
    omega
  have hright : 2 ^ 2 * ((2 * X - 1) + 1) = 8 * X := by
    change 4 * ((2 * X - 1) + 1) = 8 * X
    omega
  rw [hleft, hright] at hb
  have hc := ratio_ge_barrier (by omega : 0 < X) hX hq
  apply Nat.lt_of_mul_lt_mul_right (a := 8 * (X - 1) + 1)
  calc
    _ = eulerNumerator (2 * X - 1) ss * (8 * (X - 1) + 1) * (X ^ q + 1) := by ac_rfl
    _ < eulerDenominator (2 * X - 1) ss * (8 * X) * (X ^ q + 1) :=
      Nat.mul_lt_mul_of_pos_right hb (Nat.succ_pos _)
    _ = eulerDenominator (2 * X - 1) ss * (8 * X * (X ^ q + 1)) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hc
    _ = _ := by ac_rfl

/-- The exclusion applies at every odd power of four with exponent at least three. -/
theorem odd_four_power_single_path {s q : Nat} (ss : List Step) (hs : 3 ≤ s)
    (hodd : s % 2 = 1) (hq : 3 ≤ q) (hall : AllVertices NoProperDivisor (2 * 4 ^ s - 1) ss) :
    eulerNumerator (2 * 4 ^ s - 1) ss * ((4 ^ s) ^ q + 1) <
      eulerDenominator (2 * 4 ^ s - 1) ss * ((4 ^ s + 1) * (4 ^ s) ^ (q - 1)) := by
  have low := Nat.pow_le_pow_right (n := 4) (by decide) hs
  exact single_path_lt ss (Nat.le_trans (by decide : 8 ≤ 4 ^ 3) low) (odd_power_four hodd) hq hall

end PrimePathCyclotomic
