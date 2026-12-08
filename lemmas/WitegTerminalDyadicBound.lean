module
public import WitegFractionRat
@[expose] public section
namespace WitegTerminalDyadicBound
open WitegForest

/-- A bound for one geometric progression of terminal candidates with p+1 ≥ x. -/
def bound (x : Nat) : Fraction := ⟨x, x-4⟩
def cost (x : Nat) : Fraction := ⟨x, x-2⟩

private theorem value_le {n d a b : Nat} (hd : 0 < d) (hb : 0 < b)
    (h : n*b ≤ a*d) : Fraction.value ⟨n,d⟩ ≤ Fraction.value ⟨a,b⟩ := by
  apply Rat.not_lt.mp
  intro back
  have inv := (Fraction.value_lt hb hd).2 back
  change decide (a*d < n*b) = true at inv
  exact Nat.not_lt_of_ge h (of_decide_eq_true inv)

private theorem single (x : Nat) (hx : 4 < x) :
    Fraction.value (cost x) * Fraction.value (bound (2*x)) ≤ Fraction.value (bound x) := by
  have h2 : 0 < x-2 := by omega
  have h4 : 0 < x-4 := by omega
  have h24 : 0 < 2*x-4 := by omega
  have raw : Fraction.value (cost x) * Fraction.value (bound (2*x)) =
      Fraction.value ⟨x*(2*x),(x-2)*(2*x-4)⟩ := by
    simp only [cost,bound,Fraction.value,Rat.mkRat_mul_mkRat,Int.natCast_mul]
  rw [raw]
  apply value_le (Nat.mul_pos h2 h24) h4
  let t := x-4
  have eq : x = t+4 := by dsimp [t]; omega
  have a : x-2 = t+2 := by omega
  have b : 2*x-4 = 2*t+4 := by omega
  change x*(2*x)*t ≤ x*((x-2)*(2*x-4))
  rw [a,b, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [eq]
  simp only [Nat.mul_add,Nat.add_mul]
  rw [Nat.mul_comm t (2*t)]
  omega

private theorem major_one {x : Nat} (hx : 4 < x) : 1 ≤ Fraction.value (bound x) := by
  change Fraction.value ⟨1,1⟩ ≤ Fraction.value ⟨x,x-4⟩
  apply value_le (by decide) (by omega)
  simp

private theorem doubling {x : Nat} (hx : 4 < x) :
    Fraction.value (bound (2*x)) ≤ Fraction.value (bound x) := by
  apply value_le (by change 0 < 2*x-4; omega) (by change 0 < x-4; omega)
  let t := x-4
  have eq : x = t+4 := by dsimp [t]; omega
  have b : 2*x-4 = 2*t+4 := by omega
  change (2*x)*t ≤ x*(2*x-4)
  rw [b,eq]
  simp only [Nat.add_mul,Nat.mul_add]
  rw [Nat.mul_comm t (2*t)]
  omega

/-- Multiply any chosen subset of consecutive dyadic terms x,2x,4x,... . -/
def tailProduct (keep : Nat → Bool) : Nat → Nat → Rat
  | 0, _ => 1
  | n+1, x =>
    if keep x then Fraction.value (cost x) * tailProduct keep n (2*x)
    else tailProduct keep n (2*x)

theorem tailProduct_le (keep : Nat → Bool) (n x : Nat) (hx : 4 < x) :
    tailProduct keep n x ≤ Fraction.value (bound x) := by
  induction n generalizing x with
  | zero => exact major_one hx
  | succ n ih =>
    have h := ih (2*x) (by omega)
    rw [tailProduct]
    split
    · apply Rat.le_trans _ (single x hx)
      apply Rat.mul_le_mul_of_nonneg_left h
      change Fraction.value ⟨0,1⟩ ≤ Fraction.value ⟨x,x-2⟩
      apply value_le (by decide) (by omega)
      simp
    · exact Rat.le_trans h (doubling hx)

#print axioms tailProduct_le
end WitegTerminalDyadicBound
