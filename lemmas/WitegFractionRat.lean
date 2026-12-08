module
prelude
public import WitegFractionProof
public import Init.Data.Rat.Lemmas
public import Init.Data.List.Impl
public import Init.WFTactics

@[expose] public section
namespace WitegForest.Fraction

/-- The rational value of the natural numerator and denominator used in a state. -/
def value (x : Fraction) : Rat := mkRat x.num x.den

theorem value_eq_mkRat {x : Fraction} {n d : Nat} (h : Represents x n d) :
    value x = mkRat n d := by
  apply (Rat.mkRat_eq_iff (Nat.ne_of_gt h.stored_pos) (Nat.ne_of_gt h.denom_pos)).mpr
  simpa only [Int.natCast_mul] using congrArg (fun a : Nat => (a : Int)) h.cross

theorem value_eq_div (x : Fraction) : value x = (x.num : Rat) / x.den := by
  exact Rat.mkRat_eq_div _ _

theorem value_mul {x y : Fraction} (hx : 0 < x.den) (hy : 0 < y.den) :
    value (mul x y) = value x * value y := by
  have eq := value_eq_mkRat (mul_rep (n := x.num) (d := x.den) (m := y.num) (f := y.den)
    ⟨hx,hx,rfl⟩ ⟨hy,hy,rfl⟩)
  unfold value at *
  simpa only [Rat.mkRat_mul_mkRat, Int.natCast_mul] using eq

theorem value_lt {x y : Fraction} (hx : 0 < x.den) (hy : 0 < y.den) :
    lt x y = true ↔ value x < value y := by
  rw [lt_iff (n := x.num) (d := x.den) (m := y.num) (f := y.den)
    ⟨hx,hx,rfl⟩ ⟨hy,hy,rfl⟩]
  rw [value_eq_div,value_eq_div]
  have bp := Rat.natCast_pos.mpr hx
  have dp := Rat.natCast_pos.mpr hy
  rw [← Rat.mul_lt_mul_right (Rat.mul_pos bp dp)]
  have left : (x.num : Rat) / x.den * ((x.den : Rat) * y.den) = (x.num : Rat) * y.den := by
    rw [← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt bp)]
  have right : (y.num : Rat) / y.den * ((x.den : Rat) * y.den) = (y.num : Rat) * x.den := by
    rw [Rat.mul_comm (x.den : Rat) (y.den : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt dp)]
  rw [left,right,← Rat.natCast_mul,← Rat.natCast_mul,Rat.natCast_lt_natCast]

/-- The exact ordered product used in the abundance lemmas. -/
def ratProduct : List Fraction → Rat
  | [] => 1
  | x :: xs => value x * ratProduct xs

theorem value_product (xs : List Fraction) (pos : ∀ x ∈ xs, 0 < x.den) :
    value (product xs) = ratProduct xs := by
  rw [value_eq_mkRat (product_rep xs pos)]
  induction xs with
  | nil => decide +kernel
  | cons x xs ih =>
    have h := ih (fun y hy => pos y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.prod_cons, ratProduct, ← h, value, Rat.mkRat_mul_mkRat, Int.natCast_mul]

end WitegForest.Fraction
