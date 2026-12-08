prelude
import Support26407ChainGeometry

/-! The off-rectangle allowance for a nonempty anchor product at a leaf. -/
namespace Support26407ChainRectangle
open Force8191Euler Support26407PackingMass Support26407PackingCosts Support26407ChainGeometry

/-- Minimality complements the covering property of the rounded integer cost. -/
theorem ceil_le_of_cover {n d u : Nat} (hd : 0 < d) (covered : n ≤ d*u) :
    ceilUnits n d ≤ u := by
  have upper : n+d-1 < (u+1)*d := by
    rw [Nat.add_one_mul, Nat.mul_comm u d]
    omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).2 upper)

/-- For an actual leaf of at least three, every positive d ≤ q+1 may
replace the root denominator at a cost of doubling the numerator. -/
theorem leaf_denominator {outside : List Nat} {q d : Nat} {later : List Nat}
    (hq : 2 < q) (hd : 0 < d) (small : d ≤ q+1)
    (inside : q::later ⊆ outside) (steps : SupplierSteps q later) :
    mass (cost outside) (q::later) ≤ ceilUnits (4*L) d * denominator outside := by
  let u := ceilUnits (4*L) d
  have comp : d ≤ 2*(q-1) := by omega
  have lhs : 4*L ≤ (2*(q-1))*u :=
    Nat.le_trans (ceil_cover (4*L) hd) (Nat.mul_le_mul_right _ comp)
  have costCap : 2*L ≤ (q-1)*u := by
    rw [Nat.mul_assoc] at lhs
    omega
  have ceiling := ceil_le_of_cover (d:=q-1) (by omega) costCap
  exact Nat.le_trans (unrestricted (by omega : 1 < q) inside steps)
    (Nat.mul_le_mul_right _ ceiling)

/-- The original maximum for a leaf outside the exponent rectangle. The
case a>A contributes the binary term, and b≥B contributes the 41 term. -/
theorem off_rectangle {outside : List Nat} {q t a b A B : Nat} {later : List Nat}
    (anchor : 1 < t) (even_exp : 0 < a) (form : q+1 = 2^a*41^b*t)
    (beyond : A < a ∨ B ≤ b) (inside : q::later ⊆ outside) (steps : SupplierSteps q later) :
    mass (cost outside) (q::later) ≤
      max (ceilUnits (4*L) (2^(A+1)*t)) (ceilUnits (4*L) (2*41^B*t)) * denominator outside := by
  have two : 2 ≤ 2^a := Nat.pow_le_pow_right (n:=2) (by decide) even_exp
  have h41 : 0 < 41^b := Nat.pow_pos_iff.mpr (Or.inl (by decide))
  have product : 2 ≤ 2^a*41^b := Nat.le_trans two (Nat.le_mul_of_pos_right _ h41)
  have lower := Nat.mul_le_mul product (show 2 ≤ t from anchor)
  have hq : 2 < q := by omega
  have ht : 0 < t := by omega
  rcases beyond with ha | hb
  · have powLe := Nat.pow_le_pow_right (n:=2) (by decide) ha
    have denominatorLe : 2^(A+1)*t ≤ q+1 := by
      rw [form]
      exact Nat.mul_le_mul_right _ (Nat.le_trans powLe (Nat.le_mul_of_pos_right _ h41))
    have pos : 0 < 2^(A+1)*t := Nat.mul_pos (Nat.pow_pos_iff.mpr (Or.inl (by decide))) ht
    exact Nat.le_trans (leaf_denominator hq pos denominatorLe inside steps)
      (Nat.mul_le_mul_right _ (Nat.le_max_left ..))
  · have powLe := Nat.pow_le_pow_right (n:=41) (by decide) hb
    have denominatorLe : 2*41^B*t ≤ q+1 := by
      rw [form]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul two powLe)
    have pos : 0 < 2*41^B*t :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos_iff.mpr (Or.inl (by decide)))) ht
    exact Nat.le_trans (leaf_denominator hq pos denominatorLe inside steps)
      (Nat.mul_le_mul_right _ (Nat.le_max_right ..))

#print axioms ceil_le_of_cover
#print axioms leaf_denominator
#print axioms off_rectangle
end Support26407ChainRectangle
