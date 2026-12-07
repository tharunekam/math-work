module
public import Init

@[expose] public section

/-! Exact pointwise arithmetic for the two-radius argument.

The natural-number statement is homogeneous under simultaneously scaling
x, b, t by a common denominator and y, c by its square. The last estimate
also permits either positive weight to be scaled by a common denominator.
All sums in this file are finite. -/

namespace TwoRadiusAlgebra

def gap (a b : Nat) : Nat := (a - b) + (b - a)

theorem sumSquares_le_squareSum (xs : List Nat) :
    (xs.map (fun x => x*x)).sum ≤ xs.sum * xs.sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
    omega

private theorem square_near (b x t e : Nat) (hbx : b ≤ x)
    (hxt : x ≤ t) (hxe : x ≤ b + e) :
    x*x ≤ b*b + (t+t)*e := by
  let a := x-b
  have ha : b+a = x := by dsimp [a]; omega
  have hae : a ≤ e := by dsimp [a]; omega
  have hsum : b + (b+a) ≤ t+t := by omega
  have hprod := Nat.mul_le_mul hsum hae
  calc
    x*x = (b+a)*(b+a) := by rw [ha]
    _ = b*b + (b+(b+a))*a := by
      simp only [Nat.add_mul, Nat.mul_add]
      ac_rfl
    _ ≤ b*b + (t+t)*e := by omega

theorem mismatch (b c x y t : Nat) (hy : y ≤ x*x) (hc : c ≤ t*t) :
    c-b*b ≤ gap y c + (t+t)*gap x b := by
  have he : x ≤ b + gap x b := by unfold gap; omega
  have hf : c ≤ y + gap y c := by unfold gap; omega
  by_cases htb : t ≤ b
  · have hm := Nat.mul_le_mul htb htb
    omega
  by_cases hxt : x ≤ t
  · by_cases hbx : b ≤ x
    · have hm := square_near b x t (gap x b) hbx hxt he
      omega
    · have hxb : x ≤ b := by omega
      have hm := Nat.mul_le_mul hxb hxb
      omega
  · have hbt : b ≤ t := by omega
    have hte : t ≤ b + gap x b := by omega
    have hm := square_near b t t (gap x b) hbt (Nat.le_refl _) hte
    omega

private theorem product_twice_le_squares (a b : Nat) :
    a*b + a*b ≤ a*a + b*b := by
  have ordered (j k : Nat) (h : j ≤ k) : j*k + j*k ≤ j*j + k*k := by
    have hk : j + (k-j) = k := by omega
    generalize hd : k-j = d at hk
    subst k
    simp only [Nat.mul_add, Nat.add_mul]
    have hs : d*j = j*d := Nat.mul_comm d j
    omega
  by_cases h : a ≤ b
  · exact ordered a b h
  · have h' : b ≤ a := by omega
    simpa only [Nat.mul_comm b a, Nat.add_comm (b*b) (a*a)] using ordered b a h'

/-- Weighted Cauchy-Schwarz with the two weight denominators cleared. -/
theorem weightedCauchy (p q w e f : Nat) :
    p*q*((w*e+f)*(w*e+f)) ≤ (w*w*q+p)*(p*e*e+q*f*f) := by
  have h := product_twice_le_squares (p*e) (w*q*f)
  simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm] at h ⊢
  omega

/-- The positive part of the defect is controlled at both radii. -/
theorem twoRadius (p q b c x y t : Nat) (hy : y ≤ x*x) (hc : c ≤ t*t) :
    p*q*((c-b*b)*(c-b*b)) ≤
      ((t+t)*(t+t)*q+p) *
        (p*gap x b*gap x b + q*gap y c*gap y c) := by
  have h := mismatch b c x y t hy hc
  have h' : c-b*b ≤ (t+t)*gap x b + gap y c := by omega
  exact Nat.le_trans (Nat.mul_le_mul_left (p*q) (Nat.mul_le_mul h' h'))
    (weightedCauchy p q (t+t) (gap x b) (gap y c))

#print axioms sumSquares_le_squareSum
#print axioms mismatch
#print axioms weightedCauchy
#print axioms twoRadius

end TwoRadiusAlgebra
