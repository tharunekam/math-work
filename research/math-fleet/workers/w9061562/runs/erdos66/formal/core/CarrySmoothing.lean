import Init

namespace Erdos66.Carry

/-- Sum f(v), f(v-1), ..., f(v-(n-1)). -/
def row (f : Int → Int) (v : Int) : Nat → Int
  | 0 => 0
  | k+1 => row f v k + f (v-(k:Int))

def box (f : Int → Int) (v : Int) (a b : Nat) := row (fun t => row f t b) v a

theorem row_difference (f : Int → Int) (v : Int) (n : Nat) :
    row f v n - row f (v-1) n = f v - f (v-(n:Int)) := by
  induction n with
  | zero => simp [row]
  | succ k ih =>
    simp only [row, Int.natCast_succ]
    have h : v-1-(k:Int) = v-((k:Int)+1) := by omega
    rw [h]
    omega

theorem row_bounds (f : Int → Int) (B : Int) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ B)
    (v : Int) (n : Nat) : 0 ≤ row f v n ∧ row f v n ≤ (n:Int)*B := by
  induction n with
  | zero => simp [row]
  | succ k ih =>
    have h := hf (v-(k:Int))
    simp only [row, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

private theorem box_bound_first (f : Int → Int) (B : Int) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ B)
    (v : Int) (a b : Nat) :
    -((a:Int)*B) ≤ box f v a b - box f (v-1) a b ∧
      box f v a b - box f (v-1) a b ≤ (a:Int)*B := by
  induction a with
  | zero => simp [box, row]
  | succ k ih =>
    have h := row_difference f (v-(k:Int)) b
    have h1 := hf (v-(k:Int))
    have h2 := hf (v-(k:Int)-(b:Int))
    have h3 : v-1-(k:Int) = v-(k:Int)-1 := by omega
    change -((((k+1:Nat):Int))*B) ≤
        box f v k b + row f (v-(k:Int)) b -
          (box f (v-1) k b + row f (v-1-(k:Int)) b) ∧ _
    simp only [box, row, Int.natCast_succ, Int.add_mul, Int.one_mul, h3] at *
    omega

/-- Shifting an a-by-b rectangle by one changes a sum of bounded fiber
counts by at most B times the shorter side, independent of the area. -/
theorem smoothed_carry (f : Int → Int) (B : Int) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ B)
    (v : Int) (a b : Nat) :
    -(((min a b : Nat):Int)*B) ≤ box f v a b - box f (v-1) a b ∧
      box f v a b - box f (v-1) a b ≤ ((min a b : Nat):Int)*B := by
  by_cases ha : a ≤ b
  · rw [Nat.min_eq_left ha]
    exact box_bound_first f B hf v a b
  · rw [Nat.min_eq_right (by omega : b ≤ a)]
    have h := row_difference (fun t => row f t b) v a
    have h1 := row_bounds f B hf v b
    have h2 := row_bounds f B hf (v-(a:Int)) b
    unfold box
    omega

end Erdos66.Carry

#print axioms Erdos66.Carry.smoothed_carry
