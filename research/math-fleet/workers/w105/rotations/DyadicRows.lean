import Lean

namespace SunDyadic

private theorem sqres (x : Int) :
    (x % 2 = 0 ∧ (x*x % 8 = 0 ∨ x*x % 8 = 4)) ∨
    (x % 2 = 1 ∧ x*x % 8 = 1) := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨
      x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rw [Int.mul_emod]
  rcases h with h|h|h|h|h|h|h|h <;> rw [h] <;> omega

private theorem odd_mul (u x : Int) (hu : u % 2 = 1) : (u*x)%2 = x%2 := by
  rw [Int.mul_emod, hu, Int.one_mul, Int.emod_emod]

/-- A reduced dyadic unit row that evaluates integrally on an odd norm has denominator one. -/
theorem reduced_row_denominator (k : Nat) (a b c d x y z w : Int)
    (unit : a*a + b*b + c*c + d*d = 4^k)
    (reduced : k = 0 ∨ a%2 = 1 ∨ b%2 = 1 ∨ c%2 = 1 ∨ d%2 = 1)
    (odd : (x*x + y*y + z*z + w*w)%2 = 1)
    (integral : (2:Int)^k ∣ a*x + b*y + c*z + d*w) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rcases reduced with h|hr
    · contradiction
    have ra := sqres a
    have rb := sqres b
    have rc := sqres c
    have rd := sqres d
    cases k with
    | zero =>
      have u : a*a+b*b+c*c+d*d=4 := by simpa using unit
      have allodd : a%2=1 ∧ b%2=1 ∧ c%2=1 ∧ d%2=1 := by omega
      rcases allodd with ⟨ha,hb,hc,hd⟩
      have oa := odd_mul a x ha
      have ob := odd_mul b y hb
      have oc := odd_mul c z hc
      have od := odd_mul d w hd
      have rx := sqres x
      have ry := sqres y
      have rz := sqres z
      have rw' := sqres w
      have he : (2:Int) ∣ a*x+b*y+c*z+d*w := by simpa using integral
      omega
    | succ k =>
      have eight : (8:Int) ∣ 4^(k+2) := by
        refine ⟨2 * (4:Int)^k, ?_⟩
        rw [Int.pow_add]
        omega
      omega

private theorem small (v : Int) (h : v*v ≤ 1) : v = -1 ∨ v = 0 ∨ v = 1 := by
  by_cases hi : 2 ≤ v
  · have := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ v by omega)
    omega
  by_cases lo : v ≤ -2
  · have := Int.mul_le_mul_of_nonpos_left (show v ≤ 0 by omega) lo
    omega
  omega

/-- Exactly one entry is a signed unit and all the other entries vanish. -/
def SignedAxis (a b c d : Int) : Prop :=
  ((a = 1 ∨ a = -1) ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
  (a = 0 ∧ (b = 1 ∨ b = -1) ∧ c = 0 ∧ d = 0) ∨
  (a = 0 ∧ b = 0 ∧ (c = 1 ∨ c = -1) ∧ d = 0) ∨
  (a = 0 ∧ b = 0 ∧ c = 0 ∧ (d = 1 ∨ d = -1))

/-- Every reduced dyadic rational unit row with integral output on an odd shell
is one of the eight signed coordinate rows. Coordinates and row entries are signed. -/
theorem odd_shell_axis (k : Nat) (a b c d x y z w : Int)
    (unit : a*a + b*b + c*c + d*d = 4^k)
    (reduced : k = 0 ∨ a%2 = 1 ∨ b%2 = 1 ∨ c%2 = 1 ∨ d%2 = 1)
    (odd : (x*x + y*y + z*z + w*w)%2 = 1)
    (integral : (2:Int)^k ∣ a*x + b*y + c*z + d*w) :
    k = 0 ∧ SignedAxis a b c d := by
  obtain rfl := reduced_row_denominator k a b c d x y z w unit reduced odd integral
  refine ⟨rfl, ?_⟩
  simp only [Int.pow_zero] at unit
  have nn (v : Int) : 0 ≤ v*v := by simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using Int.sq_nonneg v
  have h₁ := nn a
  have h₂ := nn b
  have h₃ := nn c
  have h₄ := nn d
  have ha := small a (by omega)
  have hb := small b (by omega)
  have hc := small c (by omega)
  have hd := small d (by omega)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    simp_all [SignedAxis]

#print axioms reduced_row_denominator
#print axioms odd_shell_axis

end SunDyadic
