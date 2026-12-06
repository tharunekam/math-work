module
prelude
public import RectangleArithmetic
public import Init.Omega
public import Init.Data.Nat.Lemmas
@[expose] public section
namespace SunA154258.QuartetCore
open SunA154258.HardRectangle

theorem fstep (i : Nat) : fastFib (i+2) = fastFib i + fastFib (i+1) := rfl

theorem sum_pair (m n : Nat) :
    (fastFib (m+n+1) = fastFib m*fastFib n + fastFib (m+1)*fastFib (n+1)) ∧
    (fastFib (m+n+2) = fastFib m*fastFib (n+1) + fastFib (m+1)*fastFib (n+2)) := by
  induction n with
  | zero =>
    have h0 : fastFib 0 = 0 := rfl
    have h1 : fastFib 1 = 1 := rfl
    have h2 : fastFib 2 = 1 := rfl
    simp only [Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.mul_one,h0,h1,h2]
    exact ⟨True.intro, fstep m⟩
  | succ n ih =>
    constructor
    · exact ih.2
    · change fastFib (m+n+1)+fastFib (m+n+2) =
        fastFib m*(fastFib n+fastFib (n+1)) + fastFib (m+1)*(fastFib (n+1)+fastFib (n+2))
      rw [ih.1,ih.2]
      simp only [Nat.mul_add,Nat.add_assoc,Nat.add_left_comm]

theorem square_split (r : Nat) :
    fastFib (2*r+8) + fastFib (r+3)*fastFib (r+3) = fastFib (r+5)*fastFib (r+5) := by
  have sum := (sum_pair (r+3) (r+4)).1
  rw [show r+3+(r+4)+1=2*r+8 by omega] at sum
  rw [sum]
  change fastFib (r+3)*fastFib (r+4) + fastFib (r+4)*(fastFib (r+3)+fastFib (r+4)) +
    fastFib (r+3)*fastFib (r+3) =
    (fastFib (r+3)+fastFib (r+4))*(fastFib (r+3)+fastFib (r+4))
  simp only [Nat.mul_add,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem gap_algebra (a b : Nat) :
    (a+b)*(a+b) + (b+(a+b))*(b+(a+b)) + (b+(a+b))*(b+(a+b)) + (b+(a+b))*a =
    ((a+b)+(b+(a+b)))*((a+b)+(b+(a+b))) := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm b a]
  omega

theorem lower_gap (r : Nat) :
    fastFib (2*r+7) + fastFib (r+4)*fastFib (r+4) + fastFib (r+4)*fastFib (r+1)
    = fastFib (r+5)*fastFib (r+5) := by
  have sum := (sum_pair (r+3) (r+3)).1
  rw [show r+3+(r+3)+1=2*r+7 by omega] at sum
  rw [sum, fstep (r+3), fstep (r+2), fstep (r+1)]
  exact gap_algebra (fastFib (r+1)) (fastFib (r+2))

#print axioms lower_gap
#print axioms square_split
end SunA154258.QuartetCore
