import Mathlib.Tactic

namespace Erdos77PaleyRankNine

section Polynomials
variable {R : Type*} [CommRing R]

def leftMinor (x y z : R) : R := 48-24*x-3*x*y+44*z-4*x*z-3*y*z-2*x*y*z
def rightMinor (x y z : R) : R := 48+44*x-3*x*y-24*z-4*x*z-3*y*z-2*x*y*z
def middleMinor (x y z : R) : R := 16+12*x-5*x*y-8*z+y*z
def ramifiedFirst (x y z : R) : R := -4*x+4*y+4*x*y-4*y*z
def ramifiedSecond (x y z : R) : R := 4*x-4*x*y+x*z+4*y*z-x*y*z

theorem diagonal_difference (x y z : R) :
    leftMinor x y z - rightMinor x y z = 68*(z-x) := by
  unfold leftMinor rightMinor
  ring

theorem uniform_quadratic (x : R) :
    middleMinor x x x = -4*(x^2-x-4) := by
  unfold middleMinor
  ring

end Polynomials

/-- Necessary scalar consequences of the three translated determinant equations. -/
theorem profile_of_stencils {K : Type*} [Field K] (hn : (68 : K) ≠ 0)
    (d : ℕ → K) (hp : ∀ n, d (n+17) = d n)
    (ha : ∀ n, leftMinor (d n) (d (n+1)) (d (n+2)) = 0)
    (hb : ∀ n, rightMinor (d n) (d (n+1)) (d (n+2)) = 0)
    (hc : ∀ n, middleMinor (d n) (d (n+1)) (d (n+2)) = 0) :
    (∀ n, d n = d 0) ∧ (d 0)^2-d 0-4 = 0 := by
  have step (n : ℕ) : d (n+2) = d n := by
    have h := diagonal_difference (d n) (d (n+1)) (d (n+2))
    rw [ha n, hb n, sub_self] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hn)
  have even (n t : ℕ) : d (n+2*t) = d n := by
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        d (n+2*(t+1)) = d ((n+2*t)+2) := by
          apply congrArg d
          omega
        _ = d (n+2*t) := step _
        _ = d n := ih
  have oneStep (n : ℕ) : d (n+1) = d n := by
    calc
      d (n+1) = d ((n+1)+17) := (hp _).symm
      _ = d (n+2*9) := by
          apply congrArg d
          omega
      _ = d n := even n 9
  have uniform (n : ℕ) : d n = d 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (oneStep n).trans ih
  have h := hc 0
  change middleMinor (d 0) (d 1) (d 2) = 0 at h
  rw [uniform 1, uniform 2, uniform_quadratic] at h
  have four : (4 : K) ≠ 0 := by
    intro hz
    apply hn
    calc (68 : K) = 17*4 := by norm_num
         _ = 0 := by rw [hz, mul_zero]
  exact ⟨uniform, (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr four)⟩

def correction (u v w : ℤ) : ℤ := 8*u+5*v+17*u*v+8*u*w+v*w+17*u*v*w

theorem ramification_identity (u v w : ℤ) :
    ramifiedFirst (9+17*u) (9+17*v) (9+17*w) -
    ramifiedSecond (9+17*u) (9+17*v) (9+17*w) = 612+289*correction u v w := by
  unfold ramifiedFirst ramifiedSecond correction
  ring

theorem no_rank_nine_lift_at_seventeen (u v w : ℤ) :
    ¬(289 : ℤ) ∣ (ramifiedFirst (9+17*u) (9+17*v) (9+17*w) -
      ramifiedSecond (9+17*u) (9+17*v) (9+17*w)) := by
  rintro ⟨a, ha⟩
  have bad : (289 : ℤ) ∣ 612 := by
    refine ⟨a-correction u v w, ?_⟩
    linear_combination ha - ramification_identity u v w
  norm_num at bad

end Erdos77PaleyRankNine

#print axioms Erdos77PaleyRankNine.diagonal_difference
#print axioms Erdos77PaleyRankNine.uniform_quadratic
#print axioms Erdos77PaleyRankNine.profile_of_stencils
#print axioms Erdos77PaleyRankNine.ramification_identity
#print axioms Erdos77PaleyRankNine.no_rank_nine_lift_at_seventeen
