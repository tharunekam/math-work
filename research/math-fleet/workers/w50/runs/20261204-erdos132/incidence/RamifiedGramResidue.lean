import RamifiedChord

namespace Erdos132.RamifiedPinned

variable {p : ℕ} [Fact p.Prime]

/-- The Gram determinant divided by the cube of the common squared radius,
using twice the ordinary inner products and the three chord deviations. -/
def reducedGram (a b c : ℚ) : ℚ :=
  8+2*(a-2)*(b-2)*(c-2)-2*(a-2)^2-2*(b-2)^2-2*(c-2)^2

private theorem integral_add {x y : ℚ} (hx : padicNorm p x ≤ 1) (hy : padicNorm p y ≤ 1) :
    padicNorm p (x+y) ≤ 1 := padicNorm.nonarchimedean.trans (max_le hx hy)

private theorem integral_sub {x y : ℚ} (hx : padicNorm p x ≤ 1) (hy : padicNorm p y ≤ 1) :
    padicNorm p (x-y) ≤ 1 := padicNorm.sub.trans (max_le hx hy)

private theorem integral_mul {x y : ℚ} (hx : padicNorm p x ≤ 1) (hy : padicNorm p y ≤ 1) :
    padicNorm p (x*y) ≤ 1 := by
  rw [padicNorm.mul]
  calc
    _ ≤ padicNorm p x*1 := mul_le_mul_of_nonneg_left hy (padicNorm.nonneg _)
    _ ≤ _ := by simpa using hx

private theorem small_mul {x y : ℚ} (hx : padicNorm p x < 1) (hy : padicNorm p y ≤ 1) :
    padicNorm p (x*y) < 1 := by
  rw [padicNorm.mul]
  calc
    _ ≤ padicNorm p x*1 := mul_le_mul_of_nonneg_left hy (padicNorm.nonneg _)
    _ < _ := by simpa using hx

private theorem small_add {x y : ℚ} (hx : padicNorm p x < 1) (hy : padicNorm p y < 1) :
    padicNorm p (x+y) < 1 := padicNorm.nonarchimedean.trans_lt (max_lt hx hy)

/-- A normalized planar Gram matrix with three diagonals 2 and three
off-diagonals congruent to −2 would have determinant −32 modulo odd p. -/
theorem gram_not_small (hp : 2 < p) (a b c : ℚ)
    (ha : padicNorm p a<1) (hb : padicNorm p b<1) (hc : padicNorm p c<1) :
    reducedGram a b c ≠ 0 := by
  intro zero
  have n2 : padicNorm p (2 : ℚ)=1 :=
    (padicNorm.nat_eq_one_iff (p:=p) 2).mpr (prime_not_dvd_two hp)
  have n32 : padicNorm p (32 : ℚ)=1 := by
    rw [show (32 : ℚ)=2*(2*(2*(2*2))) by norm_num]
    simp only [padicNorm.mul,n2,one_mul]
  have b2 : padicNorm p (2 : ℚ)≤1 := n2.le
  have b4 : padicNorm p (4 : ℚ)≤1 := padicNorm.of_nat 4
  have b16 : padicNorm p (16 : ℚ)≤1 := padicNorm.of_nat 16
  let A := 16-2*a-4*b-4*c+2*b*c
  let B := 16-2*b-4*c
  let C := 16-2*c
  have aa : padicNorm p A ≤ 1 := integral_add
    (integral_sub (integral_sub (integral_sub b16 (integral_mul b2 ha.le))
      (integral_mul b4 hb.le)) (integral_mul b4 hc.le))
    (integral_mul (integral_mul b2 hb.le) hc.le)
  have bb : padicNorm p B ≤ 1 :=
    integral_sub (integral_sub b16 (integral_mul b2 hb.le)) (integral_mul b4 hc.le)
  have cc : padicNorm p C ≤ 1 := integral_sub b16 (integral_mul b2 hc.le)
  have total := small_add (small_add (small_mul ha aa) (small_mul hb bb)) (small_mul hc cc)
  have eq : (32 : ℚ)=a*A+b*B+c*C := by
    dsimp [A,B,C]
    unfold reducedGram at zero
    linear_combination -zero
  rw [←eq,n32] at total
  exact (lt_irrefl 1) total

end Erdos132.RamifiedPinned

#print axioms Erdos132.RamifiedPinned.gram_not_small
