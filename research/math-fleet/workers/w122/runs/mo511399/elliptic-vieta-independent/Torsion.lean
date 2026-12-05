import Init

namespace MO511399.Torsion

def cubic (i j l x : Int) : Int := (1+i*x)*(1+j*x)*(1+l*x)
def derivative (i j l x : Int) : Int :=
  i*(1+j*x)*(1+l*x)+j*(1+i*x)*(1+l*x)+l*(1+i*x)*(1+j*x)

def obstruction (i j l u v : Int) : Int :=
  j+l + (u+v)*j*l + i*(u*v*(j*l)-1)

theorem obstruction_positive {i j l u v : Int}
    (hi : 0<i) (hj : 0<j) (hl : 0<l) (hu : 0<u) (hv : 0<v) :
    0 < obstruction i j l u v := by
  have h₁ := Int.mul_pos (Int.mul_pos hu hv) (Int.mul_pos hj hl)
  have h₂ := Int.mul_nonneg (Int.le_of_lt hi) (show 0 ≤ u*v*(j*l)-1 by omega)
  have h₃ := Int.mul_pos (Int.mul_pos (show 0 < u+v by omega) hj) hl
  unfold obstruction
  omega

theorem translation_identity (i j l u v : Int) :
    j*l*(1+i*u)*(1+i*v)-(i-j)*(i-l) = i*obstruction i j l u v := by
  unfold obstruction
  grind

theorem positive_marks_separate {i j l u v : Int}
    (hi : 0<i) (hj : 0<j) (hl : 0<l) (hu : 0<u) (hv : 0<v) :
    (i-j)*(i-l) < j*l*(1+i*u)*(1+i*v) := by
  have h := Int.mul_pos hi (obstruction_positive hi hj hl hu hv)
  rw [← translation_identity] at h
  omega

theorem slope_identity (i j l u v : Int) :
    cubic i j l u*(1+i*v)^2-cubic i j l v*(1+i*u)^2 =
      (u-v)*(1+i*u)*(1+i*v)*obstruction i j l u v := by
  unfold cubic obstruction
  grind

theorem secant_impossible {i j l u v y z : Int}
    (hi : 0<i) (hj : 0<j) (hl : 0<l) (hu : 0<u) (hv : 0<v)
    (hne : u ≠ v) (hy : y^2 = cubic i j l u) (hz : z^2 = cubic i j l v) :
    y*(1+i*v) ≠ z*(1+i*u) := by
  intro heq
  have hq : cubic i j l u*(1+i*v)^2-cubic i j l v*(1+i*u)^2=0 := by
    rw [← hy,← hz]
    have ht := congrArg (fun w : Int => w^2) heq
    grind
  rw [slope_identity] at hq
  have ha := Int.mul_pos hi hu
  have hb := Int.mul_pos hi hv
  have ho := obstruction_positive hi hj hl hu hv
  simp only [Int.mul_eq_zero] at hq
  omega

theorem tangent_identity (i j l u : Int) :
    derivative i j l u*(1+i*u)-2*i*cubic i j l u =
      (1+i*u)*obstruction i j l u u := by
  unfold cubic derivative obstruction
  grind

theorem tangent_impossible {i j l u : Int}
    (hi : 0<i) (hj : 0<j) (hl : 0<l) (hu : 0<u) :
    2*i*cubic i j l u < derivative i j l u*(1+i*u) := by
  have hp := Int.mul_pos hi hu
  have h := Int.mul_pos (show 0 < 1+i*u by omega) (obstruction_positive hi hj hl hu hu)
  rw [← tangent_identity] at h
  omega

#print axioms positive_marks_separate
#print axioms secant_impossible
#print axioms tangent_impossible
end MO511399.Torsion
