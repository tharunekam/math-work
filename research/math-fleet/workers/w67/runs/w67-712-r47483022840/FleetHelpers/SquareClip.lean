prelude
import FleetHelpers.SquareCell

namespace FleetHelpers.SquarePolar

def clip (t x : Int) := if x≤t then x else t
def pos (x : Int) := if 0≤x then x else 0
private theorem keep {x : Int} (h : 0≤x) : pos x=x := if_pos h
private theorem drop {x : Int} (h : ¬0≤x) : pos x=0 := if_neg h
private theorem positive (x : Int) : 0≤pos x := by unfold pos; split <;> omega
def cube (x : Int) := x*x*x
def sq (x : Int) := x*x

private theorem clipped (t x : Int) (ht : 0≤t) (hx : 0≤x) :
    0≤clip t x ∧ clip t x≤t ∧ clip t x≤x := by
  unfold clip
  split <;> omega

private theorem shift (t x : Int) : t-clip t x = pos (t-x) := by
  unfold clip pos
  split <;> split <;> omega

private theorem tail_clip (t a b c d : Int) (ht : 0≤t)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    pos (t-clip t a-clip t b-clip t c-clip t d) = pos (t-a-b-c-d) := by
  unfold clip pos
  split <;> split <;> split <;> split <;> split <;> first | rfl | split <;> omega

private theorem term_le (t x y : Int) (ht : 0≤t) (hx : 0≤x) :
    (clip t x)*(t-clip t y)*(t-clip t y) ≤ x*sq (pos (t-y)) := by
  rw [shift,sq,Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_right (clipped t x ht hx).2.2 (Int.mul_nonneg (positive _) (positive _))

private theorem censored (t a b d : Int) (ht : 0≤t) (ha : 0≤a) (hb : 0≤b) (hd : 0≤d) :
    (6:Int)*clip t a*clip t b*clip t d ≤ 6*a*b*d := by
  have A := clipped t a ht ha
  have B := clipped t b ht hb
  have D := clipped t d ht hd
  have m := Int.mul_le_mul_of_nonneg_left A.2.2 (show (0:Int)≤6 by decide)
  have n := Int.mul_le_mul_of_nonneg_right m B.1
  have nn := Int.mul_le_mul_of_nonneg_left B.2.2 (Int.mul_nonneg (show (0:Int)≤6 by decide) ha)
  have r := Int.mul_le_mul_of_nonneg_right (Int.le_trans n nn) D.1
  have rr := Int.mul_le_mul_of_nonneg_left D.2.2 (Int.mul_nonneg (Int.mul_nonneg (show (0:Int)≤6 by decide) ha) hb)
  exact Int.le_trans r rr

theorem score_identity (t a b c d : Int) :
  cubeScore 6 ⟨t,a,b,c,d⟩ =
    3*(a*(t-b)*(t-b)+b*(t-c)*(t-c)+c*(t-d)*(t-d)+d*(t-a)*(t-a))+
    6*a*b*d-cube t+cube (pos (t-a-b-c-d)) := by
  by_cases h : a+b+c+d≤t
  · have yes : 0≤t-a-b-c-d := by omega
    rw [keep yes]
    simp [cubeScore,raw,cell,cube,h]
  · have no : ¬0≤t-a-b-c-d := by omega
    rw [drop no]
    simp [cubeScore,raw,cell,cube,h]

/-- The checked unit cube controls every choice of nonnegative masses and every threshold. -/
theorem rectangle_of_cube
    (unit : ∀ t a b c d : Int, 0≤a → 0≤b → 0≤c → 0≤d → a≤t → b≤t → c≤t → d≤t →
      0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (t a b c d : Int) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    cube (pos t)-cube (pos (t-a-b-c-d)) ≤
      3*(a*sq (pos (t-b))+b*sq (pos (t-c))+c*sq (pos (t-d))+d*sq (pos (t-a)))+
      6*a*b*d := by
  by_cases ht : 0≤t
  · have A := clipped t a ht ha
    have B := clipped t b ht hb
    have C := clipped t c ht hc
    have D := clipped t d ht hd
    have H := unit t _ _ _ _ A.1 B.1 C.1 D.1 A.2.1 B.2.1 C.2.1 D.2.1
    rw [score_identity,tail_clip t a b c d ht ha hb hc hd] at H
    have x := term_le t a b ht ha
    have y := term_le t b c ht hb
    have z := term_le t c d ht hc
    have w := term_le t d a ht hd
    have m := censored t a b d ht ha hb hd
    rw [keep ht]
    omega
  · have nz (x : Int) (hx : 0≤x) : pos (t-x)=0 := by
      have : ¬0≤t-x := by omega
      exact drop this
    have zz : pos (t-a-b-c-d)=0 := by
      have : ¬0≤t-a-b-c-d := by omega
      exact drop this
    have prod := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (show (0:Int)≤6 by decide) ha) hb) hd
    rw [drop ht,zz,nz b hb,nz c hc,nz d hd,nz a ha]
    simpa [cube,sq] using prod

#print axioms rectangle_of_cube
end FleetHelpers.SquarePolar
