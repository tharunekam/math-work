import Mathlib

namespace W122.B6Vieta

def c (b : ℤ) := 576*b^3 + 432*b^2 + 105*b + 8
def F (b x : ℤ) := (b*x+1)*(c b*x+1)
def A (b x : ℤ) := 24*x*b^2 + (9*x+12)*b
def H (b x : ℤ) := 2*A b x+x+9
def q (b : ℤ) := 4*b+1
def X (b : ℤ) := 576*b^2+240*b+28
def M (b : ℤ) := 72*b^2+54*b+13
def nextB (b y : ℤ) := 9809*y+665857*b+138720
def nextY (b y : ℤ) := 665857*y+941664*(48*b+10)

theorem upper_gap (b x : ℤ) :
    H b x ^ 2-4*F b x = q b*x^2-(13*q b+1)*x+(6*q b+3)^2-4 := by
  unfold H F A c q
  ring

theorem upper_positive_identity (q x : ℤ) :
    4*q*(q*x^2-(13*q+1)*x+(6*q+3)^2-4) =
      (2*q*x-13*q-1)^2+144*q^3-25*q^2-6*q-1 := by ring

theorem even_lower_gap (b x : ℤ) :
    4*F b x-(2*A b x+x+8)^2 = (x-6)*q b*(24*b+10-x) := by
  unfold F c A q
  ring

theorem odd_lower_gap (b x : ℤ) :
    4*F b x-(2*A b x+x+7)^2 = (x-3)*(q b*(48*b+16-x)-1) := by
  unfold F c A q
  ring

theorem first_small (b : ℤ) : F b 1-(24*b^2+21*b+2)^2=30*b+5 := by
  unfold F c
  ring

theorem second_small (b : ℤ) : F b 2-(48*b^2+30*b+4)^2=4*b+1 := by
  unfold F c
  ring

theorem fourth_small (b : ℤ) : F b 4-(96*b^2+48*b+5)^2=144*b^2+72*b+8 := by
  unfold F c
  ring

def conic (q x n : ℤ) :=
  q*x^2-(6*n*q^2+(13-3*n)*q+1-n)*x+(6*q+3-n)^2-4

theorem conic_lift (b x y : ℤ) :
    conic (q b) x (H b x-2*y)=4*(y^2-F b x) := by
  unfold conic q H A F c
  ring

theorem conic_reflection (q x n : ℤ) :
    conic q x ((6*q^2-3*q-1)*x+12*q+6-n)=conic q x n := by
  unfold conic
  ring

theorem conic_k (q x n : ℤ) :
    q*x*(6*n*q+13-3*n-x) =
      (n-1)*x+(6*q+3-n)^2-4-conic q x n := by
  unfold conic
  ring

theorem bounded_indices (q n k : ℤ) :
    -conic q (6*n*q+13-3*n-k) n =
      6*(n*k-6)*q^2+(13*k-3*n*k-k^2-6*n^2+18*n-36)*q+(n-1)*(2*n+k-8) := by
  unfold conic
  ring

theorem quadratic_first (b : ℤ) : b*X b+1=q b*(12*b+1)^2 := by
  unfold X q
  ring

theorem quadratic_second (b : ℤ) : c b*X b+1=9*(q b)^3*(24*b+5)^2 := by
  unfold X q c
  ring

theorem quadratic_eight (b : ℤ) : 8*X b+1=2*(48*b+10)^2+25 := by
  unfold X
  ring

theorem quadratic_square (b y : ℤ) (hy : y^2=2*(48*b+10)^2+25) :
    (8*X b+1)*(b*X b+1)*(c b*X b+1)=(3*y*(q b)^2*(12*b+1)*(24*b+5))^2 := by
  rw [quadratic_first, quadratic_second, quadratic_eight, ← hy]
  ring

theorem distinct_regular (b : ℤ) : X b-M b=504*b^2+186*b+15 := by
  unfold X M
  ring

theorem pell_step (b y : ℤ) :
    (nextY b y)^2-2*(48*nextB b y+10)^2=y^2-2*(48*b+10)^2 := by
  unfold nextY nextB
  ring

theorem initial_pell : (15:ℤ)^2-2*(48*0+10)^2=25 := by norm_num

def sequence : ℕ → ℤ × ℤ
  | 0 => (0,15)
  | n+1 => (nextB (sequence n).1 (sequence n).2, nextY (sequence n).1 (sequence n).2)

theorem sequence_norm (n : ℕ) :
    (sequence n).2^2-2*(48*(sequence n).1+10)^2=25 := by
  induction n with
  | zero => exact initial_pell
  | succ n ih =>
    change (nextY (sequence n).1 (sequence n).2)^2 -
      2*(48*nextB (sequence n).1 (sequence n).2+10)^2=25
    rw [pell_step, ih]

theorem sequence_square (n : ℕ) :
    let b := (sequence n).1
    (8*X b+1)*(b*X b+1)*(c b*X b+1) =
      (3*(sequence n).2*(q b)^2*(12*b+1)*(24*b+5))^2 := by
  dsimp only
  apply quadratic_square
  linarith [sequence_norm n]

end W122.B6Vieta
