import Init
namespace SixInputs.PolynomialFour

def row (x : Int) : List Nat → Int
  | [] => 0
  | n :: ns => (n:Int)+x*row x ns

def matrix (x y : Int) : List (List Nat) → Int
  | [] => 0
  | cs :: rest => row x cs + y*matrix x y rest

theorem row_nonneg (x : Int) (h:0≤x) (cs:List Nat) : 0≤row x cs := by
  induction cs with
  | nil => change (0:Int)≤0; omega
  | cons c cs ih =>
    change 0≤(c:Int)+x*row x cs
    exact Int.add_nonneg (by omega) (Int.mul_nonneg h ih)

theorem matrix_nonneg (x y : Int) (hx:0≤x) (hy:0≤y) (cs:List (List Nat)) : 0≤matrix x y cs := by
  induction cs with
  | nil => change (0:Int)≤0; omega
  | cons c cs ih => exact Int.add_nonneg (row_nonneg x hx c) (Int.mul_nonneg hy ih)


def sad (x z:Int) := (1+(z+2)*x)*(1+(z+1)*(z^3+3*z^2+2*z-1)*x)
def andr (x z:Int) := (1+(z^2-3*z+1)*x)*(1+(z^3-7*z^2+13*z-3)*x)
def U (x z:Int) := 8*x^2*z^3+(24*x^2+4*x)*z^2+(16*x^2+4*x-1)*z-4*x^2+1
def V (x z:Int) := 2*x*z^3-10*x*z^2+(10*x+1)*z+x-1

theorem sadLower (x z:Int) (hx:3≤x) (hz:2*x≤z) : 0<64*x^2*z*sad x z-(U x z)^2 := by
  have eqn : 64*x^2*z*sad x z-(U x z)^2 = 1+matrix (x-3) (z-2*x) [[41374, 65164, 41028, 12912, 2032, 128], [12278, 15684, 7512, 1600, 128], [1007, 960, 304, 32], [24, 8]] := by
    simp only [matrix,row,sad,U]
    grind only
  have := matrix_nonneg (x-3) (z-2*x) (by omega) (by omega) [[41374, 65164, 41028, 12912, 2032, 128], [12278, 15684, 7512, 1600, 128], [1007, 960, 304, 32], [24, 8]]
  omega

theorem sadUpper (x z:Int) (hx:3≤x) (hz:2*x≤z) : 0<(U x z+1)^2-64*x^2*z*sad x z := by
  have eqn : (U x z+1)^2-64*x^2*z*sad x z = 1+matrix (x-3) (z-2*x) [[7935, 10048, 4772, 1008, 80], [9056, 10628, 4648, 896, 64], [2041, 1928, 608, 64], [120, 88, 16]] := by
    simp only [matrix,row,sad,U]
    grind only
  have := matrix_nonneg (x-3) (z-2*x) (by omega) (by omega) [[7935, 10048, 4772, 1008, 80], [9056, 10628, 4648, 896, 64], [2041, 1928, 608, 64], [120, 88, 16]]
  omega

theorem andLower (x z:Int) (hx:3≤x) (hz:3*x≤z) : 0<4*z*andr x z-(V x z)^2 := by
  have eqn : 4*z*andr x z-(V x z)^2 = 1+matrix (x-3) (z-3*x) [[3478, 5324, 3044, 768, 72], [1026, 1108, 400, 48], [71, 48, 8]] := by
    simp only [matrix,row,andr,V]
    grind only
  have := matrix_nonneg (x-3) (z-3*x) (by omega) (by omega) [[3478, 5324, 3044, 768, 72], [1026, 1108, 400, 48], [71, 48, 8]]
  omega

theorem andUpper (x z:Int) (hx:3≤x) (hz:3*x≤z) : 0<(V x z+1)^2-4*z*andr x z := by
  have eqn : (V x z+1)^2-4*z*andr x z = 1+matrix (x-3) (z-3*x) [[971, 1848, 1228, 348, 36], [872, 1108, 452, 60], [193, 148, 28], [12, 4]] := by
    simp only [matrix,row,andr,V]
    grind only
  have := matrix_nonneg (x-3) (z-3*x) (by omega) (by omega) [[971, 1848, 1228, 348, 36], [872, 1108, 452, 60], [193, 148, 28], [12, 4]]
  omega

theorem no_between (a b : Int) (lo:a^2<b^2) (hi:b^2<(a+1)^2) : False := by
  by_cases pos: 0≤b
  · by_cases h:a<b
    · have := Int.mul_nonneg (show 0≤b-(a+1) by omega) (show 0≤b+(a+1) by
        by_cases neg:a+1< -b
        · have := Int.mul_nonneg (show 0≤-a-b by omega) (show 0≤b-a by omega); grind
        · omega)
      grind
    · have := Int.mul_nonneg (show 0≤a-b by omega) (show 0≤a+b by omega); grind
  · by_cases h:a< -b
    · have h₁ : 0≤ -b-(a+1) := by omega
      have h₂ : 0≤ -b+(a+1) := by
        by_cases neg:a+1<b
        · have := Int.mul_nonneg (show 0≤b-a by omega) (show 0≤-b-a by omega); grind
        · omega
      have := Int.mul_nonneg h₁ h₂
      grind
    · have := Int.mul_nonneg (show 0≤a+b by omega) (show 0≤a-b by omega); grind

theorem sad_bound (x k y:Int) (hx:3≤x) (h:sad x (k^2)=y^2) : k^2<2*x := by
  apply Classical.byContradiction; intro bad
  have lo:=sadLower x (k^2) hx (by omega)
  have hi:=sadUpper x (k^2) hx (by omega)
  rw [h] at lo hi
  have e : (8*x*k*y)^2=64*x^2*k^2*y^2 := by grind
  exact no_between (U x (k^2)) (8*x*k*y) (by grind only) (by grind only)

theorem and_bound (x k y:Int) (hx:3≤x) (h:andr x (k^2)=y^2) : k^2<3*x := by
  apply Classical.byContradiction; intro bad
  have lo:=andLower x (k^2) hx (by omega)
  have hi:=andUpper x (k^2) hx (by omega)
  rw [h] at lo hi
  have e : (2*k*y)^2=4*k^2*y^2 := by grind
  exact no_between (V x (k^2)) (2*k*y) (by grind only) (by grind only)
#print axioms sad_bound
#print axioms and_bound
end SixInputs.PolynomialFour
