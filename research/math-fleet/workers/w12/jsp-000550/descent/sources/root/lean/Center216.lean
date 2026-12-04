import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
set_option exponentiation.threshold 2048
namespace JSP000550.Center216

def row53 : Nat := 0x381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07
def row211 : Nat := 0x49249244924926492492249249224924932492491249249124924992492489249248924924c92492449249244924926492492249249224924932492491249249124924992492489249248924924c92492449249244924926492492249249224924932492491249249124924992492489249248924924c92492449249244924926492492249249224924932492491249249124924992492489249248924924c924924
def row479 : Nat := 0xb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d
def row617 : Nat := 0x7fc01ff000000000ff803fe00ff8000000007fc01ff007fc000000003fe00ff803fe000000001ff007fc01ff000000000ff803fe00ff8000000007fc01ff007fc000000003fe00ff803fe000000001ff007fc01ff000000000ff803fe00ff8000000007fc01ff007fc000000003fe00ff803fe000000001ff007fc01ff000000000ff803fe00ff8000000007fc01ff007fc000000003fe00ff803fe000000001ff
def row3 : Nat := 0x5095214548528614a12a284a90a2a429430a5095142548515214a185284a8a12a428a90a50c2942545095214548528614a12a284a90a2a429430a5095142548515214a185284a8a12a428a90a50c2942545095214548528614a12a284a90a2a429430a5095142548515214a185284a8a12a428a90a50c2942545095214548528614a12a284a90a2a429430a5095142548515214a185284a8a12a428a90a50c294254
theorem exact_finite_join : (row53 &&& row211 &&& row479 &&& row617 &&& row3) = 2^2 + 2^83 + 2^164 + 2^245 + 2^326 + 2^407 + 2^488 + 2^569 + 2^650 + 2^731 + 2^812 + 2^893 + 2^974 + 2^1055 + 2^1136 + 2^1217 := by decide
theorem lift216 {a b : ℤ} (h : a ≡ b [ZMOD 8]) (k : a ≡ b [ZMOD 27]) :
    a ≡ b [ZMOD 216] :=
  (Int.modEq_and_modEq_iff_modEq_mul (m:=8) (n:=27) (by decide)).mp ⟨h,k⟩
def F {R : Type*} [CommRing R] (t : R) : R := t*(t^2-1)*(t^2-4)
theorem overlap_factor {R : Type*} [CommRing R] (h : R) :
    F (8*h) - 2*F (7*h) = -6*h*(h^2-1)*(141*h^2-4) := by unfold F; ring

theorem center_congruence {x y : ℤ}
    (h0 : 7*y ≡ 8*x [ZMOD 32])
    (h1 : 7*y ≡ 8*x [ZMOD 243])
    (h2 : 7*y ≡ 8*x [ZMOD 37])
    (h3 : 7*y ≡ 8*x [ZMOD 53])
    (h4 : 7*y ≡ 8*x [ZMOD 211])
    (h5 : 7*y ≡ 8*x [ZMOD 823])
    (h6 : 7*y ≡ 8*x [ZMOD 1223])
    : 7*y ≡ 8*x [ZMOD 3238490244439584] := by
  have a1 : 7*y ≡ 8*x [ZMOD 7776] := (Int.modEq_and_modEq_iff_modEq_mul (m:=32) (n:=243) (by decide)).mp ⟨h0,h1⟩
  have a2 : 7*y ≡ 8*x [ZMOD 287712] := (Int.modEq_and_modEq_iff_modEq_mul (m:=7776) (n:=37) (by decide)).mp ⟨a1,h2⟩
  have a3 : 7*y ≡ 8*x [ZMOD 15248736] := (Int.modEq_and_modEq_iff_modEq_mul (m:=287712) (n:=53) (by decide)).mp ⟨a2,h3⟩
  have a4 : 7*y ≡ 8*x [ZMOD 3217483296] := (Int.modEq_and_modEq_iff_modEq_mul (m:=15248736) (n:=211) (by decide)).mp ⟨a3,h4⟩
  have a5 : 7*y ≡ 8*x [ZMOD 2647988752608] := (Int.modEq_and_modEq_iff_modEq_mul (m:=3217483296) (n:=823) (by decide)).mp ⟨a4,h5⟩
  have a6 : 7*y ≡ 8*x [ZMOD 3238490244439584] := (Int.modEq_and_modEq_iff_modEq_mul (m:=2647988752608) (n:=1223) (by decide)).mp ⟨a5,h6⟩
  exact a6
#print axioms exact_finite_join
#print axioms lift216
#print axioms overlap_factor
#print axioms center_congruence
end JSP000550.Center216
