prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Basic

namespace Erdos373.ShortDescending

private theorem exponent_cut {b e c n : Nat} (hb : 0<b) (lo : b^e≤n) (hi : n<b^c) :
    e<c := by
  by_cases h : e<c
  · exact h
  · have h' := Nat.pow_le_pow_right hb (show c≤e by omega)
    omega

private theorem finite_products : ∀ i : Fin 13, ∀ j : Fin 5, ∀ l : Fin 2,
    (2^i.val*6^j.val*120^l.val : Nat) ≠ 600 ∧
    (2^i.val*6^j.val*120^l.val : Nat) ≠ 6480 := by decide +kernel

theorem terminal_pair_product (x y z : Nat) :
    (2^x*6^y*120^z : Nat) ≠ 600 ∧ (2^x*6^y*120^z : Nat) ≠ 6480 := by
  let N := 2^x*6^y*120^z
  change N ≠ 600 ∧ N ≠ 6480
  by_cases cap : N≤6480
  · have posx : 0<(2:Nat)^x := Nat.pow_pos (by decide)
    have posy : 0<(6:Nat)^y := Nat.pow_pos (by decide)
    have posz : 0<(120:Nat)^z := Nat.pow_pos (by decide)
    have lowxy : (2:Nat)^x*6^y≤N := Nat.le_mul_of_pos_right _ posz
    have lx := Nat.le_trans (Nat.le_mul_of_pos_right (2^x) posy) (Nat.le_trans lowxy cap)
    have ly := Nat.le_trans (Nat.le_mul_of_pos_left (6^y) posx) (Nat.le_trans lowxy cap)
    have lz := Nat.le_trans (Nat.le_mul_of_pos_left (120^z) (Nat.mul_pos posx posy)) cap
    have cx : x<13 := exponent_cut (by decide) lx (by decide)
    have cy : y<5 := exponent_cut (by decide) ly (by decide)
    have cz : z<2 := exponent_cut (by decide) lz (by decide)
    exact finite_products ⟨x,cx⟩ ⟨y,cy⟩ ⟨z,cz⟩
  · omega

#print axioms terminal_pair_product
end Erdos373.ShortDescending
