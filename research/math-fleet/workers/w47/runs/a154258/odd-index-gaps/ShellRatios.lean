import RatioChain
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Ring

namespace A154258.ShellRatios

open Nat A154258.RatioChain

private theorem doubled7 (n : ℕ) : fib (2*n+7) = fib (n+3)*fib (n+3) + fib (n+4)*fib (n+4) := by
  rw [show 2*n+7=(n+3)+(n+3)+1 by omega,fib_add]

private theorem doubled9 (n : ℕ) : fib (2*n+9) = fib (n+4)*fib (n+4) + fib (n+5)*fib (n+5) := by
  rw [show 2*n+9=(n+4)+(n+4)+1 by omega,fib_add]

private theorem doubled11 (n : ℕ) : fib (2*n+11) = fib (n+5)*fib (n+5) + fib (n+6)*fib (n+6) := by
  rw [show 2*n+11=(n+5)+(n+5)+1 by omega,fib_add]

private theorem doubled12 (n : ℕ) : fib (2*n+12) = fib (n+5)*fib (n+6) + fib (n+6)*fib (n+7) := by
  rw [show 2*n+12=(n+5)+(n+6)+1 by omega,fib_add]

private theorem doubled13 (n : ℕ) : fib (2*n+13) = fib (n+6)*fib (n+6) + fib (n+7)*fib (n+7) := by
  rw [show 2*n+13=(n+6)+(n+6)+1 by omega,fib_add]

private theorem doubled14 (n : ℕ) : fib (2*n+14) = fib (n+6)*fib (n+7) + fib (n+7)*fib (n+8) := by
  rw [show 2*n+14=(n+6)+(n+7)+1 by omega,fib_add]

theorem even_edges (n : ℕ) : smallEdges (fib (2*n+12) + 1) [
    fib (2*n+12) + fib (n+4)^2,
    fib (2*n+12) + fib (n+5)^2,
    fib (2*n+7) + fib (n+7)^2,
    fib (2*n+9) + fib (n+7)^2,
    fib (2*n+13) + 1] := by
  have h3 : fib (n+3) = fib (n+1) + fib (n+2) := fib_add_two (n := n+1)
  have h4 : fib (n+4) = fib (n+2) + fib (n+3) := fib_add_two (n := n+2)
  have h5 : fib (n+5) = fib (n+3) + fib (n+4) := fib_add_two (n := n+3)
  have h6 : fib (n+6) = fib (n+4) + fib (n+5) := fib_add_two (n := n+4)
  have h7 : fib (n+7) = fib (n+5) + fib (n+6) := fib_add_two (n := n+5)
  have h8 : fib (n+8) = fib (n+6) + fib (n+7) := fib_add_two (n := n+6)
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (fib_pos.mpr (by omega) : 0 < fib (n+1))
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (fib_pos.mpr (by omega) : 0 < fib (n+2))
  change 6*(fib (2*n+12) + fib (n+4)^2) ≤ 7*(fib (2*n+12) + 1) ∧
    6*(fib (2*n+12) + fib (n+5)^2) ≤ 7*(fib (2*n+12) + fib (n+4)^2) ∧
    6*(fib (2*n+7) + fib (n+7)^2) ≤ 7*(fib (2*n+12) + fib (n+5)^2) ∧
    6*(fib (2*n+9) + fib (n+7)^2) ≤ 7*(fib (2*n+7) + fib (n+7)^2) ∧
    6*(fib (2*n+13) + 1) ≤ 7*(fib (2*n+9) + fib (n+7)^2) ∧ True
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · apply Nat.le.intro (k := 15*x^2+44*x*y+31*y^2+74*x+106*y+97)
    simp only [doubled12,h7,h6,h5,h4,h3,hx,hy]
    ring
  · apply Nat.le.intro (k := 4*x^2+24*x*y+29*y^2+32*x+82*y+57)
    simp only [doubled12,h7,h6,h5,h4,h3,hx,hy]
    ring
  · apply Nat.le.intro (k := 13*x^2+44*x*y+34*y^2+70*x+112*y+91)
    simp only [doubled7,doubled12,h7,h6,h5,h4,h3,hx,hy]
    ring
  · apply Nat.le.intro (k := 9*x^2+26*x*y+21*y^2+44*x+68*y+56)
    simp only [doubled7,doubled9,h7,h6,h5,h4,h3,hx,hy]
    ring
  · apply Nat.le.intro (k := 6*x^2+12*x*y+5*y^2+24*x+22*y+17)
    simp only [doubled9,doubled13,h7,h6,h5,h4,h3,hx,hy]
    ring

theorem odd_prefix_edges (n : ℕ) : smallEdges (fib (2*n+13) + 1) [
    fib (2*n+13) + fib (n+5)^2,
    fib (2*n+13) + fib (n+6)^2,
    fib (2*n+12) + fib (n+7)^2] := by
  have h3 : fib (n+3) = fib (n+1) + fib (n+2) := fib_add_two (n := n+1)
  have h4 : fib (n+4) = fib (n+2) + fib (n+3) := fib_add_two (n := n+2)
  have h5 : fib (n+5) = fib (n+3) + fib (n+4) := fib_add_two (n := n+3)
  have h6 : fib (n+6) = fib (n+4) + fib (n+5) := fib_add_two (n := n+4)
  have h7 : fib (n+7) = fib (n+5) + fib (n+6) := fib_add_two (n := n+5)
  have h8 : fib (n+8) = fib (n+6) + fib (n+7) := fib_add_two (n := n+6)
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (fib_pos.mpr (by omega) : 0 < fib (n+1))
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (fib_pos.mpr (by omega) : 0 < fib (n+2))
  change 6*(fib (2*n+13) + fib (n+5)^2) ≤ 7*(fib (2*n+13) + 1) ∧
    6*(fib (2*n+13) + fib (n+6)^2) ≤ 7*(fib (2*n+13) + fib (n+5)^2) ∧
    6*(fib (2*n+12) + fib (n+7)^2) ≤ 7*(fib (2*n+13) + fib (n+6)^2) ∧ True
  refine ⟨?_, ?_, ?_, trivial⟩
  · apply Nat.le.intro (k := 10*x^2+38*x*y+35*y^2+58*x+108*y+90)
    simp only [doubled13,h7,h6,h5,h4,h3,hx,hy]
    ring
  · apply Nat.le.intro (k := 8*x^2+14*x*y+2*y^2+30*x+18*y+24)
    simp only [doubled13,h7,h6,h5,h4,h3,hx,hy]
    ring
  · apply Nat.le.intro (k := 25*x^2+92*x*y+84*y^2+142*x+260*y+201)
    simp only [doubled12,doubled13,h7,h6,h5,h4,h3,hx,hy]
    ring

theorem boundary_ratio (n : ℕ) : 7*(fib (2*n+12) + fib (n+7)^2) < 6*(fib (2*n+14) + 1) := by
  have h3 : fib (n+3) = fib (n+1) + fib (n+2) := fib_add_two (n := n+1)
  have h4 : fib (n+4) = fib (n+2) + fib (n+3) := fib_add_two (n := n+2)
  have h5 : fib (n+5) = fib (n+3) + fib (n+4) := fib_add_two (n := n+3)
  have h6 : fib (n+6) = fib (n+4) + fib (n+5) := fib_add_two (n := n+4)
  have h7 : fib (n+7) = fib (n+5) + fib (n+6) := fib_add_two (n := n+5)
  have h8 : fib (n+8) = fib (n+6) + fib (n+7) := fib_add_two (n := n+6)
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (fib_pos.mpr (by omega) : 0 < fib (n+1))
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (fib_pos.mpr (by omega) : 0 < fib (n+2))
  change 7*(fib (2*n+12) + fib (n+7)^2) + 1 ≤ 6*(fib (2*n+14) + 1)
  apply Nat.le.intro (k := 8*x^2+32*x*y+31*y^2+48*x+94*y+76)
  simp only [doubled12,doubled14,h8,h7,h6,h5,h4,h3,hx,hy]
  ring

#print axioms even_edges
#print axioms odd_prefix_edges
#print axioms boundary_ratio

end A154258.ShellRatios
