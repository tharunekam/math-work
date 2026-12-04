import C4PowerArithmetic

open Erdos159Research

example (N a e : ℕ) (hcover : N ≤ 3 * a + e) (hedges : e ^ 2 ≤ a ^ 3) :
    N ^ 2 ≤ 16 * a ^ 3 :=
  cover_square_le_sixteen_cube N a e hcover hedges

#print axioms Erdos159Research.cover_square_le_sixteen_cube
