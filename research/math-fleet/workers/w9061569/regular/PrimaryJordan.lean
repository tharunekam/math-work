import Mathlib

namespace Erdos552

/-- For a nilpotent Jordan decomposition with blocks of length at most four,
maximal half-rank of the square forces every block to have length four. -/
theorem jordan_four_blocks (a b c d : ℕ)
    (h : 2 * (c + 2*d) = a + 2*b + 3*c + 4*d) :
    a = 0 ∧ b = 0 ∧ c = 0 := by omega

/-- A pure length-two primary part of the square cannot have its kernel
of dimension two modulo four if the cube of the nilpotent square root
has even rank. Here a,b,c,d count blocks of lengths one through four. -/
theorem jordan_pure_double_obstruction (a b c d t : ℕ)
    (hdim : a + 2*b + 3*c + 4*d = 2*t)
    (hsq : c + 2*d = t)
    (hodd : t % 4 = 2) (hEven : d % 2 = 0) : False := by
  omega

/-- The characteristic-two irreducible quadratic has conjugate root spaces.
When the total first kernel dimension is four modulo eight, either root
has kernel dimension two modulo four. -/
theorem jordan_conjugate_kernel (u t : ℕ)
    (h : u = 2*t) (hm : u % 8 = 4) : t % 4 = 2 := by omega

end Erdos552

#print axioms Erdos552.jordan_four_blocks
#print axioms Erdos552.jordan_pure_double_obstruction
#print axioms Erdos552.jordan_conjugate_kernel
