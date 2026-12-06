import Lean

namespace W163PartitionRank

def bx (a b : Bool) : Bool := if a then !b else b

def triangle (a b c : Bool) : Bool := bx (bx a b) c

theorem homogeneous_switch (a b c k : Bool) :
    triangle (bx (bx a b) k) (bx (bx a c) k) (bx (bx b c) k) = k := by
  cases a <;> cases b <;> cases c <;> cases k <;> rfl

-- The isotropic coset expansion B(u+l,u+l')=B(u,l)+B(u,l')
-- uses the diagonal and isotropic terms equal to zero.
theorem coset_expansion (a b : Bool) :
    bx (bx false a) (bx b false) = bx a b := by
  cases a <;> cases b <;> rfl

theorem isotropic_triangle (a b c : Bool) :
    triangle (bx a b) (bx a c) (bx b c) = false := by
  cases a <;> cases b <;> cases c <;> rfl

theorem normalize_switch (g ga gb sa sb st : Bool) :
    bx (bx (bx (bx g sa) sb) (bx (bx ga st) sa))
      (bx (bx gb st) sb) = bx (bx g ga) gb := by
  cases g <;> cases ga <;> cases gb <;> cases sa <;> cases sb <;> cases st <;> rfl

theorem plane_all_constant (a b c d : Bool) :
    triangle (bx a b) (bx a c) (bx b c) = false ∧
    triangle (bx a b) (bx a d) (bx b d) = false ∧
    triangle (bx a c) (bx a d) (bx c d) = false ∧
    triangle (bx b c) (bx b d) (bx c d) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- All four old signs equal the complement of the graph's constant sign.
theorem complementary_tetrahedron (k : Bool) :
    bx (bx (!k) (!k)) (bx (!k) (!k)) = false := by
  cases k <;> rfl

end W163PartitionRank

#print axioms W163PartitionRank.homogeneous_switch
#print axioms W163PartitionRank.coset_expansion
#print axioms W163PartitionRank.isotropic_triangle
#print axioms W163PartitionRank.normalize_switch
#print axioms W163PartitionRank.plane_all_constant
#print axioms W163PartitionRank.complementary_tetrahedron
