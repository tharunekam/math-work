import SmallFieldPullback

namespace Erdos132.FourCoefficient.Normalized
open Polynomial
open Erdos132.SpectrumFields.Moduli

theorem irreducible0 : Irreducible (modulusPoly (.quadratic (-2) (-2))) := by
  apply affine_irreducible irr0 1 1 1 (by norm_num) (by norm_num)
  simp [p0,modulusPoly]
  <;> ring
#print axioms irreducible0

theorem irreducible1 : Irreducible (modulusPoly (.linear (-3))) := by
  apply affine_irreducible irrLinear0 1 0 1 (by norm_num) (by norm_num)
  simp [linear0,modulusPoly]
  <;> ring
#print axioms irreducible1

theorem irreducible2 : Irreducible (modulusPoly (.cubic (-1) (-3) 0)) := by
  apply affine_irreducible irr1 1 2 1 (by norm_num) (by norm_num)
  simp [p1,modulusPoly]
  <;> ring
#print axioms irreducible2

theorem irreducible3 : Irreducible (modulusPoly (.quadratic (-2) (-5))) := by
  apply affine_irreducible irr2 1 2 1 (by norm_num) (by norm_num)
  simp [p2,modulusPoly]
  <;> ring
#print axioms irreducible3

theorem irreducible4 : Irreducible (modulusPoly (.linear (-7))) := by
  apply affine_irreducible irrLinear1 1 0 1 (by norm_num) (by norm_num)
  simp [linear1,modulusPoly]
  <;> ring
#print axioms irreducible4

theorem irreducible5 : Irreducible (modulusPoly (.linear (-4))) := by
  apply affine_irreducible irrLinear2 1 0 1 (by norm_num) (by norm_num)
  simp [linear2,modulusPoly]
  <;> ring
#print axioms irreducible5

theorem irreducible6 : Irreducible (modulusPoly (.linear 1)) := by
  apply affine_irreducible irrLinear3 1 0 1 (by norm_num) (by norm_num)
  simp [linear3,modulusPoly]
  <;> ring
#print axioms irreducible6

theorem irreducible7 : Irreducible (modulusPoly (.quadratic (-1) (-1))) := by
  apply affine_irreducible irr3 1 1 1 (by norm_num) (by norm_num)
  simp [p3,modulusPoly]
  <;> ring
#print axioms irreducible7

theorem irreducible8 : Irreducible (modulusPoly (.quadratic (-3) 0)) := by
  apply affine_irreducible irr0 1 2 1 (by norm_num) (by norm_num)
  simp [p0,modulusPoly]
  <;> ring
#print axioms irreducible8

theorem irreducible9 : Irreducible (modulusPoly (.quadratic (-1) (-3))) := by
  apply affine_irreducible irr4 1 1 1 (by norm_num) (by norm_num)
  simp [p4,modulusPoly]
  <;> ring
#print axioms irreducible9

theorem irreducible10 : Irreducible (modulusPoly (.quadratic (-3) (-4))) := by
  apply affine_irreducible irr6 1 1 1 (by norm_num) (by norm_num)
  simp [p6,modulusPoly]
  <;> ring
#print axioms irreducible10

theorem irreducible11 : Irreducible (modulusPoly (.quadratic 1 (-4))) := by
  apply affine_irreducible irr7 2 0 4 (by norm_num) (by norm_num)
  simp [p7,modulusPoly]
  <;> ring
#print axioms irreducible11

theorem irreducible12 : Irreducible (modulusPoly (.quartic 1 0 (-4) 0)) := by
  apply affine_irreducible irr8 1 2 1 (by norm_num) (by norm_num)
  simp [p8,modulusPoly]
  <;> ring
#print axioms irreducible12

theorem irreducible13 : Irreducible (modulusPoly (.linear (-2))) := by
  apply affine_irreducible irrLinear4 1 0 1 (by norm_num) (by norm_num)
  simp [linear4,modulusPoly]
  <;> ring
#print axioms irreducible13

theorem irreducible14 : Irreducible (modulusPoly (.quadratic 2 (-6))) := by
  apply affine_irreducible irr6 1 0 1 (by norm_num) (by norm_num)
  simp [p6,modulusPoly]
  <;> ring
#print axioms irreducible14

theorem irreducible15 : Irreducible (modulusPoly (.cubic 1 (-3) 0)) := by
  apply affine_irreducible irr9 1 2 1 (by norm_num) (by norm_num)
  simp [p9,modulusPoly]
  <;> ring
#print axioms irreducible15

theorem irreducible16 : Irreducible (modulusPoly (.quartic 5 0 (-5) 0)) := by
  apply affine_irreducible irr10 1 2 1 (by norm_num) (by norm_num)
  simp [p10,modulusPoly]
  <;> ring
#print axioms irreducible16

theorem irreducible17 : Irreducible (modulusPoly (.quadratic (-1) (-2))) := by
  apply affine_irreducible irr11 1 1 1 (by norm_num) (by norm_num)
  simp [p11,modulusPoly]
  <;> ring
#print axioms irreducible17

theorem irreducible18 : Irreducible (modulusPoly (.quadratic (-7) 0)) := by
  apply affine_irreducible irr6 1 3 1 (by norm_num) (by norm_num)
  simp [p6,modulusPoly]
  <;> ring
#print axioms irreducible18

theorem irreducible19 : Irreducible (modulusPoly (.quartic 1 1 (-4) (-4))) := by
  apply affine_irreducible irr13 1 1 1 (by norm_num) (by norm_num)
  simp [p13,modulusPoly]
  <;> ring
#print axioms irreducible19

theorem irreducible20 : Irreducible (modulusPoly (.quadratic (-6) (-2))) := by
  apply affine_irreducible irr15 2 4 4 (by norm_num) (by norm_num)
  simp [p15,modulusPoly]
  <;> ring
#print axioms irreducible20

theorem irreducible21 : Irreducible (modulusPoly (.quartic 1 (-4) (-4) 1)) := by
  apply affine_irreducible irr16 1 2 1 (by norm_num) (by norm_num)
  simp [p16,modulusPoly]
  <;> ring
#print axioms irreducible21

theorem irreducible22 : Irreducible (modulusPoly (.linear (-5))) := by
  apply affine_irreducible irrLinear5 1 0 1 (by norm_num) (by norm_num)
  simp [linear5,modulusPoly]
  <;> ring
#print axioms irreducible22

theorem irreducible23 : Irreducible (modulusPoly (.quadratic 4 (-1))) := by
  apply affine_irreducible irr17 1 0 1 (by norm_num) (by norm_num)
  simp [p17,modulusPoly]
  <;> ring
#print axioms irreducible23

theorem irreducible24 : Irreducible (modulusPoly (.linear (-1))) := by
  apply affine_irreducible irrLinear6 1 0 1 (by norm_num) (by norm_num)
  simp [linear6,modulusPoly]
  <;> ring
#print axioms irreducible24

theorem irreducible25 : Irreducible (modulusPoly (.quadratic (-2) 0)) := by
  apply affine_irreducible irr11 1 2 1 (by norm_num) (by norm_num)
  simp [p11,modulusPoly]
  <;> ring
#print axioms irreducible25

theorem irreducible26 : Irreducible (modulusPoly (.quadratic (-3) 4)) := by
  apply affine_irreducible irr14 1 7 1 (by norm_num) (by norm_num)
  simp [p14,modulusPoly]
  <;> ring
#print axioms irreducible26

theorem irreducible27 : Irreducible (modulusPoly (.quadratic 5 0)) := by
  apply affine_irreducible irr19 1 2 1 (by norm_num) (by norm_num)
  simp [p19,modulusPoly]
  <;> ring
#print axioms irreducible27

theorem irreducible28 : Irreducible (modulusPoly (.quadratic (-1) 1)) := by
  apply affine_irreducible irr18 1 3 1 (by norm_num) (by norm_num)
  simp [p18,modulusPoly]
  <;> ring
#print axioms irreducible28

theorem irreducible29 : Irreducible (modulusPoly (.quadratic (-2) (-4))) := by
  apply affine_irreducible irr22 2 2 4 (by norm_num) (by norm_num)
  simp [p22,modulusPoly]
  <;> ring
#print axioms irreducible29

theorem irreducible30 : Irreducible (modulusPoly (.cubic 1 (-1) (-2))) := by
  apply affine_irreducible irr24 1 1 1 (by norm_num) (by norm_num)
  simp [p24,modulusPoly]
  <;> ring
#print axioms irreducible30

theorem irreducible31 : Irreducible (modulusPoly (.quadratic (-3) 1)) := by
  apply affine_irreducible irr25 1 (-1) 1 (by norm_num) (by norm_num)
  simp [p25,modulusPoly]
  <;> ring
#print axioms irreducible31

theorem irreducible32 : Irreducible (modulusPoly (.linear (-8))) := by
  apply affine_irreducible irrLinear7 1 0 1 (by norm_num) (by norm_num)
  simp [linear7,modulusPoly]
  <;> ring
#print axioms irreducible32

theorem irreducible33 : Irreducible (modulusPoly (.quadratic (-3) (-1))) := by
  apply affine_irreducible irr26 1 3 1 (by norm_num) (by norm_num)
  simp [p26,modulusPoly]
  <;> ring
#print axioms irreducible33

theorem irreducible34 : Irreducible (modulusPoly (.cubic 1 (-2) (-1))) := by
  apply affine_irreducible irr30 1 2 1 (by norm_num) (by norm_num)
  simp [p30,modulusPoly]
  <;> ring
#print axioms irreducible34
end Erdos132.FourCoefficient.Normalized
