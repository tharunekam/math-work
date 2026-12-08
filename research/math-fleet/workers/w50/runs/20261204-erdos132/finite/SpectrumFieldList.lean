import SpectrumFields

namespace Erdos132.SpectrumFields.Moduli
open Polynomial

noncomputable def p0 : ℤ[X] := X^2+C (1 : ℤ)+C (-4 : ℤ)*X

theorem irr0 : Irreducible (p0.map (Int.castRingHom ℚ)) := by
  have mon : p0.Monic := by unfold p0; monicity!
  have dg : p0.natDegree=2 := by unfold p0; compute_degree!
  have nr (x : ℤ) : ¬p0.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot0 x
    simp only [IsRoot,p0,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr0

noncomputable def p1 : ℤ[X] := X^3+C (-3 : ℤ)+C (9 : ℤ)*X+C (-6 : ℤ)*X^2

theorem irr1 : Irreducible (p1.map (Int.castRingHom ℚ)) := by
  have mon : p1.Monic := by unfold p1; monicity!
  have dg : p1.natDegree=3 := by unfold p1; compute_degree!
  have nr (x : ℤ) : ¬p1.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot1 x
    simp only [IsRoot,p1,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr1

noncomputable def p2 : ℤ[X] := X^2+C (12 : ℤ)+C (-9 : ℤ)*X

theorem irr2 : Irreducible (p2.map (Int.castRingHom ℚ)) := by
  have mon : p2.Monic := by unfold p2; monicity!
  have dg : p2.natDegree=2 := by unfold p2; compute_degree!
  have nr (x : ℤ) : ¬p2.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot2 x
    simp only [IsRoot,p2,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr2

noncomputable def p3 : ℤ[X] := X^2+C (1 : ℤ)+C (-3 : ℤ)*X

theorem irr3 : Irreducible (p3.map (Int.castRingHom ℚ)) := by
  have mon : p3.Monic := by unfold p3; monicity!
  have dg : p3.natDegree=2 := by unfold p3; compute_degree!
  have nr (x : ℤ) : ¬p3.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot3 x
    simp only [IsRoot,p3,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr3

noncomputable def p4 : ℤ[X] := X^2+C (3 : ℤ)+C (-5 : ℤ)*X

theorem irr4 : Irreducible (p4.map (Int.castRingHom ℚ)) := by
  have mon : p4.Monic := by unfold p4; monicity!
  have dg : p4.natDegree=2 := by unfold p4; compute_degree!
  have nr (x : ℤ) : ¬p4.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot4 x
    simp only [IsRoot,p4,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr4

noncomputable def p5 : ℤ[X] := X^2+C (-1 : ℤ)+C (-3 : ℤ)*X

theorem irr5 : Irreducible (p5.map (Int.castRingHom ℚ)) := by
  have mon : p5.Monic := by unfold p5; monicity!
  have dg : p5.natDegree=2 := by unfold p5; compute_degree!
  have nr (x : ℤ) : ¬p5.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot5 x
    simp only [IsRoot,p5,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr5

noncomputable def p6 : ℤ[X] := X^2+C (2 : ℤ)+C (-6 : ℤ)*X

theorem irr6 : Irreducible (p6.map (Int.castRingHom ℚ)) := by
  have mon : p6.Monic := by unfold p6; monicity!
  have dg : p6.natDegree=2 := by unfold p6; compute_degree!
  have nr (x : ℤ) : ¬p6.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot6 x
    simp only [IsRoot,p6,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr6

noncomputable def p7 : ℤ[X] := X^2+C (4 : ℤ)+C (-8 : ℤ)*X

theorem irr7 : Irreducible (p7.map (Int.castRingHom ℚ)) := by
  have mon : p7.Monic := by unfold p7; monicity!
  have dg : p7.natDegree=2 := by unfold p7; compute_degree!
  have nr (x : ℤ) : ¬p7.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot7 x
    simp only [IsRoot,p7,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr7

noncomputable def p8 : ℤ[X] := X^4+C (1 : ℤ)+C (-16 : ℤ)*X+C (20 : ℤ)*X^2+C (-8 : ℤ)*X^3

theorem irr8 : Irreducible (p8.map (Int.castRingHom ℚ)) := by
  have mon : p8.Monic := by unfold p8; monicity!
  have dg : p8.natDegree=4 := by unfold p8; compute_degree!
  have nr (x : ℤ) : ¬p8.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot8 x
    simp only [IsRoot,p8,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  apply quartic_irreducible mon dg _ nr _ <;> norm_num [p8,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,coeff_one]
#print axioms irr8

noncomputable def p9 : ℤ[X] := X^3+C (-1 : ℤ)+C (9 : ℤ)*X+C (-6 : ℤ)*X^2

theorem irr9 : Irreducible (p9.map (Int.castRingHom ℚ)) := by
  have mon : p9.Monic := by unfold p9; monicity!
  have dg : p9.natDegree=3 := by unfold p9; compute_degree!
  have nr (x : ℤ) : ¬p9.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot9 x
    simp only [IsRoot,p9,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr9

noncomputable def p10 : ℤ[X] := X^4+C (1 : ℤ)+C (-12 : ℤ)*X+C (19 : ℤ)*X^2+C (-8 : ℤ)*X^3

theorem irr10 : Irreducible (p10.map (Int.castRingHom ℚ)) := by
  have mon : p10.Monic := by unfold p10; monicity!
  have dg : p10.natDegree=4 := by unfold p10; compute_degree!
  have nr (x : ℤ) : ¬p10.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot10 x
    simp only [IsRoot,p10,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  apply quartic_irreducible mon dg _ nr _ <;> norm_num [p10,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,coeff_one]
#print axioms irr10

noncomputable def p11 : ℤ[X] := X^2+C (2 : ℤ)+C (-4 : ℤ)*X

theorem irr11 : Irreducible (p11.map (Int.castRingHom ℚ)) := by
  have mon : p11.Monic := by unfold p11; monicity!
  have dg : p11.natDegree=2 := by unfold p11; compute_degree!
  have nr (x : ℤ) : ¬p11.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot11 x
    simp only [IsRoot,p11,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr11

noncomputable def p12 : ℤ[X] := X^2+C (13 : ℤ)+C (-10 : ℤ)*X

theorem irr12 : Irreducible (p12.map (Int.castRingHom ℚ)) := by
  have mon : p12.Monic := by unfold p12; monicity!
  have dg : p12.natDegree=2 := by unfold p12; compute_degree!
  have nr (x : ℤ) : ¬p12.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot12 x
    simp only [IsRoot,p12,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr12

noncomputable def p13 : ℤ[X] := X^4+C (1 : ℤ)+C (-7 : ℤ)*X+C (14 : ℤ)*X^2+C (-8 : ℤ)*X^3

theorem irr13 : Irreducible (p13.map (Int.castRingHom ℚ)) := by
  have mon : p13.Monic := by unfold p13; monicity!
  have dg : p13.natDegree=4 := by unfold p13; compute_degree!
  have nr (x : ℤ) : ¬p13.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot13 x
    simp only [IsRoot,p13,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  apply quartic_irreducible mon dg _ nr _ <;> norm_num [p13,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,coeff_one]
#print axioms irr13

noncomputable def p14 : ℤ[X] := X^2+C (18 : ℤ)+C (-10 : ℤ)*X

theorem irr14 : Irreducible (p14.map (Int.castRingHom ℚ)) := by
  have mon : p14.Monic := by unfold p14; monicity!
  have dg : p14.natDegree=2 := by unfold p14; compute_degree!
  have nr (x : ℤ) : ¬p14.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot14 x
    simp only [IsRoot,p14,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr14

noncomputable def p15 : ℤ[X] := X^2+C (8 : ℤ)+C (-12 : ℤ)*X

theorem irr15 : Irreducible (p15.map (Int.castRingHom ℚ)) := by
  have mon : p15.Monic := by unfold p15; monicity!
  have dg : p15.natDegree=2 := by unfold p15; compute_degree!
  have nr (x : ℤ) : ¬p15.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot15 x
    simp only [IsRoot,p15,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr15

noncomputable def p16 : ℤ[X] := X^4+C (1 : ℤ)+C (-8 : ℤ)*X+C (14 : ℤ)*X^2+C (-7 : ℤ)*X^3

theorem irr16 : Irreducible (p16.map (Int.castRingHom ℚ)) := by
  have mon : p16.Monic := by unfold p16; monicity!
  have dg : p16.natDegree=4 := by unfold p16; compute_degree!
  have nr (x : ℤ) : ¬p16.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot16 x
    simp only [IsRoot,p16,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  apply quartic_irreducible mon dg _ nr _ <;> norm_num [p16,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,coeff_one]
#print axioms irr16

noncomputable def p17 : ℤ[X] := X^2+C (4 : ℤ)+C (-1 : ℤ)*X

theorem irr17 : Irreducible (p17.map (Int.castRingHom ℚ)) := by
  have mon : p17.Monic := by unfold p17; monicity!
  have dg : p17.natDegree=2 := by unfold p17; compute_degree!
  have nr (x : ℤ) : ¬p17.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot17 x
    simp only [IsRoot,p17,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr17

noncomputable def p18 : ℤ[X] := X^2+C (5 : ℤ)+C (-5 : ℤ)*X

theorem irr18 : Irreducible (p18.map (Int.castRingHom ℚ)) := by
  have mon : p18.Monic := by unfold p18; monicity!
  have dg : p18.natDegree=2 := by unfold p18; compute_degree!
  have nr (x : ℤ) : ¬p18.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot18 x
    simp only [IsRoot,p18,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr18

noncomputable def p19 : ℤ[X] := X^2+C (9 : ℤ)+C (-4 : ℤ)*X

theorem irr19 : Irreducible (p19.map (Int.castRingHom ℚ)) := by
  have mon : p19.Monic := by unfold p19; monicity!
  have dg : p19.natDegree=2 := by unfold p19; compute_degree!
  have nr (x : ℤ) : ¬p19.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot19 x
    simp only [IsRoot,p19,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr19

noncomputable def p20 : ℤ[X] := X^2+C (8 : ℤ)+C (-8 : ℤ)*X

theorem irr20 : Irreducible (p20.map (Int.castRingHom ℚ)) := by
  have mon : p20.Monic := by unfold p20; monicity!
  have dg : p20.natDegree=2 := by unfold p20; compute_degree!
  have nr (x : ℤ) : ¬p20.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot20 x
    simp only [IsRoot,p20,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr20

noncomputable def p21 : ℤ[X] := X^2+C (13 : ℤ)+C (-8 : ℤ)*X

theorem irr21 : Irreducible (p21.map (Int.castRingHom ℚ)) := by
  have mon : p21.Monic := by unfold p21; monicity!
  have dg : p21.natDegree=2 := by unfold p21; compute_degree!
  have nr (x : ℤ) : ¬p21.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot21 x
    simp only [IsRoot,p21,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr21

noncomputable def p22 : ℤ[X] := X^2+C (12 : ℤ)+C (-12 : ℤ)*X

theorem irr22 : Irreducible (p22.map (Int.castRingHom ℚ)) := by
  have mon : p22.Monic := by unfold p22; monicity!
  have dg : p22.natDegree=2 := by unfold p22; compute_degree!
  have nr (x : ℤ) : ¬p22.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot22 x
    simp only [IsRoot,p22,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr22

noncomputable def p23 : ℤ[X] := X^3+C (-1 : ℤ)+C (5 : ℤ)*X+C (-6 : ℤ)*X^2

theorem irr23 : Irreducible (p23.map (Int.castRingHom ℚ)) := by
  have mon : p23.Monic := by unfold p23; monicity!
  have dg : p23.natDegree=3 := by unfold p23; compute_degree!
  have nr (x : ℤ) : ¬p23.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot23 x
    simp only [IsRoot,p23,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr23

noncomputable def p24 : ℤ[X] := X^3+C (-1 : ℤ)+C (6 : ℤ)*X+C (-5 : ℤ)*X^2

theorem irr24 : Irreducible (p24.map (Int.castRingHom ℚ)) := by
  have mon : p24.Monic := by unfold p24; monicity!
  have dg : p24.natDegree=3 := by unfold p24; compute_degree!
  have nr (x : ℤ) : ¬p24.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot24 x
    simp only [IsRoot,p24,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr24

noncomputable def p25 : ℤ[X] := X^2+C (-1 : ℤ)+C (3 : ℤ)*X

theorem irr25 : Irreducible (p25.map (Int.castRingHom ℚ)) := by
  have mon : p25.Monic := by unfold p25; monicity!
  have dg : p25.natDegree=2 := by unfold p25; compute_degree!
  have nr (x : ℤ) : ¬p25.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot25 x
    simp only [IsRoot,p25,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr25

noncomputable def p26 : ℤ[X] := X^2+C (9 : ℤ)+C (-7 : ℤ)*X

theorem irr26 : Irreducible (p26.map (Int.castRingHom ℚ)) := by
  have mon : p26.Monic := by unfold p26; monicity!
  have dg : p26.natDegree=2 := by unfold p26; compute_degree!
  have nr (x : ℤ) : ¬p26.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot26 x
    simp only [IsRoot,p26,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr26

noncomputable def p27 : ℤ[X] := X^2+C (-9 : ℤ)+C (-4 : ℤ)*X

theorem irr27 : Irreducible (p27.map (Int.castRingHom ℚ)) := by
  have mon : p27.Monic := by unfold p27; monicity!
  have dg : p27.natDegree=2 := by unfold p27; compute_degree!
  have nr (x : ℤ) : ¬p27.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot27 x
    simp only [IsRoot,p27,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr27

noncomputable def p28 : ℤ[X] := X^3+C (-81 : ℤ)+C (81 : ℤ)*X+C (-18 : ℤ)*X^2

theorem irr28 : Irreducible (p28.map (Int.castRingHom ℚ)) := by
  have mon : p28.Monic := by unfold p28; monicity!
  have dg : p28.natDegree=3 := by unfold p28; compute_degree!
  have nr (x : ℤ) : ¬p28.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot28 x
    simp only [IsRoot,p28,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr28

noncomputable def p29 : ℤ[X] := X^2+C (5 : ℤ)+C (-10 : ℤ)*X

theorem irr29 : Irreducible (p29.map (Int.castRingHom ℚ)) := by
  have mon : p29.Monic := by unfold p29; monicity!
  have dg : p29.natDegree=2 := by unfold p29; compute_degree!
  have nr (x : ℤ) : ¬p29.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot29 x
    simp only [IsRoot,p29,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr29

noncomputable def p30 : ℤ[X] := X^3+C (-7 : ℤ)+C (14 : ℤ)*X+C (-7 : ℤ)*X^2

theorem irr30 : Irreducible (p30.map (Int.castRingHom ℚ)) := by
  have mon : p30.Monic := by unfold p30; monicity!
  have dg : p30.natDegree=3 := by unfold p30; compute_degree!
  have nr (x : ℤ) : ¬p30.IsRoot x := by
    intro h
    apply Erdos132.SpectrumIrreducibility.noRoot30 x
    simp only [IsRoot,p30,eval_add,eval_X,eval_pow,eval_C,eval_mul] at h
    simp only [Erdos132.SpectrumIrreducibility.eval]
    linear_combination h
  apply rational_irreducible mon
  exact small_irreducible mon (by omega) (by omega) nr
#print axioms irr30

noncomputable def linear0 : ℤ[X] := X+C (-3 : ℤ)
theorem irrLinear0 : Irreducible (linear0.map (Int.castRingHom ℚ)) := by
  apply irreducible_of_degree_eq_one
  simpa only [linear0, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C] using
    (degree_X_add_C ((Int.castRingHom ℚ) (-3 : ℤ)))
#print axioms irrLinear0

noncomputable def linear1 : ℤ[X] := X+C (-7 : ℤ)
theorem irrLinear1 : Irreducible (linear1.map (Int.castRingHom ℚ)) := by
  apply irreducible_of_degree_eq_one
  simpa only [linear1, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C] using
    (degree_X_add_C ((Int.castRingHom ℚ) (-7 : ℤ)))
#print axioms irrLinear1

noncomputable def linear2 : ℤ[X] := X+C (-4 : ℤ)
theorem irrLinear2 : Irreducible (linear2.map (Int.castRingHom ℚ)) := by
  apply irreducible_of_degree_eq_one
  simpa only [linear2, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C] using
    (degree_X_add_C ((Int.castRingHom ℚ) (-4 : ℤ)))
#print axioms irrLinear2

noncomputable def linear3 : ℤ[X] := X+C (1 : ℤ)
theorem irrLinear3 : Irreducible (linear3.map (Int.castRingHom ℚ)) := by
  apply irreducible_of_degree_eq_one
  simpa only [linear3, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C] using
    (degree_X_add_C ((Int.castRingHom ℚ) (1 : ℤ)))
#print axioms irrLinear3

noncomputable def linear4 : ℤ[X] := X+C (-2 : ℤ)
theorem irrLinear4 : Irreducible (linear4.map (Int.castRingHom ℚ)) := by
  apply irreducible_of_degree_eq_one
  simpa only [linear4, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C] using
    (degree_X_add_C ((Int.castRingHom ℚ) (-2 : ℤ)))
#print axioms irrLinear4

noncomputable def linear5 : ℤ[X] := X+C (-5 : ℤ)
theorem irrLinear5 : Irreducible (linear5.map (Int.castRingHom ℚ)) := by
  apply irreducible_of_degree_eq_one
  simpa only [linear5, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C] using
    (degree_X_add_C ((Int.castRingHom ℚ) (-5 : ℤ)))
#print axioms irrLinear5

noncomputable def linear6 : ℤ[X] := X+C (-1 : ℤ)
theorem irrLinear6 : Irreducible (linear6.map (Int.castRingHom ℚ)) := by
  apply irreducible_of_degree_eq_one
  simpa only [linear6, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C] using
    (degree_X_add_C ((Int.castRingHom ℚ) (-1 : ℤ)))
#print axioms irrLinear6

noncomputable def linear7 : ℤ[X] := X+C (-8 : ℤ)
theorem irrLinear7 : Irreducible (linear7.map (Int.castRingHom ℚ)) := by
  apply irreducible_of_degree_eq_one
  simpa only [linear7, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C] using
    (degree_X_add_C ((Int.castRingHom ℚ) (-8 : ℤ)))
#print axioms irrLinear7
end Erdos132.SpectrumFields.Moduli
