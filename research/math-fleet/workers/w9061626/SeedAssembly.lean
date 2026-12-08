import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1

open private A325480Modular.checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2

/-- Assemble the ten individual, exact kernel checks into the registered range. -/
theorem joinOwnerSeeds
    (h25 : A325480Modular.checkOwnerSeed 36 25 = true)
    (h26 : A325480Modular.checkOwnerSeed 36 26 = true)
    (h27 : A325480Modular.checkOwnerSeed 36 27 = true)
    (h28 : A325480Modular.checkOwnerSeed 36 28 = true)
    (h29 : A325480Modular.checkOwnerSeed 36 29 = true)
    (h30 : A325480Modular.checkOwnerSeed 36 30 = true)
    (h31 : A325480Modular.checkOwnerSeed 36 31 = true)
    (h32 : A325480Modular.checkOwnerSeed 36 32 = true)
    (h33 : A325480Modular.checkOwnerSeed 36 33 = true)
    (h34 : A325480Modular.checkOwnerSeed 36 34 = true) :
    OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2 := by
  intro i upper lower
  interval_cases i <;> assumption
