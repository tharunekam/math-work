import Level24SeedArithmetic

#print axioms Level24SeedArithmetic.squareResidue_eq
#print axioms Level24SeedArithmetic.seed_residue_succ_eq
#print axioms Level24SeedArithmetic.seed_dvd

example : 725138119065601 ∣ 53 ^ (2 ^ 24 * 29) + 1 :=
  Level24SeedArithmetic.seed_dvd (d := 29) (q := 725138119065601) (by decide)

example : 616507088306177 ∣ 53 ^ (2 ^ 24 * 67) + 1 :=
  Level24SeedArithmetic.seed_dvd (d := 67) (q := 616507088306177) (by decide)

example : 69215042142209 ∣ 53 ^ (2 ^ 24 * 79) + 1 :=
  Level24SeedArithmetic.seed_dvd (d := 79) (q := 69215042142209) (by decide)

example : 459135527157761 ∣ 53 ^ (2 ^ 24 * 89) + 1 :=
  Level24SeedArithmetic.seed_dvd (d := 89) (q := 459135527157761) (by decide)

example : 1313517466550273 ∣ 53 ^ (2 ^ 24 * 103) + 1 :=
  Level24SeedArithmetic.seed_dvd (d := 103) (q := 1313517466550273) (by decide)

example : 276991836161 ∣ 53 ^ (2 ^ 24 * 127) + 1 :=
  Level24SeedArithmetic.seed_dvd (d := 127) (q := 276991836161) (by decide)

example : 23406732902401 ∣ 53 ^ (2 ^ 24 * 131) + 1 :=
  Level24SeedArithmetic.seed_dvd (d := 131) (q := 23406732902401) (by decide)

example : 11674526416897 ∣ 53 ^ (2 ^ 24 * 133) + 1 :=
  Level24SeedArithmetic.seed_dvd (d := 133) (q := 11674526416897) (by decide)

example : 401109680129 ∣ 53 ^ (2 ^ 24 * 139) + 1 :=
  Level24SeedArithmetic.seed_dvd (d := 139) (q := 401109680129) (by decide)

example : 5524569456641 ∣ 53 ^ (2 ^ 24 * 149) + 1 :=
  Level24SeedArithmetic.seed_dvd (d := 149) (q := 5524569456641) (by decide)

example : 459494391809 ∣ 53 ^ (2 ^ 24 * 167) + 1 :=
  Level24SeedArithmetic.seed_dvd (d := 167) (q := 459494391809) (by decide)

example : 1483542102017 ∣ 53 ^ (2 ^ 24 * 179) + 1 :=
  Level24SeedArithmetic.seed_dvd (d := 179) (q := 1483542102017) (by decide)

example : 105301525135361 ∣ 53 ^ (2 ^ 24 * 199) + 1 :=
  Level24SeedArithmetic.seed_dvd (d := 199) (q := 105301525135361) (by decide)

example : 6811549697 ∣ 53 ^ (2 ^ 24 * 203) + 1 :=
  Level24SeedArithmetic.seed_dvd (d := 203) (q := 6811549697) (by decide)

example : 315042562049 ∣ 53 ^ (2 ^ 24 * 229) + 1 :=
  Level24SeedArithmetic.seed_dvd (d := 229) (q := 315042562049) (by decide)
