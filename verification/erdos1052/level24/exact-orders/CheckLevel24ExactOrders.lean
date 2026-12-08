import Level24ExactOrders

example (e : Nat) : 725138119065601 ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * 29) = 2 ^ 24 * 29 :=
  Level24ExactOrders.seed_iff_exponent (by decide : (29, 725138119065601) ∈ Level24SeedArithmetic.seeds) e

example (e : Nat) : 616507088306177 ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * 67) = 2 ^ 24 * 67 :=
  Level24ExactOrders.seed_iff_exponent (by decide : (67, 616507088306177) ∈ Level24SeedArithmetic.seeds) e

example (e : Nat) : 69215042142209 ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * 79) = 2 ^ 24 * 79 :=
  Level24ExactOrders.seed_iff_exponent (by decide : (79, 69215042142209) ∈ Level24SeedArithmetic.seeds) e

example (e : Nat) : 459135527157761 ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * 89) = 2 ^ 24 * 89 :=
  Level24ExactOrders.seed_iff_exponent (by decide : (89, 459135527157761) ∈ Level24SeedArithmetic.seeds) e

example (e : Nat) : 1313517466550273 ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * 103) = 2 ^ 24 * 103 :=
  Level24ExactOrders.seed_iff_exponent (by decide : (103, 1313517466550273) ∈ Level24SeedArithmetic.seeds) e

example (e : Nat) : 276991836161 ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * 127) = 2 ^ 24 * 127 :=
  Level24ExactOrders.seed_iff_exponent (by decide : (127, 276991836161) ∈ Level24SeedArithmetic.seeds) e

example (e : Nat) : 23406732902401 ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * 131) = 2 ^ 24 * 131 :=
  Level24ExactOrders.seed_iff_exponent (by decide : (131, 23406732902401) ∈ Level24SeedArithmetic.seeds) e

example (e : Nat) : 11674526416897 ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * 133) = 2 ^ 24 * 133 :=
  Level24ExactOrders.seed_iff_exponent (by decide : (133, 11674526416897) ∈ Level24SeedArithmetic.seeds) e

example (e : Nat) : 401109680129 ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * 139) = 2 ^ 24 * 139 :=
  Level24ExactOrders.seed_iff_exponent (by decide : (139, 401109680129) ∈ Level24SeedArithmetic.seeds) e

example (e : Nat) : 5524569456641 ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * 149) = 2 ^ 24 * 149 :=
  Level24ExactOrders.seed_iff_exponent (by decide : (149, 5524569456641) ∈ Level24SeedArithmetic.seeds) e

example (e : Nat) : 459494391809 ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * 167) = 2 ^ 24 * 167 :=
  Level24ExactOrders.seed_iff_exponent (by decide : (167, 459494391809) ∈ Level24SeedArithmetic.seeds) e

example (e : Nat) : 1483542102017 ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * 179) = 2 ^ 24 * 179 :=
  Level24ExactOrders.seed_iff_exponent (by decide : (179, 1483542102017) ∈ Level24SeedArithmetic.seeds) e

example (e : Nat) : 105301525135361 ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * 199) = 2 ^ 24 * 199 :=
  Level24ExactOrders.seed_iff_exponent (by decide : (199, 105301525135361) ∈ Level24SeedArithmetic.seeds) e

example (e : Nat) : 6811549697 ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * 203) = 2 ^ 24 * 203 :=
  Level24ExactOrders.seed_iff_exponent (by decide : (203, 6811549697) ∈ Level24SeedArithmetic.seeds) e

example (e : Nat) : 315042562049 ∣ 53 ^ e + 1 ↔ e % (2 ^ 25 * 229) = 2 ^ 24 * 229 :=
  Level24ExactOrders.seed_iff_exponent (by decide : (229, 315042562049) ∈ Level24SeedArithmetic.seeds) e

#print axioms Level24ExactOrders.divisor_two_pow_succ
#print axioms Level24ExactOrders.full_dvd_of_periods
#print axioms Level24ExactOrders.full_order
#print axioms Level24ExactOrders.seed_iff_exponent
