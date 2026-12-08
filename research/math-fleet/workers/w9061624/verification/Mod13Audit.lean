import Init

namespace Mod13Audit

def add : List Nat → List Nat → List Nat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: add p q

def mul : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: p, q => add (q.map (a * ·)) (0 :: mul p q)

def valid (r : Nat) (x y z : List Nat) : Bool :=
  decide (0 < x.headD 0 ∧ 0 < y.headD 0 ∧ 0 < z.headD 0) &&
    decide (mul [5] (mul x (mul y z)) = mul [r, 16380] (add (mul y z) (add (mul x z) (mul x y))))

theorem class2 : valid 2521 [507, 3276] [98319, 1274112, 4127760] [1278147, 16563456, 53660880] = true := by decide +kernel
theorem class3 : valid 3781 [776, 3360] [1467028, 12707520, 27518400] [30248, 131040] = true := by decide +kernel
theorem class4 : valid 5041 [45742034, 297260964, 482947920] [1014, 3276] [176943, 1146600, 1857492] = true := by decide +kernel
theorem class5 : valid 6301 [389086750, 2022926724, 2629383120] [1274, 3276] [116375, 601776, 777924] = true := by decide +kernel
theorem class6 : valid 7561 [388748815, 1684352124, 1824469920] [1547, 3276] [67235, 288036, 308448] = true := by decide +kernel
theorem class7 : valid 8821 [1385020494, 5143775364, 4775818320] [1768, 3276] [821304, 3046932, 2825928] = true := by decide +kernel
theorem class8 : valid 10081 [2024, 3276] [523204, 1696926, 1375920] [10548839048, 51353585052, 83332594800, 45075139200] = true := by decide +kernel
theorem class9 : valid 11341 [4475918447, 12929287644, 9336993120] [2275, 3276] [758975, 2189124, 1578528] = true := by decide +kernel
theorem class10 : valid 12601 [2522, 3276] [3666891, 9529758, 6191640] [95339166, 247773708, 160982640] = true := by decide +kernel
theorem class11 : valid 13861 [2651359802, 6266395044, 3702600720] [2782, 3276] [787199, 1857240, 1095444] = true := by decide +kernel
theorem class12 : valid 15121 [868852660, 1882386324, 1019556720] [3042, 3276] [517140, 1117116, 603288] = true := by decide +kernel

end Mod13Audit
