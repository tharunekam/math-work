import TrilaterationPolynomial

namespace Erdos132.CoreTwentyNineQuadraticFiber

open Erdos132.ReflectedSparse Erdos132.TrilaterationPolynomial

set_option maxHeartbeats 0
set_option maxRecDepth 150000

def at (t : ℝ) : Nat → ℝ := fun _ => t
def variable : Poly := indeterminate 2

def palettePolynomial : Fin 7 → Poly :=
  ![mul (constant 3) variable, mul (constant 9) variable,
    sub (constant 1) variable, add (constant (-1)) (mul (constant 8) variable),
    add (constant (-3)) (mul (constant 27) variable),
    mul (constant 11) variable, constant 3]

def palette (t : ℝ) : Fin 7 → ℝ :=
  ![3*t, 9*t, 1-t, -1+8*t, -3+27*t, 11*t, 3]

def modulus : Poly :=
  add (add (constant 1) (mul (constant (-9)) variable))
    (mul (constant 12) (mul variable variable))

def core : Fin 6 → Fin 6 → Fin 7 := ![![0, 0, 0, 0, 0, 1], ![0, 0, 2, 1, 3, 4], ![0, 2, 0, 3, 1, 4], ![0, 1, 3, 0, 5, 1], ![0, 3, 1, 5, 0, 1], ![1, 4, 4, 1, 1, 0]]

def lastPin (i : Fin 3) : Fin 6 := ⟨i.val + 3, by omega⟩

def areaPolynomial : Poly := area (palettePolynomial 0) (palettePolynomial 0) (palettePolynomial 2)

def normTest (a b c : Fin 7) : Poly :=
  sub (mul areaPolynomial (palettePolynomial a))
    (norm (palettePolynomial 0) (palettePolynomial 0) (palettePolynomial 2)
      (sub (palettePolynomial a) (palettePolynomial b))
      (sub (palettePolynomial a) (palettePolynomial c)))

def spokeTest (a b c : Fin 7) (pin : Fin 3) (rank : Fin 7) : Poly :=
  sub (spoke (palettePolynomial 0) (palettePolynomial 0) (palettePolynomial 2)
    (sub (palettePolynomial a) (palettePolynomial b))
    (sub (palettePolynomial a) (palettePolynomial c))
    (palettePolynomial (core 0 (lastPin pin)))
    (palettePolynomial (core 1 (lastPin pin)))
    (palettePolynomial (core 2 (lastPin pin))))
    (mul areaPolynomial (palettePolynomial rank))

private theorem variable_value (t : ℝ) : eval (at t) variable = t := by
  rw [variable, eval_variable, monomial_prime _ (by decide : Nat.Prime 2)]

theorem palette_value (t : ℝ) (i : Fin 7) :
    eval (at t) (palettePolynomial i) = palette t i := by
  fin_cases i <;> dsimp [palettePolynomial, palette] <;>
    simp only [eval_add, eval_sub, eval_mul, eval_constant, variable_value] <;> norm_num <;> ring

theorem modulus_value (t : ℝ) : eval (at t) modulus = 1 - 9*t + 12*t^2 := by
  simp only [modulus, eval_add, eval_mul, eval_constant, variable_value] <;> norm_num <;> ring

private def areaCertificate : NonzeroCertificate :=
  { subject := areaPolynomial, modulus := modulus,
    multiplier := [(1, 471), (2, -612)],
    correction := [(1, -727), (2, 663)], scale := 256 }
private theorem areaCertificate_checked : areaCertificate.checked = true := by decide +kernel

private def norm000 : NonzeroCertificate :=
  { subject := normTest 0 0 0, modulus := modulus,
    multiplier := [(1, 447), (2, -708)],
    correction := [(1, -44), (2, -1737), (4, 1770)], scale := 44 }
private theorem norm000_checked : norm000.checked = true := by decide +kernel

private def norm001 : NonzeroCertificate :=
  { subject := normTest 0 0 1, modulus := modulus,
    multiplier := [(1, 579), (2, -948)],
    correction := [(1, -64), (2, -2313), (4, 12324)], scale := 64 }
private theorem norm001_checked : norm001.checked = true := by decide +kernel

private def norm002 : NonzeroCertificate :=
  { subject := normTest 0 0 2, modulus := modulus,
    multiplier := [(1, 33), (2, -60)],
    correction := [(1, -5), (2, -144), (4, 330)], scale := 5 }
private theorem norm002_checked : norm002.checked = true := by decide +kernel

private def norm003 : NonzeroCertificate :=
  { subject := normTest 0 0 3, modulus := modulus,
    multiplier := [(1, -171), (2, 276)],
    correction := [(1, -4), (2, 1503), (4, -2760)], scale := 4 }
private theorem norm003_checked : norm003.checked = true := by decide +kernel

private def norm004 : NonzeroCertificate :=
  { subject := normTest 0 0 4, modulus := modulus,
    multiplier := [(1, 29847), (2, -48612)],
    correction := [(1, -4387), (2, -1203516), (4, 7413330)], scale := 4387 }
private theorem norm004_checked : norm004.checked = true := by decide +kernel

private def norm005 : NonzeroCertificate :=
  { subject := normTest 0 0 5, modulus := modulus,
    multiplier := [(1, 921), (2, -1500)],
    correction := [(1, -20), (2, -2943), (4, 30750)], scale := 20 }
private theorem norm005_checked : norm005.checked = true := by decide +kernel

private def norm006 : NonzeroCertificate :=
  { subject := normTest 0 0 6, modulus := modulus,
    multiplier := [(1, -147), (2, 372)],
    correction := [(1, -164), (2, 1611), (4, -1488)], scale := 164 }
private theorem norm006_checked : norm006.checked = true := by decide +kernel

private def norm010 : NonzeroCertificate :=
  { subject := normTest 0 1 0, modulus := modulus,
    multiplier := [(1, 579), (2, -948)],
    correction := [(1, -64), (2, -2313), (4, 12324)], scale := 64 }
private theorem norm010_checked : norm010.checked = true := by decide +kernel

private def norm011 : NonzeroCertificate :=
  { subject := normTest 0 1 1, modulus := modulus,
    multiplier := [(1, 447), (2, -708)],
    correction := [(1, -44), (2, -1737), (4, 1770)], scale := 44 }
private theorem norm011_checked : norm011.checked = true := by decide +kernel

private def norm012 : NonzeroCertificate :=
  { subject := normTest 0 1 2, modulus := modulus,
    multiplier := [(1, 213), (2, -348)],
    correction := [(1, -33), (2, -2214), (4, 10440)], scale := 33 }
private theorem norm012_checked : norm012.checked = true := by decide +kernel

private def spoke013_0 : NonzeroCertificate :=
  { subject := spokeTest 0 1 3 0 0, modulus := modulus,
    multiplier := [(1, -1209), (2, 1884)],
    correction := [(1, -256), (2, -2304), (4, 471)], scale := 256 }
private theorem spoke013_0_checked : spoke013_0.checked = true := by decide +kernel

private def spoke013_1 : NonzeroCertificate :=
  { subject := spokeTest 0 1 3 0 1, modulus := modulus,
    multiplier := [(1, -1209), (2, 1884)],
    correction := [(1, -768), (2, -14166), (4, 12717)], scale := 768 }
private theorem spoke013_1_checked : spoke013_1.checked = true := by decide +kernel

private def spoke013_2 : NonzeroCertificate :=
  { subject := spokeTest 0 1 3 0 2, modulus := modulus,
    multiplier := [(1, -2025), (2, 1692)],
    correction := [(1, -3049), (2, 10701), (4, -6909)], scale := 1024 }
private theorem spoke013_2_checked : spoke013_2.checked = true := by decide +kernel

private def spoke013_3 : NonzeroCertificate :=
  { subject := spokeTest 0 1 3 0 3, modulus := modulus,
    multiplier := [(1, -5841), (2, 9468)],
    correction := [(1, 5585), (2, -70182), (4, 53652)], scale := 256 }
private theorem spoke013_3_checked : spoke013_3.checked = true := by decide +kernel

private def spoke013_4 : NonzeroCertificate :=
  { subject := spokeTest 0 1 3 0 4, modulus := modulus,
    multiplier := [(1, -2999), (2, 4836)],
    correction := [(1, 7973), (2, -140685), (4, 126945)], scale := 1024 }
private theorem spoke013_4_checked : spoke013_4.checked = true := by decide +kernel

private def spoke013_5 : NonzeroCertificate :=
  { subject := spokeTest 0 1 3 0 5, modulus := modulus,
    multiplier := [(1, -3627), (2, 5652)],
    correction := [(1, -2816), (2, -54360), (4, 50397)], scale := 2816 }
private theorem spoke013_5_checked : spoke013_5.checked = true := by decide +kernel

private def spoke013_6 : NonzeroCertificate :=
  { subject := spokeTest 0 1 3 0 6, modulus := modulus,
    multiplier := [(1, -157), (2, 204)],
    correction := [(1, -727), (2, 1134), (4, -612)], scale := 256 }
private theorem spoke013_6_checked : spoke013_6.checked = true := by decide +kernel

private def norm014 : NonzeroCertificate :=
  { subject := normTest 0 1 4, modulus := modulus,
    multiplier := [(1, 7503), (2, -12228)],
    correction := [(1, -1139), (2, -167814), (4, 966012)], scale := 1139 }
private theorem norm014_checked : norm014.checked = true := by decide +kernel

private def norm016 : NonzeroCertificate :=
  { subject := normTest 0 1 6, modulus := modulus,
    multiplier := [(1, -183), (2, 228)],
    correction := [(1, -272), (2, 4689), (4, -5700)], scale := 272 }
private theorem norm016_checked : norm016.checked = true := by decide +kernel

private def norm020 : NonzeroCertificate :=
  { subject := normTest 0 2 0, modulus := modulus,
    multiplier := [(1, 33), (2, -60)],
    correction := [(1, -5), (2, -144), (4, 330)], scale := 5 }
private theorem norm020_checked : norm020.checked = true := by decide +kernel

private def norm021 : NonzeroCertificate :=
  { subject := normTest 0 2 1, modulus := modulus,
    multiplier := [(1, 213), (2, -348)],
    correction := [(1, -33), (2, -2214), (4, 10440)], scale := 33 }
private theorem norm021_checked : norm021.checked = true := by decide +kernel

private def norm022 : NonzeroCertificate :=
  { subject := normTest 0 2 2, modulus := modulus,
    multiplier := [(1, 783), (2, -900)],
    correction := [(1, -959), (2, 1665), (4, -750)], scale := 176 }
private theorem norm022_checked : norm022.checked = true := by decide +kernel

private def norm023 : NonzeroCertificate :=
  { subject := normTest 0 2 3, modulus := modulus,
    multiplier := [(1, 9819), (2, -16020)],
    correction := [(1, 9412), (2, -176787), (4, 395160)], scale := 407 }
private theorem norm023_checked : norm023.checked = true := by decide +kernel

private def norm024 : NonzeroCertificate :=
  { subject := normTest 0 2 4, modulus := modulus,
    multiplier := [(1, 12473), (2, -20316)],
    correction := [(1, 34907), (2, -944193), (4, 4296834)], scale := 2512 }
private theorem norm024_checked : norm024.checked = true := by decide +kernel

private def norm025 : NonzeroCertificate :=
  { subject := normTest 0 2 5, modulus := modulus,
    multiplier := [(1, 6651), (2, -10836)],
    correction := [(1, -407), (2, -76824), (4, 456918)], scale := 407 }
private theorem norm025_checked : norm025.checked = true := by decide +kernel

private def norm026 : NonzeroCertificate :=
  { subject := normTest 0 2 6, modulus := modulus,
    multiplier := [(1, -167), (2, 228)],
    correction := [(1, 272), (2, -741)], scale := 229 }
private theorem norm026_checked : norm026.checked = true := by decide +kernel

private def norm030 : NonzeroCertificate :=
  { subject := normTest 0 3 0, modulus := modulus,
    multiplier := [(1, -171), (2, 276)],
    correction := [(1, -4), (2, 1503), (4, -2760)], scale := 4 }
private theorem norm030_checked : norm030.checked = true := by decide +kernel

private def spoke031_0 : NonzeroCertificate :=
  { subject := spokeTest 0 3 1 1 0, modulus := modulus,
    multiplier := [(1, -1209), (2, 1884)],
    correction := [(1, -256), (2, -2304), (4, 471)], scale := 256 }
private theorem spoke031_0_checked : spoke031_0.checked = true := by decide +kernel

private def spoke031_1 : NonzeroCertificate :=
  { subject := spokeTest 0 3 1 1 1, modulus := modulus,
    multiplier := [(1, -1209), (2, 1884)],
    correction := [(1, -768), (2, -14166), (4, 12717)], scale := 768 }
private theorem spoke031_1_checked : spoke031_1.checked = true := by decide +kernel

private def spoke031_2 : NonzeroCertificate :=
  { subject := spokeTest 0 3 1 1 2, modulus := modulus,
    multiplier := [(1, -2025), (2, 1692)],
    correction := [(1, -3049), (2, 10701), (4, -6909)], scale := 1024 }
private theorem spoke031_2_checked : spoke031_2.checked = true := by decide +kernel

private def spoke031_3 : NonzeroCertificate :=
  { subject := spokeTest 0 3 1 1 3, modulus := modulus,
    multiplier := [(1, -5841), (2, 9468)],
    correction := [(1, 5585), (2, -70182), (4, 53652)], scale := 256 }
private theorem spoke031_3_checked : spoke031_3.checked = true := by decide +kernel

private def spoke031_4 : NonzeroCertificate :=
  { subject := spokeTest 0 3 1 1 4, modulus := modulus,
    multiplier := [(1, -2999), (2, 4836)],
    correction := [(1, 7973), (2, -140685), (4, 126945)], scale := 1024 }
private theorem spoke031_4_checked : spoke031_4.checked = true := by decide +kernel

private def spoke031_5 : NonzeroCertificate :=
  { subject := spokeTest 0 3 1 1 5, modulus := modulus,
    multiplier := [(1, -3627), (2, 5652)],
    correction := [(1, -2816), (2, -54360), (4, 50397)], scale := 2816 }
private theorem spoke031_5_checked : spoke031_5.checked = true := by decide +kernel

private def spoke031_6 : NonzeroCertificate :=
  { subject := spokeTest 0 3 1 1 6, modulus := modulus,
    multiplier := [(1, -157), (2, 204)],
    correction := [(1, -727), (2, 1134), (4, -612)], scale := 256 }
private theorem spoke031_6_checked : spoke031_6.checked = true := by decide +kernel

private def norm032 : NonzeroCertificate :=
  { subject := normTest 0 3 2, modulus := modulus,
    multiplier := [(1, 9819), (2, -16020)],
    correction := [(1, 9412), (2, -176787), (4, 395160)], scale := 407 }
private theorem norm032_checked : norm032.checked = true := by decide +kernel

private def norm033 : NonzeroCertificate :=
  { subject := normTest 0 3 3, modulus := modulus,
    multiplier := [(1, -11061), (2, 18540)],
    correction := [(1, 9433), (2, 44235), (4, -54075)], scale := 1628 }
private theorem norm033_checked : norm033.checked = true := by decide +kernel

private def norm034 : NonzeroCertificate :=
  { subject := normTest 0 3 4, modulus := modulus,
    multiplier := [(1, 3457), (2, -5628)],
    correction := [(1, -10472), (2, -25509), (4, 506520)], scale := 101 }
private theorem norm034_checked : norm034.checked = true := by decide +kernel

private def norm035 : NonzeroCertificate :=
  { subject := normTest 0 3 5, modulus := modulus,
    multiplier := [(1, -513), (2, 828)],
    correction := [(1, -44), (2, 117), (4, -3864)], scale := 44 }
private theorem norm035_checked : norm035.checked = true := by decide +kernel

private def norm036 : NonzeroCertificate :=
  { subject := normTest 0 3 6, modulus := modulus,
    multiplier := [(1, -319), (2, 708)],
    correction := [(1, -1361), (2, 10929), (4, -14337)], scale := 404 }
private theorem norm036_checked : norm036.checked = true := by decide +kernel

private def norm040 : NonzeroCertificate :=
  { subject := normTest 0 4 0, modulus := modulus,
    multiplier := [(1, 29847), (2, -48612)],
    correction := [(1, -4387), (2, -1203516), (4, 7413330)], scale := 4387 }
private theorem norm040_checked : norm040.checked = true := by decide +kernel

private def norm041 : NonzeroCertificate :=
  { subject := normTest 0 4 1, modulus := modulus,
    multiplier := [(1, 7503), (2, -12228)],
    correction := [(1, -1139), (2, -167814), (4, 966012)], scale := 1139 }
private theorem norm041_checked : norm041.checked = true := by decide +kernel

private def norm042 : NonzeroCertificate :=
  { subject := normTest 0 4 2, modulus := modulus,
    multiplier := [(1, 12473), (2, -20316)],
    correction := [(1, 34907), (2, -944193), (4, 4296834)], scale := 2512 }
private theorem norm042_checked : norm042.checked = true := by decide +kernel

private def norm043 : NonzeroCertificate :=
  { subject := normTest 0 4 3, modulus := modulus,
    multiplier := [(1, 3457), (2, -5628)],
    correction := [(1, -10472), (2, -25509), (4, 506520)], scale := 101 }
private theorem norm043_checked : norm043.checked = true := by decide +kernel

private def norm044 : NonzeroCertificate :=
  { subject := normTest 0 4 4, modulus := modulus,
    multiplier := [(1, 579), (2, -948)],
    correction := [(1, -5323), (2, 37053), (4, -31758)], scale := 112 }
private theorem norm044_checked : norm044.checked = true := by decide +kernel

private def norm045 : NonzeroCertificate :=
  { subject := normTest 0 4 5, modulus := modulus,
    multiplier := [(1, 3809), (2, -6204)],
    correction := [(1, -229), (2, -59196), (4, 362934)], scale := 229 }
private theorem norm045_checked : norm045.checked = true := by decide +kernel

private def norm046 : NonzeroCertificate :=
  { subject := normTest 0 4 6, modulus := modulus,
    multiplier := [(1, -12237), (2, 19788)],
    correction := [(1, -126076), (2, 1503045), (4, -3878448)], scale := 15943 }
private theorem norm046_checked : norm046.checked = true := by decide +kernel

private def norm050 : NonzeroCertificate :=
  { subject := normTest 0 5 0, modulus := modulus,
    multiplier := [(1, 921), (2, -1500)],
    correction := [(1, -20), (2, -2943), (4, 30750)], scale := 20 }
private theorem norm050_checked : norm050.checked = true := by decide +kernel

private def norm052 : NonzeroCertificate :=
  { subject := normTest 0 5 2, modulus := modulus,
    multiplier := [(1, 6651), (2, -10836)],
    correction := [(1, -407), (2, -76824), (4, 456918)], scale := 407 }
private theorem norm052_checked : norm052.checked = true := by decide +kernel

private def norm053 : NonzeroCertificate :=
  { subject := normTest 0 5 3, modulus := modulus,
    multiplier := [(1, -513), (2, 828)],
    correction := [(1, -44), (2, 117), (4, -3864)], scale := 44 }
private theorem norm053_checked : norm053.checked = true := by decide +kernel

private def norm054 : NonzeroCertificate :=
  { subject := normTest 0 5 4, modulus := modulus,
    multiplier := [(1, 3809), (2, -6204)],
    correction := [(1, -229), (2, -59196), (4, 362934)], scale := 229 }
private theorem norm054_checked : norm054.checked = true := by decide +kernel

private def norm055 : NonzeroCertificate :=
  { subject := normTest 0 5 5, modulus := modulus,
    multiplier := [(1, -1503), (2, 2628)],
    correction := [(1, -148), (2, 3177), (4, -3066)], scale := 148 }
private theorem norm055_checked : norm055.checked = true := by decide +kernel

private def norm056 : NonzeroCertificate :=
  { subject := normTest 0 5 6, modulus := modulus,
    multiplier := [(1, -407), (2, 612)],
    correction := [(1, -628), (2, 12663), (4, -22032)], scale := 628 }
private theorem norm056_checked : norm056.checked = true := by decide +kernel

private def norm060 : NonzeroCertificate :=
  { subject := normTest 0 6 0, modulus := modulus,
    multiplier := [(1, -147), (2, 372)],
    correction := [(1, -164), (2, 1611), (4, -1488)], scale := 164 }
private theorem norm060_checked : norm060.checked = true := by decide +kernel

private def norm061 : NonzeroCertificate :=
  { subject := normTest 0 6 1, modulus := modulus,
    multiplier := [(1, -183), (2, 228)],
    correction := [(1, -272), (2, 4689), (4, -5700)], scale := 272 }
private theorem norm061_checked : norm061.checked = true := by decide +kernel

private def norm062 : NonzeroCertificate :=
  { subject := normTest 0 6 2, modulus := modulus,
    multiplier := [(1, -167), (2, 228)],
    correction := [(1, 272), (2, -741)], scale := 229 }
private theorem norm062_checked : norm062.checked = true := by decide +kernel

private def norm063 : NonzeroCertificate :=
  { subject := normTest 0 6 3, modulus := modulus,
    multiplier := [(1, -319), (2, 708)],
    correction := [(1, -1361), (2, 10929), (4, -14337)], scale := 404 }
private theorem norm063_checked : norm063.checked = true := by decide +kernel

private def norm064 : NonzeroCertificate :=
  { subject := normTest 0 6 4, modulus := modulus,
    multiplier := [(1, -12237), (2, 19788)],
    correction := [(1, -126076), (2, 1503045), (4, -3878448)], scale := 15943 }
private theorem norm064_checked : norm064.checked = true := by decide +kernel

private def norm065 : NonzeroCertificate :=
  { subject := normTest 0 6 5, modulus := modulus,
    multiplier := [(1, -407), (2, 612)],
    correction := [(1, -628), (2, 12663), (4, -22032)], scale := 628 }
private theorem norm065_checked : norm065.checked = true := by decide +kernel

private def norm066 : NonzeroCertificate :=
  { subject := normTest 0 6 6, modulus := modulus,
    multiplier := [(1, -1389), (2, 3468)],
    correction := [(1, 8953), (2, -8973), (4, -867)], scale := 3548 }
private theorem norm066_checked : norm066.checked = true := by decide +kernel

private def norm100 : NonzeroCertificate :=
  { subject := normTest 1 0 0, modulus := modulus,
    multiplier := [(1, -33), (2, 60)],
    correction := [(1, -12), (2, 189), (4, -180)], scale := 12 }
private theorem norm100_checked : norm100.checked = true := by decide +kernel

private def norm101 : NonzeroCertificate :=
  { subject := normTest 1 0 1, modulus := modulus,
    multiplier := [(1, 579), (2, -948)],
    correction := [(1, -48), (2, -5643), (4, 15642)], scale := 48 }
private theorem norm101_checked : norm101.checked = true := by decide +kernel

private def norm102 : NonzeroCertificate :=
  { subject := normTest 1 0 2, modulus := modulus,
    multiplier := [(1, -15), (2, 24)],
    correction := [(1, -1), (2, 36), (4, -96)], scale := 1 }
private theorem norm102_checked : norm102.checked = true := by decide +kernel

private def norm103 : NonzeroCertificate :=
  { subject := normTest 1 0 3, modulus := modulus,
    multiplier := [(1, -3), (2, -12)],
    correction := [(1, -4), (2, 27), (4, 156)], scale := 4 }
private theorem norm103_checked : norm103.checked = true := by decide +kernel

private def norm104 : NonzeroCertificate :=
  { subject := normTest 1 0 4, modulus := modulus,
    multiplier := [(1, -273), (2, 444)],
    correction := [(1, -51), (2, 16740), (4, -73260)], scale := 51 }
private theorem norm104_checked : norm104.checked = true := by decide +kernel

private def norm105 : NonzeroCertificate :=
  { subject := normTest 1 0 5, modulus := modulus,
    multiplier := [(1, 477), (2, -780)],
    correction := [(1, -68), (2, -4905), (4, 19500)], scale := 68 }
private theorem norm105_checked : norm105.checked = true := by decide +kernel

private def norm106 : NonzeroCertificate :=
  { subject := normTest 1 0 6, modulus := modulus,
    multiplier := [(1, -33), (2, 60)],
    correction := [(1, -12), (2, 189), (4, -180)], scale := 12 }
private theorem norm106_checked : norm106.checked = true := by decide +kernel

private def norm110 : NonzeroCertificate :=
  { subject := normTest 1 1 0, modulus := modulus,
    multiplier := [(1, 579), (2, -948)],
    correction := [(1, -48), (2, -5643), (4, 15642)], scale := 48 }
private theorem norm110_checked : norm110.checked = true := by decide +kernel

private def norm111 : NonzeroCertificate :=
  { subject := normTest 1 1 1, modulus := modulus,
    multiplier := [(1, 23), (2, -36)],
    correction := [(1, -12), (2, -315), (4, 324)], scale := 12 }
private theorem norm111_checked : norm111.checked = true := by decide +kernel

private def norm112 : NonzeroCertificate :=
  { subject := normTest 1 1 2, modulus := modulus,
    multiplier := [(1, 533), (2, -876)],
    correction := [(1, -201), (2, -6606), (4, 27594)], scale := 201 }
private theorem norm112_checked : norm112.checked = true := by decide +kernel

private def norm113 : NonzeroCertificate :=
  { subject := normTest 1 1 3, modulus := modulus,
    multiplier := [(1, -79), (2, 132)],
    correction := [(1, -16), (2, 1041), (4, -1188)], scale := 16 }
private theorem norm113_checked : norm113.checked = true := by decide +kernel

private def norm114 : NonzeroCertificate :=
  { subject := normTest 1 1 4, modulus := modulus,
    multiplier := [(1, 125), (2, -204)],
    correction := [(1, -33), (2, -5922), (4, 19278)], scale := 33 }
private theorem norm114_checked : norm114.checked = true := by decide +kernel

private def norm115 : NonzeroCertificate :=
  { subject := normTest 1 1 5, modulus := modulus,
    multiplier := [(1, 473), (2, -732)],
    correction := [(1, -272), (2, -6705), (4, 7686)], scale := 272 }
private theorem norm115_checked : norm115.checked = true := by decide +kernel

private def spoke116_0 : NonzeroCertificate :=
  { subject := spokeTest 1 1 6 2 0, modulus := modulus,
    multiplier := [(1, 1209), (2, -1884)],
    correction := [(1, 8833), (2, -42642), (4, 15072)], scale := 2048 }
private theorem spoke116_0_checked : spoke116_0.checked = true := by decide +kernel

private def spoke116_1 : NonzeroCertificate :=
  { subject := spokeTest 1 1 6 2 1, modulus := modulus,
    multiplier := [(1, 1209), (2, -1884)],
    correction := [(1, 9345), (2, -30780), (4, 2826)], scale := 1536 }
private theorem spoke116_1_checked : spoke116_1.checked = true := by decide +kernel

private def spoke116_2 : NonzeroCertificate :=
  { subject := spokeTest 1 1 6 2 2, modulus := modulus,
    multiplier := [(1, 2997), (2, -4716)],
    correction := [(1, 25618), (2, -131283), (4, 58164)], scale := 4352 }
private theorem spoke116_2_checked : spoke116_2.checked = true := by decide +kernel

private def spoke116_3 : NonzeroCertificate :=
  { subject := spokeTest 1 1 6 2 3, modulus := modulus,
    multiplier := [(1, 74565), (2, -114732)],
    correction := [(1, 457256), (2, -1872972), (4, 296391)], scale := 139264 }
private theorem spoke116_3_checked : spoke116_3.checked = true := by decide +kernel

private def spoke116_4 : NonzeroCertificate :=
  { subject := spokeTest 1 1 6 2 4, modulus := modulus,
    multiplier := [(1, 157), (2, -204)],
    correction := [(1, 686), (2, 1653), (4, -3672)], scale := 256 }
private theorem spoke116_4_checked : spoke116_4.checked = true := by decide +kernel

private def spoke116_5 : NonzeroCertificate :=
  { subject := spokeTest 1 1 6 2 5, modulus := modulus,
    multiplier := [(1, 3627), (2, -5652)],
    correction := [(1, 28547), (2, -80478), (4, -3768)], scale := 4096 }
private theorem spoke116_5_checked : spoke116_5.checked = true := by decide +kernel

private def spoke116_6 : NonzeroCertificate :=
  { subject := spokeTest 1 1 6 2 6, modulus := modulus,
    multiplier := [(1, 2999), (2, -4836)],
    correction := [(1, 34964), (2, -139224), (4, 54405)], scale := 1024 }
private theorem spoke116_6_checked : spoke116_6.checked = true := by decide +kernel

private def norm120 : NonzeroCertificate :=
  { subject := normTest 1 2 0, modulus := modulus,
    multiplier := [(1, -15), (2, 24)],
    correction := [(1, -1), (2, 36), (4, -96)], scale := 1 }
private theorem norm120_checked : norm120.checked = true := by decide +kernel

private def norm121 : NonzeroCertificate :=
  { subject := normTest 1 2 1, modulus := modulus,
    multiplier := [(1, 533), (2, -876)],
    correction := [(1, -201), (2, -6606), (4, 27594)], scale := 201 }
private theorem norm121_checked : norm121.checked = true := by decide +kernel

private def norm122 : NonzeroCertificate :=
  { subject := normTest 1 2 2, modulus := modulus,
    multiplier := [(1, 1107), (2, -1908)],
    correction := [(1, -1363), (2, 9567), (4, -8268)], scale := 256 }
private theorem norm122_checked : norm122.checked = true := by decide +kernel

private def norm123 : NonzeroCertificate :=
  { subject := normTest 1 2 3, modulus := modulus,
    multiplier := [(1, -1197), (2, 1908)],
    correction := [(1, -1628), (2, 24363), (4, -48972)], scale := 431 }
private theorem norm123_checked : norm123.checked = true := by decide +kernel

private def norm124 : NonzeroCertificate :=
  { subject := normTest 1 2 4, modulus := modulus,
    multiplier := [(1, 5947), (2, -9684)],
    correction := [(1, 17137), (2, -552777), (4, 2149848)], scale := 704 }
private theorem norm124_checked : norm124.checked = true := by decide +kernel

private def norm125 : NonzeroCertificate :=
  { subject := normTest 1 2 5, modulus := modulus,
    multiplier := [(1, 17109), (2, -28044)],
    correction := [(1, -7393), (2, -254736), (4, 1252632)], scale := 7393 }
private theorem norm125_checked : norm125.checked = true := by decide +kernel

private def norm126 : NonzeroCertificate :=
  { subject := normTest 1 2 6, modulus := modulus,
    multiplier := [(1, -97), (2, 156)],
    correction := [(1, 280), (2, -1149), (4, 468)], scale := 11 }
private theorem norm126_checked : norm126.checked = true := by decide +kernel

private def norm130 : NonzeroCertificate :=
  { subject := normTest 1 3 0, modulus := modulus,
    multiplier := [(1, -3), (2, -12)],
    correction := [(1, -4), (2, 27), (4, 156)], scale := 4 }
private theorem norm130_checked : norm130.checked = true := by decide +kernel

private def norm131 : NonzeroCertificate :=
  { subject := normTest 1 3 1, modulus := modulus,
    multiplier := [(1, -79), (2, 132)],
    correction := [(1, -16), (2, 1041), (4, -1188)], scale := 16 }
private theorem norm131_checked : norm131.checked = true := by decide +kernel

private def norm132 : NonzeroCertificate :=
  { subject := normTest 1 3 2, modulus := modulus,
    multiplier := [(1, -1197), (2, 1908)],
    correction := [(1, -1628), (2, 24363), (4, -48972)], scale := 431 }
private theorem norm132_checked : norm132.checked = true := by decide +kernel

private def norm133 : NonzeroCertificate :=
  { subject := normTest 1 3 3, modulus := modulus,
    multiplier := [(1, -23427), (2, 41652)],
    correction := [(1, 1183), (2, 343827), (4, -350571)], scale := 22244 }
private theorem norm133_checked : norm133.checked = true := by decide +kernel

private def norm134 : NonzeroCertificate :=
  { subject := normTest 1 3 4, modulus := modulus,
    multiplier := [(1, -1531), (2, 2484)],
    correction := [(1, 3856), (2, 50217), (4, -260820)], scale := 737 }
private theorem norm134_checked : norm134.checked = true := by decide +kernel

private def norm135 : NonzeroCertificate :=
  { subject := normTest 1 3 5, modulus := modulus,
    multiplier := [(1, -27), (2, 36)],
    correction := [(1, -4), (2, 315), (4, -420)], scale := 4 }
private theorem norm135_checked : norm135.checked = true := by decide +kernel

private def norm136 : NonzeroCertificate :=
  { subject := normTest 1 3 6, modulus := modulus,
    multiplier := [(1, -211), (2, 372)],
    correction := [(1, -765), (2, 6891), (4, -8091)], scale := 132 }
private theorem norm136_checked : norm136.checked = true := by decide +kernel

private def norm140 : NonzeroCertificate :=
  { subject := normTest 1 4 0, modulus := modulus,
    multiplier := [(1, -273), (2, 444)],
    correction := [(1, -51), (2, 16740), (4, -73260)], scale := 51 }
private theorem norm140_checked : norm140.checked = true := by decide +kernel

private def norm141 : NonzeroCertificate :=
  { subject := normTest 1 4 1, modulus := modulus,
    multiplier := [(1, 125), (2, -204)],
    correction := [(1, -33), (2, -5922), (4, 19278)], scale := 33 }
private theorem norm141_checked : norm141.checked = true := by decide +kernel

private def norm142 : NonzeroCertificate :=
  { subject := normTest 1 4 2, modulus := modulus,
    multiplier := [(1, 5947), (2, -9684)],
    correction := [(1, 17137), (2, -552777), (4, 2149848)], scale := 704 }
private theorem norm142_checked : norm142.checked = true := by decide +kernel

private def norm143 : NonzeroCertificate :=
  { subject := normTest 1 4 3, modulus := modulus,
    multiplier := [(1, -1531), (2, 2484)],
    correction := [(1, 3856), (2, 50217), (4, -260820)], scale := 737 }
private theorem norm143_checked : norm143.checked = true := by decide +kernel

private def spoke144_0 : NonzeroCertificate :=
  { subject := spokeTest 1 4 4 2 0, modulus := modulus,
    multiplier := [(1, -1209), (2, 1884)],
    correction := [(1, 10625), (2, -33768), (4, 23079)], scale := 256 }
private theorem spoke144_0_checked : spoke144_0.checked = true := by decide +kernel

private def spoke144_1 : NonzeroCertificate :=
  { subject := spokeTest 1 4 4 2 1, modulus := modulus,
    multiplier := [(1, -1209), (2, 1884)],
    correction := [(1, 10113), (2, -45630), (4, 35325)], scale := 768 }
private theorem spoke144_1_checked : spoke144_1.checked = true := by decide +kernel

private def spoke144_2 : NonzeroCertificate :=
  { subject := spokeTest 1 4 4 2 2, modulus := modulus,
    multiplier := [(1, -2025), (2, 1692)],
    correction := [(1, 15176), (2, -28827), (4, 13395)], scale := 1024 }
private theorem spoke144_2_checked : spoke144_2.checked = true := by decide +kernel

private def spoke144_3 : NonzeroCertificate :=
  { subject := spokeTest 1 4 4 2 3, modulus := modulus,
    multiplier := [(1, -5841), (2, 9468)],
    correction := [(1, 58154), (2, -225486), (4, 167268)], scale := 256 }
private theorem spoke144_3_checked : spoke144_3.checked = true := by decide +kernel

private def spoke144_4 : NonzeroCertificate :=
  { subject := spokeTest 1 4 4 2 4, modulus := modulus,
    multiplier := [(1, -2999), (2, 4836)],
    correction := [(1, 34964), (2, -220197), (4, 184977)], scale := 1024 }
private theorem spoke144_4_checked : spoke144_4.checked = true := by decide +kernel

private def spoke144_5 : NonzeroCertificate :=
  { subject := spokeTest 1 4 4 2 5, modulus := modulus,
    multiplier := [(1, -3627), (2, 5652)],
    correction := [(1, 29827), (2, -148752), (4, 118221)], scale := 2816 }
private theorem spoke144_5_checked : spoke144_5.checked = true := by decide +kernel

private def spoke144_6 : NonzeroCertificate :=
  { subject := spokeTest 1 4 4 2 6, modulus := modulus,
    multiplier := [(1, -157), (2, 204)],
    correction := [(1, 686), (2, -2586), (4, 1836)], scale := 256 }
private theorem spoke144_6_checked : spoke144_6.checked = true := by decide +kernel

private def norm145 : NonzeroCertificate :=
  { subject := normTest 1 4 5, modulus := modulus,
    multiplier := [(1, 477), (2, -780)],
    correction := [(1, -153), (2, -19980), (4, 58500)], scale := 153 }
private theorem norm145_checked : norm145.checked = true := by decide +kernel

private def norm146 : NonzeroCertificate :=
  { subject := normTest 1 4 6, modulus := modulus,
    multiplier := [(1, -155), (2, 252)],
    correction := [(1, -1428), (2, 21501), (4, -52164)], scale := 33 }
private theorem norm146_checked : norm146.checked = true := by decide +kernel

private def norm150 : NonzeroCertificate :=
  { subject := normTest 1 5 0, modulus := modulus,
    multiplier := [(1, 477), (2, -780)],
    correction := [(1, -68), (2, -4905), (4, 19500)], scale := 68 }
private theorem norm150_checked : norm150.checked = true := by decide +kernel

private def norm151 : NonzeroCertificate :=
  { subject := normTest 1 5 1, modulus := modulus,
    multiplier := [(1, 473), (2, -732)],
    correction := [(1, -272), (2, -6705), (4, 7686)], scale := 272 }
private theorem norm151_checked : norm151.checked = true := by decide +kernel

private def norm152 : NonzeroCertificate :=
  { subject := normTest 1 5 2, modulus := modulus,
    multiplier := [(1, 17109), (2, -28044)],
    correction := [(1, -7393), (2, -254736), (4, 1252632)], scale := 7393 }
private theorem norm152_checked : norm152.checked = true := by decide +kernel

private def norm153 : NonzeroCertificate :=
  { subject := normTest 1 5 3, modulus := modulus,
    multiplier := [(1, -27), (2, 36)],
    correction := [(1, -4), (2, 315), (4, -420)], scale := 4 }
private theorem norm153_checked : norm153.checked = true := by decide +kernel

private def norm154 : NonzeroCertificate :=
  { subject := normTest 1 5 4, modulus := modulus,
    multiplier := [(1, 477), (2, -780)],
    correction := [(1, -153), (2, -19980), (4, 58500)], scale := 153 }
private theorem norm154_checked : norm154.checked = true := by decide +kernel

private def norm155 : NonzeroCertificate :=
  { subject := normTest 1 5 5, modulus := modulus,
    multiplier := [(1, 4041), (2, -6300)],
    correction := [(1, -2516), (2, -59013), (4, 60900)], scale := 2516 }
private theorem norm155_checked : norm155.checked = true := by decide +kernel

private def norm156 : NonzeroCertificate :=
  { subject := normTest 1 5 6, modulus := modulus,
    multiplier := [(1, 125), (2, -204)],
    correction := [(1, -4), (2, -4161), (4, 7956)], scale := 4 }
private theorem norm156_checked : norm156.checked = true := by decide +kernel

private def norm160 : NonzeroCertificate :=
  { subject := normTest 1 6 0, modulus := modulus,
    multiplier := [(1, -33), (2, 60)],
    correction := [(1, -12), (2, 189), (4, -180)], scale := 12 }
private theorem norm160_checked : norm160.checked = true := by decide +kernel

private def spoke161_0 : NonzeroCertificate :=
  { subject := spokeTest 1 6 1 2 0, modulus := modulus,
    multiplier := [(1, 1209), (2, -1884)],
    correction := [(1, 8833), (2, -42642), (4, 15072)], scale := 2048 }
private theorem spoke161_0_checked : spoke161_0.checked = true := by decide +kernel

private def spoke161_1 : NonzeroCertificate :=
  { subject := spokeTest 1 6 1 2 1, modulus := modulus,
    multiplier := [(1, 1209), (2, -1884)],
    correction := [(1, 9345), (2, -30780), (4, 2826)], scale := 1536 }
private theorem spoke161_1_checked : spoke161_1.checked = true := by decide +kernel

private def spoke161_2 : NonzeroCertificate :=
  { subject := spokeTest 1 6 1 2 2, modulus := modulus,
    multiplier := [(1, 2997), (2, -4716)],
    correction := [(1, 25618), (2, -131283), (4, 58164)], scale := 4352 }
private theorem spoke161_2_checked : spoke161_2.checked = true := by decide +kernel

private def spoke161_3 : NonzeroCertificate :=
  { subject := spokeTest 1 6 1 2 3, modulus := modulus,
    multiplier := [(1, 74565), (2, -114732)],
    correction := [(1, 457256), (2, -1872972), (4, 296391)], scale := 139264 }
private theorem spoke161_3_checked : spoke161_3.checked = true := by decide +kernel

private def spoke161_4 : NonzeroCertificate :=
  { subject := spokeTest 1 6 1 2 4, modulus := modulus,
    multiplier := [(1, 157), (2, -204)],
    correction := [(1, 686), (2, 1653), (4, -3672)], scale := 256 }
private theorem spoke161_4_checked : spoke161_4.checked = true := by decide +kernel

private def spoke161_5 : NonzeroCertificate :=
  { subject := spokeTest 1 6 1 2 5, modulus := modulus,
    multiplier := [(1, 3627), (2, -5652)],
    correction := [(1, 28547), (2, -80478), (4, -3768)], scale := 4096 }
private theorem spoke161_5_checked : spoke161_5.checked = true := by decide +kernel

private def spoke161_6 : NonzeroCertificate :=
  { subject := spokeTest 1 6 1 2 6, modulus := modulus,
    multiplier := [(1, 2999), (2, -4836)],
    correction := [(1, 34964), (2, -139224), (4, 54405)], scale := 1024 }
private theorem spoke161_6_checked : spoke161_6.checked = true := by decide +kernel

private def norm162 : NonzeroCertificate :=
  { subject := normTest 1 6 2, modulus := modulus,
    multiplier := [(1, -97), (2, 156)],
    correction := [(1, 280), (2, -1149), (4, 468)], scale := 11 }
private theorem norm162_checked : norm162.checked = true := by decide +kernel

private def norm163 : NonzeroCertificate :=
  { subject := normTest 1 6 3, modulus := modulus,
    multiplier := [(1, -211), (2, 372)],
    correction := [(1, -765), (2, 6891), (4, -8091)], scale := 132 }
private theorem norm163_checked : norm163.checked = true := by decide +kernel

private def norm164 : NonzeroCertificate :=
  { subject := normTest 1 6 4, modulus := modulus,
    multiplier := [(1, -155), (2, 252)],
    correction := [(1, -1428), (2, 21501), (4, -52164)], scale := 33 }
private theorem norm164_checked : norm164.checked = true := by decide +kernel

private def norm165 : NonzeroCertificate :=
  { subject := normTest 1 6 5, modulus := modulus,
    multiplier := [(1, 125), (2, -204)],
    correction := [(1, -4), (2, -4161), (4, 7956)], scale := 4 }
private theorem norm165_checked : norm165.checked = true := by decide +kernel

private def norm166 : NonzeroCertificate :=
  { subject := normTest 1 6 6, modulus := modulus,
    multiplier := [(1, -211), (2, 372)],
    correction := [(1, 1767), (2, -2637), (4, 837)], scale := 132 }
private theorem norm166_checked : norm166.checked = true := by decide +kernel

private def norm200 : NonzeroCertificate :=
  { subject := normTest 2 0 0, modulus := modulus,
    multiplier := [(1, -1107), (2, 1908)],
    correction := [(1, 2150), (2, -4392), (4, 2226)], scale := 64 }
private theorem norm200_checked : norm200.checked = true := by decide +kernel

private def norm201 : NonzeroCertificate :=
  { subject := normTest 2 0 1, modulus := modulus,
    multiplier := [(1, 3267), (2, -5364)],
    correction := [(1, -7202), (2, 24318), (4, 39336)], scale := 668 }
private theorem norm201_checked : norm201.checked = true := by decide +kernel

private def norm202 : NonzeroCertificate :=
  { subject := normTest 2 0 2, modulus := modulus,
    multiplier := [(1, 3537), (2, -6012)],
    correction := [(1, -4030), (2, 1575), (4, 19038)], scale := 493 }
private theorem norm202_checked : norm202.checked = true := by decide +kernel

private def norm203 : NonzeroCertificate :=
  { subject := normTest 2 0 3, modulus := modulus,
    multiplier := [(1, -3627), (2, 5652)],
    correction := [(1, 9857), (2, -8037), (4, -26376)], scale := 1024 }
private theorem norm203_checked : norm203.checked = true := by decide +kernel

private def norm204 : NonzeroCertificate :=
  { subject := normTest 2 0 4, modulus := modulus,
    multiplier := [(1, 278883), (2, -454068)],
    correction := [(1, -1413718), (2, -4596579), (4, 63947910)], scale := 19303 }
private theorem norm204_checked : norm204.checked = true := by decide +kernel

private def norm205 : NonzeroCertificate :=
  { subject := normTest 2 0 5, modulus := modulus,
    multiplier := [(1, 47529), (2, -77724)],
    correction := [(1, -104530), (2, 450432), (4, 1101090)], scale := 9472 }
private theorem norm205_checked : norm205.checked = true := by decide +kernel

private def norm206 : NonzeroCertificate :=
  { subject := normTest 2 0 6, modulus := modulus,
    multiplier := [(1, -621), (2, 396)],
    correction := [(1, -1117), (2, 1521), (4, -528)], scale := 496 }
private theorem norm206_checked : norm206.checked = true := by decide +kernel

private def norm210 : NonzeroCertificate :=
  { subject := normTest 2 1 0, modulus := modulus,
    multiplier := [(1, 3267), (2, -5364)],
    correction := [(1, -7202), (2, 24318), (4, 39336)], scale := 668 }
private theorem norm210_checked : norm210.checked = true := by decide +kernel

private def norm211 : NonzeroCertificate :=
  { subject := normTest 2 1 1, modulus := modulus,
    multiplier := [(1, 3645), (2, -6732)],
    correction := [(1, -8842), (2, 43236), (4, -34782)], scale := 1552 }
private theorem norm211_checked : norm211.checked = true := by decide +kernel

private def norm212 : NonzeroCertificate :=
  { subject := normTest 2 1 2, modulus := modulus,
    multiplier := [(1, 12609), (2, -20700)],
    correction := [(1, -17518), (2, -23481), (4, 531300)], scale := 4909 }
private theorem norm212_checked : norm212.checked = true := by decide +kernel

private def norm213 : NonzeroCertificate :=
  { subject := normTest 2 1 3, modulus := modulus,
    multiplier := [(1, -819), (2, 1332)],
    correction := [(1, 2453), (2, -9765), (4, 5772)], scale := 4 }
private theorem norm213_checked : norm213.checked = true := by decide +kernel

private def norm214 : NonzeroCertificate :=
  { subject := normTest 2 1 4, modulus := modulus,
    multiplier := [(1, 73845), (2, -120492)],
    correction := [(1, -393194), (2, 386739), (4, 7872144)], scale := 23969 }
private theorem norm214_checked : norm214.checked = true := by decide +kernel

private def norm215 : NonzeroCertificate :=
  { subject := normTest 2 1 5, modulus := modulus,
    multiplier := [(1, 2115), (2, -3636)],
    correction := [(1, -5122), (2, 28854), (4, -19392)], scale := 892 }
private theorem norm215_checked : norm215.checked = true := by decide +kernel

private def norm216 : NonzeroCertificate :=
  { subject := normTest 2 1 6, modulus := modulus,
    multiplier := [(1, -3213), (2, 5004)],
    correction := [(1, -4841), (2, 57825), (4, -101748)], scale := 1628 }
private theorem norm216_checked : norm216.checked = true := by decide +kernel

private def norm220 : NonzeroCertificate :=
  { subject := normTest 2 2 0, modulus := modulus,
    multiplier := [(1, 3537), (2, -6012)],
    correction := [(1, -4030), (2, 1575), (4, 19038)], scale := 493 }
private theorem norm220_checked : norm220.checked = true := by decide +kernel

private def norm221 : NonzeroCertificate :=
  { subject := normTest 2 2 1, modulus := modulus,
    multiplier := [(1, 12609), (2, -20700)],
    correction := [(1, -17518), (2, -23481), (4, 531300)], scale := 4909 }
private theorem norm221_checked : norm221.checked = true := by decide +kernel

private def norm222 : NonzeroCertificate :=
  { subject := normTest 2 2 2, modulus := modulus,
    multiplier := [(1, 81), (2, -252)],
    correction := [(1, -101), (2, 558), (4, -462)], scale := 20 }
private theorem norm222_checked : norm222.checked = true := by decide +kernel

private def norm223 : NonzeroCertificate :=
  { subject := normTest 2 2 3, modulus := modulus,
    multiplier := [(1, -11475), (2, 18612)],
    correction := [(1, 10634), (2, 111519), (4, -384648)], scale := 841 }
private theorem norm223_checked : norm223.checked = true := by decide +kernel

private def norm224 : NonzeroCertificate :=
  { subject := normTest 2 2 4, modulus := modulus,
    multiplier := [(1, 346167), (2, -563940)],
    correction := [(1, -437731), (2, -18953154), (4, 113445930)], scale := 91564 }
private theorem norm224_checked : norm224.checked = true := by decide +kernel

private def norm225 : NonzeroCertificate :=
  { subject := normTest 2 2 5, modulus := modulus,
    multiplier := [(1, 78381), (2, -128268)],
    correction := [(1, -108118), (2, -139365), (4, 4767294)], scale := 29737 }
private theorem norm225_checked : norm225.checked = true := by decide +kernel

private def norm226 : NonzeroCertificate :=
  { subject := normTest 2 2 6, modulus := modulus,
    multiplier := [(1, -6021), (2, 9324)],
    correction := [(1, 2798), (2, -38331), (4, 12432)], scale := 3223 }
private theorem norm226_checked : norm226.checked = true := by decide +kernel

private def norm230 : NonzeroCertificate :=
  { subject := normTest 2 3 0, modulus := modulus,
    multiplier := [(1, -3627), (2, 5652)],
    correction := [(1, 9857), (2, -8037), (4, -26376)], scale := 1024 }
private theorem norm230_checked : norm230.checked = true := by decide +kernel

private def norm231 : NonzeroCertificate :=
  { subject := normTest 2 3 1, modulus := modulus,
    multiplier := [(1, -819), (2, 1332)],
    correction := [(1, 2453), (2, -9765), (4, 5772)], scale := 4 }
private theorem norm231_checked : norm231.checked = true := by decide +kernel

private def norm232 : NonzeroCertificate :=
  { subject := normTest 2 3 2, modulus := modulus,
    multiplier := [(1, -11475), (2, 18612)],
    correction := [(1, 10634), (2, 111519), (4, -384648)], scale := 841 }
private theorem norm232_checked : norm232.checked = true := by decide +kernel

private def norm233 : NonzeroCertificate :=
  { subject := normTest 2 3 3, modulus := modulus,
    multiplier := [(1, 189), (2, -2124)],
    correction := [(1, -1009), (2, 9666), (4, -8673)], scale := 64 }
private theorem norm233_checked : norm233.checked = true := by decide +kernel

private def norm234 : NonzeroCertificate :=
  { subject := normTest 2 3 4, modulus := modulus,
    multiplier := [(1, -819), (2, 1332)],
    correction := [(1, 7250), (2, -16353), (4, -102120)], scale := 121 }
private theorem norm234_checked : norm234.checked = true := by decide +kernel

private def norm235 : NonzeroCertificate :=
  { subject := normTest 2 3 5, modulus := modulus,
    multiplier := [(1, -9315), (2, 15156)],
    correction := [(1, 27881), (2, -148509), (4, 50520)], scale := 64 }
private theorem norm235_checked : norm235.checked = true := by decide +kernel

private def norm236 : NonzeroCertificate :=
  { subject := normTest 2 3 6, modulus := modulus,
    multiplier := [(1, -153), (2, -36)],
    correction := [(1, -635), (2, 2286), (4, 573)], scale := 176 }
private theorem norm236_checked : norm236.checked = true := by decide +kernel

private def norm240 : NonzeroCertificate :=
  { subject := normTest 2 4 0, modulus := modulus,
    multiplier := [(1, 278883), (2, -454068)],
    correction := [(1, -1413718), (2, -4596579), (4, 63947910)], scale := 19303 }
private theorem norm240_checked : norm240.checked = true := by decide +kernel

private def norm241 : NonzeroCertificate :=
  { subject := normTest 2 4 1, modulus := modulus,
    multiplier := [(1, 73845), (2, -120492)],
    correction := [(1, -393194), (2, 386739), (4, 7872144)], scale := 23969 }
private theorem norm241_checked : norm241.checked = true := by decide +kernel

private def norm242 : NonzeroCertificate :=
  { subject := normTest 2 4 2, modulus := modulus,
    multiplier := [(1, 346167), (2, -563940)],
    correction := [(1, -437731), (2, -18953154), (4, 113445930)], scale := 91564 }
private theorem norm242_checked : norm242.checked = true := by decide +kernel

private def norm243 : NonzeroCertificate :=
  { subject := normTest 2 4 3, modulus := modulus,
    multiplier := [(1, -819), (2, 1332)],
    correction := [(1, 7250), (2, -16353), (4, -102120)], scale := 121 }
private theorem norm243_checked : norm243.checked = true := by decide +kernel

private def norm244 : NonzeroCertificate :=
  { subject := normTest 2 4 4, modulus := modulus,
    multiplier := [(1, 54081), (2, -88380)],
    correction := [(1, -929893), (2, 5626134), (4, -4698870)], scale := 10516 }
private theorem norm244_checked : norm244.checked = true := by decide +kernel

private def norm245 : NonzeroCertificate :=
  { subject := normTest 2 4 5, modulus := modulus,
    multiplier := [(1, 116271), (2, -189828)],
    correction := [(1, -618142), (2, 1548225), (4, 8384070)], scale := 36787 }
private theorem norm245_checked : norm245.checked = true := by decide +kernel

private def norm246 : NonzeroCertificate :=
  { subject := normTest 2 4 6, modulus := modulus,
    multiplier := [(1, -115749), (2, 187884)],
    correction := [(1, -877354), (2, 11823093), (4, -34821168)], scale := 67111 }
private theorem norm246_checked : norm246.checked = true := by decide +kernel

private def norm250 : NonzeroCertificate :=
  { subject := normTest 2 5 0, modulus := modulus,
    multiplier := [(1, 47529), (2, -77724)],
    correction := [(1, -104530), (2, 450432), (4, 1101090)], scale := 9472 }
private theorem norm250_checked : norm250.checked = true := by decide +kernel

private def norm251 : NonzeroCertificate :=
  { subject := normTest 2 5 1, modulus := modulus,
    multiplier := [(1, 2115), (2, -3636)],
    correction := [(1, -5122), (2, 28854), (4, -19392)], scale := 892 }
private theorem norm251_checked : norm251.checked = true := by decide +kernel

private def norm252 : NonzeroCertificate :=
  { subject := normTest 2 5 2, modulus := modulus,
    multiplier := [(1, 78381), (2, -128268)],
    correction := [(1, -108118), (2, -139365), (4, 4767294)], scale := 29737 }
private theorem norm252_checked : norm252.checked = true := by decide +kernel

private def norm253 : NonzeroCertificate :=
  { subject := normTest 2 5 3, modulus := modulus,
    multiplier := [(1, -9315), (2, 15156)],
    correction := [(1, 27881), (2, -148509), (4, 50520)], scale := 64 }
private theorem norm253_checked : norm253.checked = true := by decide +kernel

private def norm254 : NonzeroCertificate :=
  { subject := normTest 2 5 4, modulus := modulus,
    multiplier := [(1, 116271), (2, -189828)],
    correction := [(1, -618142), (2, 1548225), (4, 8384070)], scale := 36787 }
private theorem norm254_checked : norm254.checked = true := by decide +kernel

private def norm255 : NonzeroCertificate :=
  { subject := normTest 2 5 5, modulus := modulus,
    multiplier := [(1, 1107), (2, -1908)],
    correction := [(1, -2662), (2, 17496), (4, -14946)], scale := 448 }
private theorem norm255_checked : norm255.checked = true := by decide +kernel

private def norm256 : NonzeroCertificate :=
  { subject := normTest 2 5 6, modulus := modulus,
    multiplier := [(1, -14517), (2, 23148)],
    correction := [(1, -22309), (2, 315945), (4, -709872)], scale := 7792 }
private theorem norm256_checked : norm256.checked = true := by decide +kernel

private def norm260 : NonzeroCertificate :=
  { subject := normTest 2 6 0, modulus := modulus,
    multiplier := [(1, -621), (2, 396)],
    correction := [(1, -1117), (2, 1521), (4, -528)], scale := 496 }
private theorem norm260_checked : norm260.checked = true := by decide +kernel

private def norm261 : NonzeroCertificate :=
  { subject := normTest 2 6 1, modulus := modulus,
    multiplier := [(1, -3213), (2, 5004)],
    correction := [(1, -4841), (2, 57825), (4, -101748)], scale := 1628 }
private theorem norm261_checked : norm261.checked = true := by decide +kernel

private def norm262 : NonzeroCertificate :=
  { subject := normTest 2 6 2, modulus := modulus,
    multiplier := [(1, -6021), (2, 9324)],
    correction := [(1, 2798), (2, -38331), (4, 12432)], scale := 3223 }
private theorem norm262_checked : norm262.checked = true := by decide +kernel

private def norm263 : NonzeroCertificate :=
  { subject := normTest 2 6 3, modulus := modulus,
    multiplier := [(1, -153), (2, -36)],
    correction := [(1, -635), (2, 2286), (4, 573)], scale := 176 }
private theorem norm263_checked : norm263.checked = true := by decide +kernel

private def norm264 : NonzeroCertificate :=
  { subject := normTest 2 6 4, modulus := modulus,
    multiplier := [(1, -115749), (2, 187884)],
    correction := [(1, -877354), (2, 11823093), (4, -34821168)], scale := 67111 }
private theorem norm264_checked : norm264.checked = true := by decide +kernel

private def norm265 : NonzeroCertificate :=
  { subject := normTest 2 6 5, modulus := modulus,
    multiplier := [(1, -14517), (2, 23148)],
    correction := [(1, -22309), (2, 315945), (4, -709872)], scale := 7792 }
private theorem norm265_checked : norm265.checked = true := by decide +kernel

private def norm266 : NonzeroCertificate :=
  { subject := normTest 2 6 6, modulus := modulus,
    multiplier := [(1, -2781), (2, 10188)],
    correction := [(1, 11089), (2, -26226), (4, 14433)], scale := 2816 }
private theorem norm266_checked : norm266.checked = true := by decide +kernel

private def norm300 : NonzeroCertificate :=
  { subject := normTest 3 0 0, modulus := modulus,
    multiplier := [(1, 513), (2, -828)],
    correction := [(1, -20), (2, -2745), (4, 2760)], scale := 20 }
private theorem norm300_checked : norm300.checked = true := by decide +kernel

private def norm301 : NonzeroCertificate :=
  { subject := normTest 3 0 1, modulus := modulus,
    multiplier := [(1, -513), (2, 828)],
    correction := [(1, -64), (2, 5067), (4, -13524)], scale := 64 }
private theorem norm301_checked : norm301.checked = true := by decide +kernel

private def norm302 : NonzeroCertificate :=
  { subject := normTest 3 0 2, modulus := modulus,
    multiplier := [(1, -819), (2, 1332)],
    correction := [(1, 818), (2, 1935), (4, -6216)], scale := 1 }
private theorem norm302_checked : norm302.checked = true := by decide +kernel

private def norm303 : NonzeroCertificate :=
  { subject := normTest 3 0 3, modulus := modulus,
    multiplier := [(1, -315), (2, 468)],
    correction := [(1, -319), (2, 4527), (4, -6045)], scale := 4 }
private theorem norm303_checked : norm303.checked = true := by decide +kernel

private def norm304 : NonzeroCertificate :=
  { subject := normTest 3 0 4, modulus := modulus,
    multiplier := [(1, 128547), (2, -209268)],
    correction := [(1, 381418), (2, -7864443), (4, 34180440)], scale := 4223 }
private theorem norm304_checked : norm304.checked = true := by decide +kernel

private def norm305 : NonzeroCertificate :=
  { subject := normTest 3 0 5, modulus := modulus,
    multiplier := [(1, -513), (2, 828)],
    correction := [(1, -140), (2, 5409), (4, -20424)], scale := 140 }
private theorem norm305_checked : norm305.checked = true := by decide +kernel

private def norm306 : NonzeroCertificate :=
  { subject := normTest 3 0 6, modulus := modulus,
    multiplier := [(1, -9909), (2, 23148)],
    correction := [(1, 12835), (2, 65889), (4, -82947)], scale := 16892 }
private theorem norm306_checked : norm306.checked = true := by decide +kernel

private def norm310 : NonzeroCertificate :=
  { subject := normTest 3 1 0, modulus := modulus,
    multiplier := [(1, -513), (2, 828)],
    correction := [(1, -64), (2, 5067), (4, -13524)], scale := 64 }
private theorem norm310_checked : norm310.checked = true := by decide +kernel

private def norm311 : NonzeroCertificate :=
  { subject := normTest 3 1 1, modulus := modulus,
    multiplier := [(1, -2943), (2, 4932)],
    correction := [(1, -916), (2, 41787), (4, -41100)], scale := 916 }
private theorem norm311_checked : norm311.checked = true := by decide +kernel

private def norm312 : NonzeroCertificate :=
  { subject := normTest 3 1 2, modulus := modulus,
    multiplier := [(1, -5355), (2, 8676)],
    correction := [(1, 4394), (2, 68355), (4, -274740)], scale := 961 }
private theorem norm312_checked : norm312.checked = true := by decide +kernel

private def norm313 : NonzeroCertificate :=
  { subject := normTest 3 1 3, modulus := modulus,
    multiplier := [(1, -12483), (2, 20916)],
    correction := [(1, -14531), (2, 164763), (4, -176043)], scale := 2048 }
private theorem norm313_checked : norm313.checked = true := by decide +kernel

private def norm314 : NonzeroCertificate :=
  { subject := normTest 3 1 4, modulus := modulus,
    multiplier := [(1, -30051), (2, 48852)],
    correction := [(1, -94322), (2, 1431279), (4, -4510668)], scale := 4169 }
private theorem norm314_checked : norm314.checked = true := by decide +kernel

private def norm315 : NonzeroCertificate :=
  { subject := normTest 3 1 5, modulus := modulus,
    multiplier := [(1, -1107), (2, 1908)],
    correction := [(1, -512), (2, 16425), (4, -18444)], scale := 512 }
private theorem norm315_checked : norm315.checked = true := by decide +kernel

private def norm316 : NonzeroCertificate :=
  { subject := normTest 3 1 6, modulus := modulus,
    multiplier := [(1, -1917), (2, -4788)],
    correction := [(1, -1465), (2, 51021), (4, 129675)], scale := 7216 }
private theorem norm316_checked : norm316.checked = true := by decide +kernel

private def norm320 : NonzeroCertificate :=
  { subject := normTest 3 2 0, modulus := modulus,
    multiplier := [(1, -819), (2, 1332)],
    correction := [(1, 818), (2, 1935), (4, -6216)], scale := 1 }
private theorem norm320_checked : norm320.checked = true := by decide +kernel

private def norm321 : NonzeroCertificate :=
  { subject := normTest 3 2 1, modulus := modulus,
    multiplier := [(1, -5355), (2, 8676)],
    correction := [(1, 4394), (2, 68355), (4, -274740)], scale := 961 }
private theorem norm321_checked : norm321.checked = true := by decide +kernel

private def norm322 : NonzeroCertificate :=
  { subject := normTest 3 2 2, modulus := modulus,
    multiplier := [(1, -315), (2, 468)],
    correction := [(1, 929), (2, -2493), (4, 1560)], scale := 16 }
private theorem norm322_checked : norm322.checked = true := by decide +kernel

private def norm323 : NonzeroCertificate :=
  { subject := normTest 3 2 3, modulus := modulus,
    multiplier := [(1, -35955), (2, 58356)],
    correction := [(1, -37636), (2, 726372), (4, -1512393)], scale := 1681 }
private theorem norm323_checked : norm323.checked = true := by decide +kernel

private def norm324 : NonzeroCertificate :=
  { subject := normTest 3 2 4, modulus := modulus,
    multiplier := [(1, -14841), (2, 24156)],
    correction := [(1, -74381), (2, 1380681), (4, -5330424)], scale := 176 }
private theorem norm324_checked : norm324.checked = true := by decide +kernel

private def norm325 : NonzeroCertificate :=
  { subject := normTest 3 2 5, modulus := modulus,
    multiplier := [(1, -34443), (2, 55764)],
    correction := [(1, 22994), (2, 530055), (4, -2490792)], scale := 11449 }
private theorem norm325_checked : norm325.checked = true := by decide +kernel

private def norm326 : NonzeroCertificate :=
  { subject := normTest 3 2 6, modulus := modulus,
    multiplier := [(1, -1449), (2, 1692)],
    correction := [(1, 6964), (2, -12924), (4, 3525)], scale := 3179 }
private theorem norm326_checked : norm326.checked = true := by decide +kernel

private def norm330 : NonzeroCertificate :=
  { subject := normTest 3 3 0, modulus := modulus,
    multiplier := [(1, -315), (2, 468)],
    correction := [(1, -319), (2, 4527), (4, -6045)], scale := 4 }
private theorem norm330_checked : norm330.checked = true := by decide +kernel

private def norm331 : NonzeroCertificate :=
  { subject := normTest 3 3 1, modulus := modulus,
    multiplier := [(1, -12483), (2, 20916)],
    correction := [(1, -14531), (2, 164763), (4, -176043)], scale := 2048 }
private theorem norm331_checked : norm331.checked = true := by decide +kernel

private def norm332 : NonzeroCertificate :=
  { subject := normTest 3 3 2, modulus := modulus,
    multiplier := [(1, -35955), (2, 58356)],
    correction := [(1, -37636), (2, 726372), (4, -1512393)], scale := 1681 }
private theorem norm332_checked : norm332.checked = true := by decide +kernel

private def norm333 : NonzeroCertificate :=
  { subject := normTest 3 3 3, modulus := modulus,
    multiplier := [(1, -20529), (2, 33660)],
    correction := [(1, -21917), (2, 288045), (4, -266475)], scale := 1388 }
private theorem norm333_checked : norm333.checked = true := by decide +kernel

private def norm334 : NonzeroCertificate :=
  { subject := normTest 3 3 4, modulus := modulus,
    multiplier := [(1, -346671), (2, 564228)],
    correction := [(1, -351940), (2, 11263608), (4, -58068465)], scale := 5269 }
private theorem norm334_checked : norm334.checked = true := by decide +kernel

private def norm335 : NonzeroCertificate :=
  { subject := normTest 3 3 5, modulus := modulus,
    multiplier := [(1, -315), (2, 468)],
    correction := [(1, -415), (2, 3663), (4, -5109)], scale := 100 }
private theorem norm335_checked : norm335.checked = true := by decide +kernel

private def norm336 : NonzeroCertificate :=
  { subject := normTest 3 3 6, modulus := modulus,
    multiplier := [(1, -16857), (2, 34524)],
    correction := [(1, -47525), (2, 584505), (4, -756651)], scale := 30668 }
private theorem norm336_checked : norm336.checked = true := by decide +kernel

private def norm340 : NonzeroCertificate :=
  { subject := normTest 3 4 0, modulus := modulus,
    multiplier := [(1, 128547), (2, -209268)],
    correction := [(1, 381418), (2, -7864443), (4, 34180440)], scale := 4223 }
private theorem norm340_checked : norm340.checked = true := by decide +kernel

private def norm341 : NonzeroCertificate :=
  { subject := normTest 3 4 1, modulus := modulus,
    multiplier := [(1, -30051), (2, 48852)],
    correction := [(1, -94322), (2, 1431279), (4, -4510668)], scale := 4169 }
private theorem norm341_checked : norm341.checked = true := by decide +kernel

private def norm342 : NonzeroCertificate :=
  { subject := normTest 3 4 2, modulus := modulus,
    multiplier := [(1, -14841), (2, 24156)],
    correction := [(1, -74381), (2, 1380681), (4, -5330424)], scale := 176 }
private theorem norm342_checked : norm342.checked = true := by decide +kernel

private def norm343 : NonzeroCertificate :=
  { subject := normTest 3 4 3, modulus := modulus,
    multiplier := [(1, -346671), (2, 564228)],
    correction := [(1, -351940), (2, 11263608), (4, -58068465)], scale := 5269 }
private theorem norm343_checked : norm343.checked = true := by decide +kernel

private def norm344 : NonzeroCertificate :=
  { subject := normTest 3 4 4, modulus := modulus,
    multiplier := [(1, 7263), (2, -11844)],
    correction := [(1, -21965), (2, 171945), (4, -150024)], scale := 176 }
private theorem norm344_checked : norm344.checked = true := by decide +kernel

private def norm345 : NonzeroCertificate :=
  { subject := normTest 3 4 5, modulus := modulus,
    multiplier := [(1, -43443), (2, 70452)],
    correction := [(1, -142906), (2, 1835883), (4, -5119512)], scale := 12577 }
private theorem norm345_checked : norm345.checked = true := by decide +kernel

private def norm346 : NonzeroCertificate :=
  { subject := normTest 3 4 6, modulus := modulus,
    multiplier := [(1, -415071), (2, 668484)],
    correction := [(1, -4558516), (2, 57965616), (4, -137429169)], scale := 822877 }
private theorem norm346_checked : norm346.checked = true := by decide +kernel

private def norm350 : NonzeroCertificate :=
  { subject := normTest 3 5 0, modulus := modulus,
    multiplier := [(1, -513), (2, 828)],
    correction := [(1, -140), (2, 5409), (4, -20424)], scale := 140 }
private theorem norm350_checked : norm350.checked = true := by decide +kernel

private def norm351 : NonzeroCertificate :=
  { subject := normTest 3 5 1, modulus := modulus,
    multiplier := [(1, -1107), (2, 1908)],
    correction := [(1, -512), (2, 16425), (4, -18444)], scale := 512 }
private theorem norm351_checked : norm351.checked = true := by decide +kernel

private def norm352 : NonzeroCertificate :=
  { subject := normTest 3 5 2, modulus := modulus,
    multiplier := [(1, -34443), (2, 55764)],
    correction := [(1, 22994), (2, 530055), (4, -2490792)], scale := 11449 }
private theorem norm352_checked : norm352.checked = true := by decide +kernel

private def norm353 : NonzeroCertificate :=
  { subject := normTest 3 5 3, modulus := modulus,
    multiplier := [(1, -315), (2, 468)],
    correction := [(1, -415), (2, 3663), (4, -5109)], scale := 100 }
private theorem norm353_checked : norm353.checked = true := by decide +kernel

private def norm354 : NonzeroCertificate :=
  { subject := normTest 3 5 4, modulus := modulus,
    multiplier := [(1, -43443), (2, 70452)],
    correction := [(1, -142906), (2, 1835883), (4, -5119512)], scale := 12577 }
private theorem norm354_checked : norm354.checked = true := by decide +kernel

private def norm355 : NonzeroCertificate :=
  { subject := normTest 3 5 5, modulus := modulus,
    multiplier := [(1, -5733), (2, 9900)],
    correction := [(1, -3548), (2, 88461), (4, -85800)], scale := 3548 }
private theorem norm355_checked : norm355.checked = true := by decide +kernel

private def norm356 : NonzeroCertificate :=
  { subject := normTest 3 5 6, modulus := modulus,
    multiplier := [(1, -30483), (2, 41076)],
    correction := [(1, 15797), (2, 1055367), (4, -1598541)], scale := 75652 }
private theorem norm356_checked : norm356.checked = true := by decide +kernel

private def norm360 : NonzeroCertificate :=
  { subject := normTest 3 6 0, modulus := modulus,
    multiplier := [(1, -9909), (2, 23148)],
    correction := [(1, 12835), (2, 65889), (4, -82947)], scale := 16892 }
private theorem norm360_checked : norm360.checked = true := by decide +kernel

private def norm361 : NonzeroCertificate :=
  { subject := normTest 3 6 1, modulus := modulus,
    multiplier := [(1, -1917), (2, -4788)],
    correction := [(1, -1465), (2, 51021), (4, 129675)], scale := 7216 }
private theorem norm361_checked : norm361.checked = true := by decide +kernel

private def norm362 : NonzeroCertificate :=
  { subject := normTest 3 6 2, modulus := modulus,
    multiplier := [(1, -1449), (2, 1692)],
    correction := [(1, 6964), (2, -12924), (4, 3525)], scale := 3179 }
private theorem norm362_checked : norm362.checked = true := by decide +kernel

private def norm363 : NonzeroCertificate :=
  { subject := normTest 3 6 3, modulus := modulus,
    multiplier := [(1, -16857), (2, 34524)],
    correction := [(1, -47525), (2, 584505), (4, -756651)], scale := 30668 }
private theorem norm363_checked : norm363.checked = true := by decide +kernel

private def norm364 : NonzeroCertificate :=
  { subject := normTest 3 6 4, modulus := modulus,
    multiplier := [(1, -415071), (2, 668484)],
    correction := [(1, -4558516), (2, 57965616), (4, -137429169)], scale := 822877 }
private theorem norm364_checked : norm364.checked = true := by decide +kernel

private def norm365 : NonzeroCertificate :=
  { subject := normTest 3 6 5, modulus := modulus,
    multiplier := [(1, -30483), (2, 41076)],
    correction := [(1, 15797), (2, 1055367), (4, -1598541)], scale := 75652 }
private theorem norm365_checked : norm365.checked = true := by decide +kernel

private def norm366 : NonzeroCertificate :=
  { subject := normTest 3 6 6, modulus := modulus,
    multiplier := [(1, -19521), (2, 46908)],
    correction := [(1, 222019), (2, -306171), (4, 66453)], scale := 70796 }
private theorem norm366_checked : norm366.checked = true := by decide +kernel

private def norm400 : NonzeroCertificate :=
  { subject := normTest 4 0 0, modulus := modulus,
    multiplier := [(1, 1421), (2, -2316)],
    correction := [(1, -8590), (2, 81528), (4, -72954)], scale := 64 }
private theorem norm400_checked : norm400.checked = true := by decide +kernel

private def norm401 : NonzeroCertificate :=
  { subject := normTest 4 0 1, modulus := modulus,
    multiplier := [(1, 829), (2, -1356)],
    correction := [(1, -5138), (2, 31530), (4, -12204)], scale := 164 }
private theorem norm401_checked : norm401.checked = true := by decide +kernel

private def norm402 : NonzeroCertificate :=
  { subject := normTest 4 0 2, modulus := modulus,
    multiplier := [(1, 5691), (2, -9300)],
    correction := [(1, -52258), (2, 415809), (4, -339450)], scale := 1039 }
private theorem norm402_checked : norm402.checked = true := by decide +kernel

private def norm403 : NonzeroCertificate :=
  { subject := normTest 4 0 3, modulus := modulus,
    multiplier := [(1, -1947), (2, 3156)],
    correction := [(1, 5585), (2, -64341), (4, 44184)], scale := 256 }
private theorem norm403_checked : norm403.checked = true := by decide +kernel

private def norm404 : NonzeroCertificate :=
  { subject := normTest 4 0 4, modulus := modulus,
    multiplier := [(1, 9335), (2, -15204)],
    correction := [(1, 26714), (2, -617331), (4, 2531466)], scale := 1291 }
private theorem norm404_checked : norm404.checked = true := by decide +kernel

private def norm405 : NonzeroCertificate :=
  { subject := normTest 4 0 5, modulus := modulus,
    multiplier := [(1, 6579), (2, -10740)],
    correction := [(1, -40498), (2, 213120), (4, 26850)], scale := 1024 }
private theorem norm405_checked : norm405.checked = true := by decide +kernel

private def norm406 : NonzeroCertificate :=
  { subject := normTest 4 0 6, modulus := modulus,
    multiplier := [(1, -631), (2, 996)],
    correction := [(1, 8873), (2, -44877), (4, 35856)], scale := 592 }
private theorem norm406_checked : norm406.checked = true := by decide +kernel

private def norm410 : NonzeroCertificate :=
  { subject := normTest 4 1 0, modulus := modulus,
    multiplier := [(1, 829), (2, -1356)],
    correction := [(1, -5138), (2, 31530), (4, -12204)], scale := 164 }
private theorem norm410_checked : norm410.checked = true := by decide +kernel

private def norm411 : NonzeroCertificate :=
  { subject := normTest 4 1 1, modulus := modulus,
    multiplier := [(1, 53), (2, -108)],
    correction := [(1, -334), (2, 1140), (4, -810)], scale := 16 }
private theorem norm411_checked : norm411.checked = true := by decide +kernel

private def norm412 : NonzeroCertificate :=
  { subject := normTest 4 1 2, modulus := modulus,
    multiplier := [(1, 477), (2, -780)],
    correction := [(1, -4446), (2, 22815)], scale := 153 }
private theorem norm412_checked : norm412.checked = true := by decide +kernel

private def norm413 : NonzeroCertificate :=
  { subject := normTest 4 1 3, modulus := modulus,
    multiplier := [(1, 125), (2, -204)],
    correction := [(1, -379), (2, 2451), (4, -1836)], scale := 4 }
private theorem norm413_checked : norm413.checked = true := by decide +kernel

private def norm414 : NonzeroCertificate :=
  { subject := normTest 4 1 4, modulus := modulus,
    multiplier := [(1, 463), (2, -756)],
    correction := [(1, 1258), (2, -31227), (4, 79380)], scale := 131 }
private theorem norm414_checked : norm414.checked = true := by decide +kernel

private def norm415 : NonzeroCertificate :=
  { subject := normTest 4 1 5, modulus := modulus,
    multiplier := [(1, 13), (2, -12)],
    correction := [(1, -82), (2, 114), (4, -36)], scale := 4 }
private theorem norm415_checked : norm415.checked = true := by decide +kernel

private def norm416 : NonzeroCertificate :=
  { subject := normTest 4 1 6, modulus := modulus,
    multiplier := [(1, -23), (2, 36)],
    correction := [(1, 325), (2, -789), (4, 108)], scale := 20 }
private theorem norm416_checked : norm416.checked = true := by decide +kernel

private def norm420 : NonzeroCertificate :=
  { subject := normTest 4 2 0, modulus := modulus,
    multiplier := [(1, 5691), (2, -9300)],
    correction := [(1, -52258), (2, 415809), (4, -339450)], scale := 1039 }
private theorem norm420_checked : norm420.checked = true := by decide +kernel

private def norm421 : NonzeroCertificate :=
  { subject := normTest 4 2 1, modulus := modulus,
    multiplier := [(1, 477), (2, -780)],
    correction := [(1, -4446), (2, 22815)], scale := 153 }
private theorem norm421_checked : norm421.checked = true := by decide +kernel

private def norm422 : NonzeroCertificate :=
  { subject := normTest 4 2 2, modulus := modulus,
    multiplier := [(1, 56295), (2, -92196)],
    correction := [(1, -749383), (2, 5431626), (4, -4686630)], scale := 17548 }
private theorem norm422_checked : norm422.checked = true := by decide +kernel

private def norm423 : NonzeroCertificate :=
  { subject := normTest 4 2 3, modulus := modulus,
    multiplier := [(1, 29475), (2, -47988)],
    correction := [(1, -147734), (2, 1179909), (4, -351912)], scale := 359 }
private theorem norm423_checked : norm423.checked = true := by decide +kernel

private def norm424 : NonzeroCertificate :=
  { subject := normTest 4 2 4, modulus := modulus,
    multiplier := [(1, 12131), (2, -19764)],
    correction := [(1, 33101), (2, -1035138), (4, 4298670)], scale := 3292 }
private theorem norm424_checked : norm424.checked = true := by decide +kernel

private def norm425 : NonzeroCertificate :=
  { subject := normTest 4 2 5, modulus := modulus,
    multiplier := [(1, 98271), (2, -160452)],
    correction := [(1, -911338), (2, 3953565), (4, 2593974)], scale := 26899 }
private theorem norm425_checked : norm425.checked = true := by decide +kernel

private def norm426 : NonzeroCertificate :=
  { subject := normTest 4 2 6, modulus := modulus,
    multiplier := [(1, -983), (2, 1572)],
    correction := [(1, 19814), (2, -99453), (4, 75456)], scale := 829 }
private theorem norm426_checked : norm426.checked = true := by decide +kernel

private def norm430 : NonzeroCertificate :=
  { subject := normTest 4 3 0, modulus := modulus,
    multiplier := [(1, -1947), (2, 3156)],
    correction := [(1, 5585), (2, -64341), (4, 44184)], scale := 256 }
private theorem norm430_checked : norm430.checked = true := by decide +kernel

private def norm431 : NonzeroCertificate :=
  { subject := normTest 4 3 1, modulus := modulus,
    multiplier := [(1, 125), (2, -204)],
    correction := [(1, -379), (2, 2451), (4, -1836)], scale := 4 }
private theorem norm431_checked : norm431.checked = true := by decide +kernel

private def norm432 : NonzeroCertificate :=
  { subject := normTest 4 3 2, modulus := modulus,
    multiplier := [(1, 29475), (2, -47988)],
    correction := [(1, -147734), (2, 1179909), (4, -351912)], scale := 359 }
private theorem norm432_checked : norm432.checked = true := by decide +kernel

private def norm433 : NonzeroCertificate :=
  { subject := normTest 4 3 3, modulus := modulus,
    multiplier := [(1, -32031), (2, 51012)],
    correction := [(1, 21983), (2, -589878), (4, 565383)], scale := 10048 }
private theorem norm433_checked : norm433.checked = true := by decide +kernel

private def norm434 : NonzeroCertificate :=
  { subject := normTest 4 3 4, modulus := modulus,
    multiplier := [(1, -2957), (2, 4812)],
    correction := [(1, -8974), (2, 155445), (4, -548568)], scale := 103 }
private theorem norm434_checked : norm434.checked = true := by decide +kernel

private def norm435 : NonzeroCertificate :=
  { subject := normTest 4 3 5, modulus := modulus,
    multiplier := [(1, -9315), (2, 15156)],
    correction := [(1, 27881), (2, -148509), (4, 50520)], scale := 64 }
private theorem norm435_checked : norm435.checked = true := by decide +kernel

private def norm436 : NonzeroCertificate :=
  { subject := normTest 4 3 6, modulus := modulus,
    multiplier := [(1, -1629), (2, 2508)],
    correction := [(1, 12885), (2, -48330), (4, 24453)], scale := 1776 }
private theorem norm436_checked : norm436.checked = true := by decide +kernel

private def norm440 : NonzeroCertificate :=
  { subject := normTest 4 4 0, modulus := modulus,
    multiplier := [(1, 9335), (2, -15204)],
    correction := [(1, 26714), (2, -617331), (4, 2531466)], scale := 1291 }
private theorem norm440_checked : norm440.checked = true := by decide +kernel

private def norm441 : NonzeroCertificate :=
  { subject := normTest 4 4 1, modulus := modulus,
    multiplier := [(1, 463), (2, -756)],
    correction := [(1, 1258), (2, -31227), (4, 79380)], scale := 131 }
private theorem norm441_checked : norm441.checked = true := by decide +kernel

private def norm442 : NonzeroCertificate :=
  { subject := normTest 4 4 2, modulus := modulus,
    multiplier := [(1, 12131), (2, -19764)],
    correction := [(1, 33101), (2, -1035138), (4, 4298670)], scale := 3292 }
private theorem norm442_checked : norm442.checked = true := by decide +kernel

private def norm443 : NonzeroCertificate :=
  { subject := normTest 4 4 3, modulus := modulus,
    multiplier := [(1, -2957), (2, 4812)],
    correction := [(1, -8974), (2, 155445), (4, -548568)], scale := 103 }
private theorem norm443_checked : norm443.checked = true := by decide +kernel

private def norm444 : NonzeroCertificate :=
  { subject := normTest 4 4 4, modulus := modulus,
    multiplier := [(1, 1447), (2, -2340)],
    correction := [(1, 4009), (2, -70782), (4, 66690)], scale := 332 }
private theorem norm444_checked : norm444.checked = true := by decide +kernel

private def norm445 : NonzeroCertificate :=
  { subject := normTest 4 4 5, modulus := modulus,
    multiplier := [(1, 2283), (2, -3732)],
    correction := [(1, 6306), (2, -153063), (4, 330282)], scale := 543 }
private theorem norm445_checked : norm445.checked = true := by decide +kernel

private def norm446 : NonzeroCertificate :=
  { subject := normTest 4 4 6, modulus := modulus,
    multiplier := [(1, -3667), (2, 5940)],
    correction := [(1, -14170), (2, 473343), (4, -1211760)], scale := 3169 }
private theorem norm446_checked : norm446.checked = true := by decide +kernel

private def norm450 : NonzeroCertificate :=
  { subject := normTest 4 5 0, modulus := modulus,
    multiplier := [(1, 6579), (2, -10740)],
    correction := [(1, -40498), (2, 213120), (4, 26850)], scale := 1024 }
private theorem norm450_checked : norm450.checked = true := by decide +kernel

private def norm451 : NonzeroCertificate :=
  { subject := normTest 4 5 1, modulus := modulus,
    multiplier := [(1, 13), (2, -12)],
    correction := [(1, -82), (2, 114), (4, -36)], scale := 4 }
private theorem norm451_checked : norm451.checked = true := by decide +kernel

private def norm452 : NonzeroCertificate :=
  { subject := normTest 4 5 2, modulus := modulus,
    multiplier := [(1, 98271), (2, -160452)],
    correction := [(1, -911338), (2, 3953565), (4, 2593974)], scale := 26899 }
private theorem norm452_checked : norm452.checked = true := by decide +kernel

private def norm453 : NonzeroCertificate :=
  { subject := normTest 4 5 3, modulus := modulus,
    multiplier := [(1, -9315), (2, 15156)],
    correction := [(1, 27881), (2, -148509), (4, 50520)], scale := 64 }
private theorem norm453_checked : norm453.checked = true := by decide +kernel

private def norm454 : NonzeroCertificate :=
  { subject := normTest 4 5 4, modulus := modulus,
    multiplier := [(1, 2283), (2, -3732)],
    correction := [(1, 6306), (2, -153063), (4, 330282)], scale := 543 }
private theorem norm454_checked : norm454.checked = true := by decide +kernel

private def norm455 : NonzeroCertificate :=
  { subject := normTest 4 5 5, modulus := modulus,
    multiplier := [(1, 8361), (2, -13212)],
    correction := [(1, -52022), (2, 62568), (4, -11010)], scale := 1856 }
private theorem norm455_checked : norm455.checked = true := by decide +kernel

private def norm456 : NonzeroCertificate :=
  { subject := normTest 4 5 6, modulus := modulus,
    multiplier := [(1, -631), (2, 996)],
    correction := [(1, 8873), (2, -14589), (4, -11952)], scale := 592 }
private theorem norm456_checked : norm456.checked = true := by decide +kernel

private def norm460 : NonzeroCertificate :=
  { subject := normTest 4 6 0, modulus := modulus,
    multiplier := [(1, -631), (2, 996)],
    correction := [(1, 8873), (2, -44877), (4, 35856)], scale := 592 }
private theorem norm460_checked : norm460.checked = true := by decide +kernel

private def norm461 : NonzeroCertificate :=
  { subject := normTest 4 6 1, modulus := modulus,
    multiplier := [(1, -23), (2, 36)],
    correction := [(1, 325), (2, -789), (4, 108)], scale := 20 }
private theorem norm461_checked : norm461.checked = true := by decide +kernel

private def norm462 : NonzeroCertificate :=
  { subject := normTest 4 6 2, modulus := modulus,
    multiplier := [(1, -983), (2, 1572)],
    correction := [(1, 19814), (2, -99453), (4, 75456)], scale := 829 }
private theorem norm462_checked : norm462.checked = true := by decide +kernel

private def norm463 : NonzeroCertificate :=
  { subject := normTest 4 6 3, modulus := modulus,
    multiplier := [(1, -1629), (2, 2508)],
    correction := [(1, 12885), (2, -48330), (4, 24453)], scale := 1776 }
private theorem norm463_checked : norm463.checked = true := by decide +kernel

private def norm464 : NonzeroCertificate :=
  { subject := normTest 4 6 4, modulus := modulus,
    multiplier := [(1, -3667), (2, 5940)],
    correction := [(1, -14170), (2, 473343), (4, -1211760)], scale := 3169 }
private theorem norm464_checked : norm464.checked = true := by decide +kernel

private def norm465 : NonzeroCertificate :=
  { subject := normTest 4 6 5, modulus := modulus,
    multiplier := [(1, -631), (2, 996)],
    correction := [(1, 8873), (2, -14589), (4, -11952)], scale := 592 }
private theorem norm465_checked : norm465.checked = true := by decide +kernel

private def norm466 : NonzeroCertificate :=
  { subject := normTest 4 6 6, modulus := modulus,
    multiplier := [(1, -1837), (2, 2700)],
    correction := [(1, 56525), (2, -181074), (4, 123525)], scale := 4096 }
private theorem norm466_checked : norm466.checked = true := by decide +kernel

private def norm500 : NonzeroCertificate :=
  { subject := normTest 5 0 0, modulus := modulus,
    multiplier := [(1, -81), (2, 252)],
    correction := [(1, -44), (2, 495), (4, -462)], scale := 44 }
private theorem norm500_checked : norm500.checked = true := by decide +kernel

private def norm501 : NonzeroCertificate :=
  { subject := normTest 5 0 1, modulus := modulus,
    multiplier := [(1, -513), (2, 828)],
    correction := [(1, -64), (2, 5067), (4, -13524)], scale := 64 }
private theorem norm501_checked : norm501.checked = true := by decide +kernel

private def norm502 : NonzeroCertificate :=
  { subject := normTest 5 0 2, modulus := modulus,
    multiplier := [(1, -1557), (2, 2412)],
    correction := [(1, -535), (2, -144), (4, -5226)], scale := 535 }
private theorem norm502_checked : norm502.checked = true := by decide +kernel

private def norm503 : NonzeroCertificate :=
  { subject := normTest 5 0 3, modulus := modulus,
    multiplier := [(1, -891), (2, 468)],
    correction := [(1, -1156), (2, 11871), (4, -5928)], scale := 1156 }
private theorem norm503_checked : norm503.checked = true := by decide +kernel

private def norm504 : NonzeroCertificate :=
  { subject := normTest 5 0 4, modulus := modulus,
    multiplier := [(1, -247131), (2, 401364)],
    correction := [(1, -122729), (2, 16441740), (4, -67362258)], scale := 122729 }
private theorem norm504_checked : norm504.checked = true := by decide +kernel

private def norm505 : NonzeroCertificate :=
  { subject := normTest 5 0 5, modulus := modulus,
    multiplier := [(1, -34497), (2, 56124)],
    correction := [(1, -524), (2, 374751), (4, -1412454)], scale := 524 }
private theorem norm505_checked : norm505.checked = true := by decide +kernel

private def norm506 : NonzeroCertificate :=
  { subject := normTest 5 0 6, modulus := modulus,
    multiplier := [(1, -675), (2, 1332)],
    correction := [(1, -164), (2, 1899), (4, -1776)], scale := 164 }
private theorem norm506_checked : norm506.checked = true := by decide +kernel

private def norm510 : NonzeroCertificate :=
  { subject := normTest 5 1 0, modulus := modulus,
    multiplier := [(1, -513), (2, 828)],
    correction := [(1, -64), (2, 5067), (4, -13524)], scale := 64 }
private theorem norm510_checked : norm510.checked = true := by decide +kernel

private def norm511 : NonzeroCertificate :=
  { subject := normTest 5 1 1, modulus := modulus,
    multiplier := [(1, 16011), (2, -25236)],
    correction := [(1, -7388), (2, -242613), (4, 248154)], scale := 7388 }
private theorem norm511_checked : norm511.checked = true := by decide +kernel

private def norm512 : NonzeroCertificate :=
  { subject := normTest 5 1 2, modulus := modulus,
    multiplier := [(1, 11187), (2, -18324)],
    correction := [(1, -2839), (2, -126234), (4, 561936)], scale := 2839 }
private theorem norm512_checked : norm512.checked = true := by decide +kernel

private def norm513 : NonzeroCertificate :=
  { subject := normTest 5 1 3, modulus := modulus,
    multiplier := [(1, -1107), (2, 1908)],
    correction := [(1, -512), (2, 16425), (4, -18444)], scale := 512 }
private theorem norm513_checked : norm513.checked = true := by decide +kernel

private def norm514 : NonzeroCertificate :=
  { subject := normTest 5 1 4, modulus := modulus,
    multiplier := [(1, 53001), (2, -86364)],
    correction := [(1, -5477), (2, -2858346), (4, 8492460)], scale := 5477 }
private theorem norm514_checked : norm514.checked = true := by decide +kernel

private def norm515 : NonzeroCertificate :=
  { subject := normTest 5 1 5, modulus := modulus,
    multiplier := [(1, 3627), (2, -5652)],
    correction := [(1, -2048), (2, -58329), (4, 65940)], scale := 2048 }
private theorem norm515_checked : norm515.checked = true := by decide +kernel

private def norm516 : NonzeroCertificate :=
  { subject := normTest 5 1 6, modulus := modulus,
    multiplier := [(1, 81), (2, -252)],
    correction := [(1, -16), (2, -2007), (4, 6636)], scale := 16 }
private theorem norm516_checked : norm516.checked = true := by decide +kernel

private def norm520 : NonzeroCertificate :=
  { subject := normTest 5 2 0, modulus := modulus,
    multiplier := [(1, -1557), (2, 2412)],
    correction := [(1, -535), (2, -144), (4, -5226)], scale := 535 }
private theorem norm520_checked : norm520.checked = true := by decide +kernel

private def norm521 : NonzeroCertificate :=
  { subject := normTest 5 2 1, modulus := modulus,
    multiplier := [(1, 11187), (2, -18324)],
    correction := [(1, -2839), (2, -126234), (4, 561936)], scale := 2839 }
private theorem norm521_checked : norm521.checked = true := by decide +kernel

private def norm522 : NonzeroCertificate :=
  { subject := normTest 5 2 2, modulus := modulus,
    multiplier := [(1, 1737), (2, -2844)],
    correction := [(1, -1817), (2, 21231), (4, -19434)], scale := 80 }
private theorem norm522_checked : norm522.checked = true := by decide +kernel

private def norm523 : NonzeroCertificate :=
  { subject := normTest 5 2 3, modulus := modulus,
    multiplier := [(1, -10755), (2, 16884)],
    correction := [(1, -18244), (2, 207603), (4, -416472)], scale := 7489 }
private theorem norm523_checked : norm523.checked = true := by decide +kernel

private def norm524 : NonzeroCertificate :=
  { subject := normTest 5 2 4, modulus := modulus,
    multiplier := [(1, -318447), (2, 518148)],
    correction := [(1, -989597), (2, 30861711), (4, -116151510)], scale := 34256 }
private theorem norm524_checked : norm524.checked = true := by decide +kernel

private def norm525 : NonzeroCertificate :=
  { subject := normTest 5 2 5, modulus := modulus,
    multiplier := [(1, 69381), (2, -113580)],
    correction := [(1, -24841), (2, -986760), (4, 5016450)], scale := 24841 }
private theorem norm525_checked : norm525.checked = true := by decide +kernel

private def norm526 : NonzeroCertificate :=
  { subject := normTest 5 2 6, modulus := modulus,
    multiplier := [(1, 6741), (2, -11052)],
    correction := [(1, -20816), (2, 108711), (4, -58944)], scale := 593 }
private theorem norm526_checked : norm526.checked = true := by decide +kernel

private def norm530 : NonzeroCertificate :=
  { subject := normTest 5 3 0, modulus := modulus,
    multiplier := [(1, -891), (2, 468)],
    correction := [(1, -1156), (2, 11871), (4, -5928)], scale := 1156 }
private theorem norm530_checked : norm530.checked = true := by decide +kernel

private def norm531 : NonzeroCertificate :=
  { subject := normTest 5 3 1, modulus := modulus,
    multiplier := [(1, -1107), (2, 1908)],
    correction := [(1, -512), (2, 16425), (4, -18444)], scale := 512 }
private theorem norm531_checked : norm531.checked = true := by decide +kernel

private def norm532 : NonzeroCertificate :=
  { subject := normTest 5 3 2, modulus := modulus,
    multiplier := [(1, -10755), (2, 16884)],
    correction := [(1, -18244), (2, 207603), (4, -416472)], scale := 7489 }
private theorem norm532_checked : norm532.checked = true := by decide +kernel

private def norm533 : NonzeroCertificate :=
  { subject := normTest 5 3 3, modulus := modulus,
    multiplier := [(1, -22509), (2, 41868)],
    correction := [(1, -8783), (2, 374283), (4, -373323)], scale := 31292 }
private theorem norm533_checked : norm533.checked = true := by decide +kernel

private def norm534 : NonzeroCertificate :=
  { subject := normTest 5 3 4, modulus := modulus,
    multiplier := [(1, -80379), (2, 130068)],
    correction := [(1, 172760), (2, 3174111), (4, -14134056)], scale := 68377 }
private theorem norm534_checked : norm534.checked = true := by decide +kernel

private def norm535 : NonzeroCertificate :=
  { subject := normTest 5 3 5, modulus := modulus,
    multiplier := [(1, 45), (2, -396)],
    correction := [(1, -4), (2, -801), (4, 5016)], scale := 4 }
private theorem norm535_checked : norm535.checked = true := by decide +kernel

private def norm536 : NonzeroCertificate :=
  { subject := normTest 5 3 6, modulus := modulus,
    multiplier := [(1, -14877), (2, 26316)],
    correction := [(1, -53075), (2, 464139), (4, -550443)], scale := 8444 }
private theorem norm536_checked : norm536.checked = true := by decide +kernel

private def norm540 : NonzeroCertificate :=
  { subject := normTest 5 4 0, modulus := modulus,
    multiplier := [(1, -247131), (2, 401364)],
    correction := [(1, -122729), (2, 16441740), (4, -67362258)], scale := 122729 }
private theorem norm540_checked : norm540.checked = true := by decide +kernel

private def norm541 : NonzeroCertificate :=
  { subject := normTest 5 4 1, modulus := modulus,
    multiplier := [(1, 53001), (2, -86364)],
    correction := [(1, -5477), (2, -2858346), (4, 8492460)], scale := 5477 }
private theorem norm541_checked : norm541.checked = true := by decide +kernel

private def norm542 : NonzeroCertificate :=
  { subject := normTest 5 4 2, modulus := modulus,
    multiplier := [(1, -318447), (2, 518148)],
    correction := [(1, -989597), (2, 30861711), (4, -116151510)], scale := 34256 }
private theorem norm542_checked : norm542.checked = true := by decide +kernel

private def norm543 : NonzeroCertificate :=
  { subject := normTest 5 4 3, modulus := modulus,
    multiplier := [(1, -80379), (2, 130068)],
    correction := [(1, 172760), (2, 3174111), (4, -14134056)], scale := 68377 }
private theorem norm543_checked : norm543.checked = true := by decide +kernel

private def norm544 : NonzeroCertificate :=
  { subject := normTest 5 4 4, modulus := modulus,
    multiplier := [(1, -9639), (2, 16164)],
    correction := [(1, 84239), (2, -119889), (4, 35022)], scale := 2512 }
private theorem norm544_checked : norm544.checked = true := by decide +kernel

private def norm545 : NonzeroCertificate :=
  { subject := normTest 5 4 5, modulus := modulus,
    multiplier := [(1, 71271), (2, -116388)],
    correction := [(1, -14947), (2, -3484260), (4, 9214050)], scale := 14947 }
private theorem norm545_checked : norm545.checked = true := by decide +kernel

private def norm546 : NonzeroCertificate :=
  { subject := normTest 5 4 6, modulus := modulus,
    multiplier := [(1, -98469), (2, 160236)],
    correction := [(1, -891004), (2, 14003109), (4, -33542736)], scale := 4783 }
private theorem norm546_checked : norm546.checked = true := by decide +kernel

private def norm550 : NonzeroCertificate :=
  { subject := normTest 5 5 0, modulus := modulus,
    multiplier := [(1, -34497), (2, 56124)],
    correction := [(1, -524), (2, 374751), (4, -1412454)], scale := 524 }
private theorem norm550_checked : norm550.checked = true := by decide +kernel

private def norm551 : NonzeroCertificate :=
  { subject := normTest 5 5 1, modulus := modulus,
    multiplier := [(1, 3627), (2, -5652)],
    correction := [(1, -2048), (2, -58329), (4, 65940)], scale := 2048 }
private theorem norm551_checked : norm551.checked = true := by decide +kernel

private def norm552 : NonzeroCertificate :=
  { subject := normTest 5 5 2, modulus := modulus,
    multiplier := [(1, 69381), (2, -113580)],
    correction := [(1, -24841), (2, -986760), (4, 5016450)], scale := 24841 }
private theorem norm552_checked : norm552.checked = true := by decide +kernel

private def norm553 : NonzeroCertificate :=
  { subject := normTest 5 5 3, modulus := modulus,
    multiplier := [(1, 45), (2, -396)],
    correction := [(1, -4), (2, -801), (4, 5016)], scale := 4 }
private theorem norm553_checked : norm553.checked = true := by decide +kernel

private def norm554 : NonzeroCertificate :=
  { subject := normTest 5 5 4, modulus := modulus,
    multiplier := [(1, 71271), (2, -116388)],
    correction := [(1, -14947), (2, -3484260), (4, 9214050)], scale := 14947 }
private theorem norm554_checked : norm554.checked = true := by decide +kernel

private def norm555 : NonzeroCertificate :=
  { subject := normTest 5 5 5, modulus := modulus,
    multiplier := [(1, 18531), (2, -28980)],
    correction := [(1, -12284), (2, -314397), (4, 323610)], scale := 12284 }
private theorem norm555_checked : norm555.checked = true := by decide +kernel

private def norm556 : NonzeroCertificate :=
  { subject := normTest 5 5 6, modulus := modulus,
    multiplier := [(1, 6597), (2, -11052)],
    correction := [(1, -2276), (2, -211797), (4, 427344)], scale := 2276 }
private theorem norm556_checked : norm556.checked = true := by decide +kernel

private def norm560 : NonzeroCertificate :=
  { subject := normTest 5 6 0, modulus := modulus,
    multiplier := [(1, -675), (2, 1332)],
    correction := [(1, -164), (2, 1899), (4, -1776)], scale := 164 }
private theorem norm560_checked : norm560.checked = true := by decide +kernel

private def norm561 : NonzeroCertificate :=
  { subject := normTest 5 6 1, modulus := modulus,
    multiplier := [(1, 81), (2, -252)],
    correction := [(1, -16), (2, -2007), (4, 6636)], scale := 16 }
private theorem norm561_checked : norm561.checked = true := by decide +kernel

private def norm562 : NonzeroCertificate :=
  { subject := normTest 5 6 2, modulus := modulus,
    multiplier := [(1, 6741), (2, -11052)],
    correction := [(1, -20816), (2, 108711), (4, -58944)], scale := 593 }
private theorem norm562_checked : norm562.checked = true := by decide +kernel

private def norm563 : NonzeroCertificate :=
  { subject := normTest 5 6 3, modulus := modulus,
    multiplier := [(1, -14877), (2, 26316)],
    correction := [(1, -53075), (2, 464139), (4, -550443)], scale := 8444 }
private theorem norm563_checked : norm563.checked = true := by decide +kernel

private def norm564 : NonzeroCertificate :=
  { subject := normTest 5 6 4, modulus := modulus,
    multiplier := [(1, -98469), (2, 160236)],
    correction := [(1, -891004), (2, 14003109), (4, -33542736)], scale := 4783 }
private theorem norm564_checked : norm564.checked = true := by decide +kernel

private def norm565 : NonzeroCertificate :=
  { subject := normTest 5 6 5, modulus := modulus,
    multiplier := [(1, 6597), (2, -11052)],
    correction := [(1, -2276), (2, -211797), (4, 427344)], scale := 2276 }
private theorem norm565_checked : norm565.checked = true := by decide +kernel

private def norm566 : NonzeroCertificate :=
  { subject := normTest 5 6 6, modulus := modulus,
    multiplier := [(1, -13581), (2, 22284)],
    correction := [(1, 121561), (2, -220149), (4, 98421)], scale := 668 }
private theorem norm566_checked : norm566.checked = true := by decide +kernel

private def norm600 : NonzeroCertificate :=
  { subject := normTest 6 0 0, modulus := modulus,
    multiplier := [(1, -121), (2, 348)],
    correction := [(1, 1024), (2, -1131)], scale := 428 }
private theorem norm600_checked : norm600.checked = true := by decide +kernel

private def norm601 : NonzeroCertificate :=
  { subject := normTest 6 0 1, modulus := modulus,
    multiplier := [(1, -157), (2, 204)],
    correction := [(1, 1372), (2, -933), (4, -1836)], scale := 512 }
private theorem norm601_checked : norm601.checked = true := by decide +kernel

private def norm602 : NonzeroCertificate :=
  { subject := normTest 6 0 2, modulus := modulus,
    multiplier := [(1, 3), (2, -372)],
    correction := [(1, -250), (2, 1197), (4, 1488)], scale := 223 }
private theorem norm602_checked : norm602.checked = true := by decide +kernel

private def norm603 : NonzeroCertificate :=
  { subject := normTest 6 0 3, modulus := modulus,
    multiplier := [(1, 141), (2, -2316)],
    correction := [(1, -3271), (2, 14607), (4, 14475)], scale := 1156 }
private theorem norm603_checked : norm603.checked = true := by decide +kernel

private def norm604 : NonzeroCertificate :=
  { subject := normTest 6 0 4, modulus := modulus,
    multiplier := [(1, -4823), (2, 7716)],
    correction := [(1, 81782), (2, 67587), (4, -1111104)], scale := 19501 }
private theorem norm604_checked : norm604.checked = true := by decide +kernel

private def norm605 : NonzeroCertificate :=
  { subject := normTest 6 0 5, modulus := modulus,
    multiplier := [(1, -2061), (2, 3084)],
    correction := [(1, 19040), (2, -20223), (4, -49344)], scale := 5692 }
private theorem norm605_checked : norm605.checked = true := by decide +kernel

private def norm606 : NonzeroCertificate :=
  { subject := normTest 6 0 6, modulus := modulus,
    multiplier := [(1, -319), (2, 708)],
    correction := [(1, 553), (2, 939), (4, -1593)], scale := 404 }
private theorem norm606_checked : norm606.checked = true := by decide +kernel

private def norm610 : NonzeroCertificate :=
  { subject := normTest 6 1 0, modulus := modulus,
    multiplier := [(1, -157), (2, 204)],
    correction := [(1, 1372), (2, -933), (4, -1836)], scale := 512 }
private theorem norm610_checked : norm610.checked = true := by decide +kernel

private def norm611 : NonzeroCertificate :=
  { subject := normTest 6 1 1, modulus := modulus,
    multiplier := [(1, -43), (2, 84)],
    correction := [(1, 448), (2, -717), (4, 252)], scale := 68 }
private theorem norm611_checked : norm611.checked = true := by decide +kernel

private def norm612 : NonzeroCertificate :=
  { subject := normTest 6 1 2, modulus := modulus,
    multiplier := [(1, -133), (2, 204)],
    correction := [(1, 894), (2, 225), (4, -5508)], scale := 303 }
private theorem norm612_checked : norm612.checked = true := by decide +kernel

private def norm613 : NonzeroCertificate :=
  { subject := normTest 6 1 3, modulus := modulus,
    multiplier := [(1, -377), (2, 1116)],
    correction := [(1, 4567), (2, -9567), (4, 2511)], scale := 1088 }
private theorem norm613_checked : norm613.checked = true := by decide +kernel

private def norm614 : NonzeroCertificate :=
  { subject := normTest 6 1 4, modulus := modulus,
    multiplier := [(1, -83), (2, 132)],
    correction := [(1, 1526), (2, -741), (4, -9108)], scale := 217 }
private theorem norm614_checked : norm614.checked = true := by decide +kernel

private def norm615 : NonzeroCertificate :=
  { subject := normTest 6 1 5, modulus := modulus,
    multiplier := [(1, -53), (2, 108)],
    correction := [(1, 572), (2, -1077), (4, 324)], scale := 64 }
private theorem norm615_checked : norm615.checked = true := by decide +kernel

private def norm616 : NonzeroCertificate :=
  { subject := normTest 6 1 6, modulus := modulus,
    multiplier := [(1, -263), (2, 420)],
    correction := [(1, 773), (2, 4119), (4, -9135)], scale := 16 }
private theorem norm616_checked : norm616.checked = true := by decide +kernel

private def norm620 : NonzeroCertificate :=
  { subject := normTest 6 2 0, modulus := modulus,
    multiplier := [(1, 3), (2, -372)],
    correction := [(1, -250), (2, 1197), (4, 1488)], scale := 223 }
private theorem norm620_checked : norm620.checked = true := by decide +kernel

private def norm621 : NonzeroCertificate :=
  { subject := normTest 6 2 1, modulus := modulus,
    multiplier := [(1, -133), (2, 204)],
    correction := [(1, 894), (2, 225), (4, -5508)], scale := 303 }
private theorem norm621_checked : norm621.checked = true := by decide +kernel

private def norm622 : NonzeroCertificate :=
  { subject := normTest 6 2 2, modulus := modulus,
    multiplier := [(1, -675), (2, 3636)],
    correction := [(1, 4069), (2, -9081), (4, 4848)], scale := 656 }
private theorem norm622_checked : norm622.checked = true := by decide +kernel

private def norm623 : NonzeroCertificate :=
  { subject := normTest 6 2 3, modulus := modulus,
    multiplier := [(1, -33795), (2, 39348)],
    correction := [(1, 213296), (2, 405396), (4, -862377)], scale := 158449 }
private theorem norm623_checked : norm623.checked = true := by decide +kernel

private def norm624 : NonzeroCertificate :=
  { subject := normTest 6 2 4, modulus := modulus,
    multiplier := [(1, -6103), (2, 9828)],
    correction := [(1, 72137), (2, 318723), (4, -2004912)], scale := 19408 }
private theorem norm624_checked : norm624.checked = true := by decide +kernel

private def norm625 : NonzeroCertificate :=
  { subject := normTest 6 2 5, modulus := modulus,
    multiplier := [(1, -34893), (2, 55116)],
    correction := [(1, 248534), (2, 31005), (4, -2131152)], scale := 65503 }
private theorem norm625_checked : norm625.checked = true := by decide +kernel

private def norm626 : NonzeroCertificate :=
  { subject := normTest 6 2 6, modulus := modulus,
    multiplier := [(1, -617), (2, 924)],
    correction := [(1, 1472), (2, -4332), (4, 693)], scale := 379 }
private theorem norm626_checked : norm626.checked = true := by decide +kernel

private def norm630 : NonzeroCertificate :=
  { subject := normTest 6 3 0, modulus := modulus,
    multiplier := [(1, 141), (2, -2316)],
    correction := [(1, -3271), (2, 14607), (4, 14475)], scale := 1156 }
private theorem norm630_checked : norm630.checked = true := by decide +kernel

private def norm631 : NonzeroCertificate :=
  { subject := normTest 6 3 1, modulus := modulus,
    multiplier := [(1, -377), (2, 1116)],
    correction := [(1, 4567), (2, -9567), (4, 2511)], scale := 1088 }
private theorem norm631_checked : norm631.checked = true := by decide +kernel

private def norm632 : NonzeroCertificate :=
  { subject := normTest 6 3 2, modulus := modulus,
    multiplier := [(1, -33795), (2, 39348)],
    correction := [(1, 213296), (2, 405396), (4, -862377)], scale := 158449 }
private theorem norm632_checked : norm632.checked = true := by decide +kernel

private def norm633 : NonzeroCertificate :=
  { subject := normTest 6 3 3, modulus := modulus,
    multiplier := [(1, -20889), (2, 55260)],
    correction := [(1, 295663), (2, -436095), (4, 115125)], scale := 101228 }
private theorem norm633_checked : norm633.checked = true := by decide +kernel

private def norm634 : NonzeroCertificate :=
  { subject := normTest 6 3 4, modulus := modulus,
    multiplier := [(1, -13133), (2, 20748)],
    correction := [(1, 292304), (2, -293400), (4, -1665027)], scale := 62287 }
private theorem norm634_checked : norm634.checked = true := by decide +kernel

private def norm635 : NonzeroCertificate :=
  { subject := normTest 6 3 5, modulus := modulus,
    multiplier := [(1, -11475), (2, 6516)],
    correction := [(1, 126329), (2, -85329), (4, 7059)], scale := 45796 }
private theorem norm635_checked : norm635.checked = true := by decide +kernel

private def norm636 : NonzeroCertificate :=
  { subject := normTest 6 3 6, modulus := modulus,
    multiplier := [(1, -531), (2, 1140)],
    correction := [(1, 597), (2, 11511), (4, -19665)], scale := 996 }
private theorem norm636_checked : norm636.checked = true := by decide +kernel

private def norm640 : NonzeroCertificate :=
  { subject := normTest 6 4 0, modulus := modulus,
    multiplier := [(1, -4823), (2, 7716)],
    correction := [(1, 81782), (2, 67587), (4, -1111104)], scale := 19501 }
private theorem norm640_checked : norm640.checked = true := by decide +kernel

private def norm641 : NonzeroCertificate :=
  { subject := normTest 6 4 1, modulus := modulus,
    multiplier := [(1, -83), (2, 132)],
    correction := [(1, 1526), (2, -741), (4, -9108)], scale := 217 }
private theorem norm641_checked : norm641.checked = true := by decide +kernel

private def norm642 : NonzeroCertificate :=
  { subject := normTest 6 4 2, modulus := modulus,
    multiplier := [(1, -6103), (2, 9828)],
    correction := [(1, 72137), (2, 318723), (4, -2004912)], scale := 19408 }
private theorem norm642_checked : norm642.checked = true := by decide +kernel

private def norm643 : NonzeroCertificate :=
  { subject := normTest 6 4 3, modulus := modulus,
    multiplier := [(1, -13133), (2, 20748)],
    correction := [(1, 292304), (2, -293400), (4, -1665027)], scale := 62287 }
private theorem norm643_checked : norm643.checked = true := by decide +kernel

private def norm644 : NonzeroCertificate :=
  { subject := normTest 6 4 4, modulus := modulus,
    multiplier := [(1, -419), (2, 564)],
    correction := [(1, 14789), (2, -42249), (4, 27072)], scale := 1552 }
private theorem norm644_checked : norm644.checked = true := by decide +kernel

private def norm645 : NonzeroCertificate :=
  { subject := normTest 6 4 5, modulus := modulus,
    multiplier := [(1, -1719), (2, 2724)],
    correction := [(1, 32262), (2, -29853), (4, -130752)], scale := 3837 }
private theorem norm645_checked : norm645.checked = true := by decide +kernel

private def norm646 : NonzeroCertificate :=
  { subject := normTest 6 4 6, modulus := modulus,
    multiplier := [(1, -15773), (2, 25548)],
    correction := [(1, 32432), (2, 1540176), (4, -4809411)], scale := 14887 }
private theorem norm646_checked : norm646.checked = true := by decide +kernel

private def norm650 : NonzeroCertificate :=
  { subject := normTest 6 5 0, modulus := modulus,
    multiplier := [(1, -2061), (2, 3084)],
    correction := [(1, 19040), (2, -20223), (4, -49344)], scale := 5692 }
private theorem norm650_checked : norm650.checked = true := by decide +kernel

private def norm651 : NonzeroCertificate :=
  { subject := normTest 6 5 1, modulus := modulus,
    multiplier := [(1, -53), (2, 108)],
    correction := [(1, 572), (2, -1077), (4, 324)], scale := 64 }
private theorem norm651_checked : norm651.checked = true := by decide +kernel

private def norm652 : NonzeroCertificate :=
  { subject := normTest 6 5 2, modulus := modulus,
    multiplier := [(1, -34893), (2, 55116)],
    correction := [(1, 248534), (2, 31005), (4, -2131152)], scale := 65503 }
private theorem norm652_checked : norm652.checked = true := by decide +kernel

private def norm653 : NonzeroCertificate :=
  { subject := normTest 6 5 3, modulus := modulus,
    multiplier := [(1, -11475), (2, 6516)],
    correction := [(1, 126329), (2, -85329), (4, 7059)], scale := 45796 }
private theorem norm653_checked : norm653.checked = true := by decide +kernel

private def norm654 : NonzeroCertificate :=
  { subject := normTest 6 5 4, modulus := modulus,
    multiplier := [(1, -1719), (2, 2724)],
    correction := [(1, 32262), (2, -29853), (4, -130752)], scale := 3837 }
private theorem norm654_checked : norm654.checked = true := by decide +kernel

private def norm655 : NonzeroCertificate :=
  { subject := normTest 6 5 5, modulus := modulus,
    multiplier := [(1, -3843), (2, 7092)],
    correction := [(1, 42688), (2, -81369), (4, 37824)], scale := 3428 }
private theorem norm655_checked : norm655.checked = true := by decide +kernel

private def norm656 : NonzeroCertificate :=
  { subject := normTest 6 5 6, modulus := modulus,
    multiplier := [(1, 1369), (2, -2268)],
    correction := [(1, -4511), (2, -25581), (4, 73143)], scale := 404 }
private theorem norm656_checked : norm656.checked = true := by decide +kernel

private def norm660 : NonzeroCertificate :=
  { subject := normTest 6 6 0, modulus := modulus,
    multiplier := [(1, -319), (2, 708)],
    correction := [(1, 553), (2, 939), (4, -1593)], scale := 404 }
private theorem norm660_checked : norm660.checked = true := by decide +kernel

private def norm661 : NonzeroCertificate :=
  { subject := normTest 6 6 1, modulus := modulus,
    multiplier := [(1, -263), (2, 420)],
    correction := [(1, 773), (2, 4119), (4, -9135)], scale := 16 }
private theorem norm661_checked : norm661.checked = true := by decide +kernel

private def norm662 : NonzeroCertificate :=
  { subject := normTest 6 6 2, modulus := modulus,
    multiplier := [(1, -617), (2, 924)],
    correction := [(1, 1472), (2, -4332), (4, 693)], scale := 379 }
private theorem norm662_checked : norm662.checked = true := by decide +kernel

private def norm663 : NonzeroCertificate :=
  { subject := normTest 6 6 3, modulus := modulus,
    multiplier := [(1, -531), (2, 1140)],
    correction := [(1, 597), (2, 11511), (4, -19665)], scale := 996 }
private theorem norm663_checked : norm663.checked = true := by decide +kernel

private def norm664 : NonzeroCertificate :=
  { subject := normTest 6 6 4, modulus := modulus,
    multiplier := [(1, -15773), (2, 25548)],
    correction := [(1, 32432), (2, 1540176), (4, -4809411)], scale := 14887 }
private theorem norm664_checked : norm664.checked = true := by decide +kernel

private def norm665 : NonzeroCertificate :=
  { subject := normTest 6 6 5, modulus := modulus,
    multiplier := [(1, 1369), (2, -2268)],
    correction := [(1, -4511), (2, -25581), (4, 73143)], scale := 404 }
private theorem norm665_checked : norm665.checked = true := by decide +kernel

private def norm666 : NonzeroCertificate :=
  { subject := normTest 6 6 6, modulus := modulus,
    multiplier := [(1, 523), (2, -660)],
    correction := [(1, -2365), (2, 2661), (4, -495)], scale := 796 }
private theorem norm666_checked : norm666.checked = true := by decide +kernel

theorem area_nonzero (t : ℝ) (root : 1 - 9*t + 12*t^2 = 0) :
    Erdos132.ScaledTrilateration.areaFactor (palette t 0) (palette t 0) (palette t 2) ≠ 0 := by
  have polynomialRoot : eval (at t) modulus = 0 := by rw [modulus_value]; exact root
  have result := NonzeroCertificate.nonzero areaCertificate areaCertificate_checked (at t) polynomialRoot
  simpa only [areaCertificate, areaPolynomial, eval_area, palette_value] using result

theorem classifies (a b c : Fin 7) (t : ℝ)
    (root : eval (at t) modulus = 0)
    (measuredNorm : eval (at t) (normTest a b c) = 0)
    (measuredSpokes : ∀ pin : Fin 3, ∃ rank : Fin 7, eval (at t) (spokeTest a b c pin rank) = 0) :
    (a = 0 ∧ b = 1 ∧ c = 5) ∨ (a = 0 ∧ b = 5 ∧ c = 1) := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact False.elim (NonzeroCertificate.nonzero norm000 norm000_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm001 norm001_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm002 norm002_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm003 norm003_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm004 norm004_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm005 norm005_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm006 norm006_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm010 norm010_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm011 norm011_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm012 norm012_checked (at t) root measuredNorm)
  · obtain ⟨rank, measured⟩ := measuredSpokes 0
    fin_cases rank
    · exact False.elim (NonzeroCertificate.nonzero spoke013_0 spoke013_0_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke013_1 spoke013_1_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke013_2 spoke013_2_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke013_3 spoke013_3_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke013_4 spoke013_4_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke013_5 spoke013_5_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke013_6 spoke013_6_checked (at t) root measured)
  · exact False.elim (NonzeroCertificate.nonzero norm014 norm014_checked (at t) root measuredNorm)
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact False.elim (NonzeroCertificate.nonzero norm016 norm016_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm020 norm020_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm021 norm021_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm022 norm022_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm023 norm023_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm024 norm024_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm025 norm025_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm026 norm026_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm030 norm030_checked (at t) root measuredNorm)
  · obtain ⟨rank, measured⟩ := measuredSpokes 1
    fin_cases rank
    · exact False.elim (NonzeroCertificate.nonzero spoke031_0 spoke031_0_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke031_1 spoke031_1_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke031_2 spoke031_2_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke031_3 spoke031_3_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke031_4 spoke031_4_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke031_5 spoke031_5_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke031_6 spoke031_6_checked (at t) root measured)
  · exact False.elim (NonzeroCertificate.nonzero norm032 norm032_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm033 norm033_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm034 norm034_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm035 norm035_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm036 norm036_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm040 norm040_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm041 norm041_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm042 norm042_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm043 norm043_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm044 norm044_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm045 norm045_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm046 norm046_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm050 norm050_checked (at t) root measuredNorm)
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact False.elim (NonzeroCertificate.nonzero norm052 norm052_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm053 norm053_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm054 norm054_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm055 norm055_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm056 norm056_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm060 norm060_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm061 norm061_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm062 norm062_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm063 norm063_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm064 norm064_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm065 norm065_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm066 norm066_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm100 norm100_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm101 norm101_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm102 norm102_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm103 norm103_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm104 norm104_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm105 norm105_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm106 norm106_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm110 norm110_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm111 norm111_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm112 norm112_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm113 norm113_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm114 norm114_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm115 norm115_checked (at t) root measuredNorm)
  · obtain ⟨rank, measured⟩ := measuredSpokes 2
    fin_cases rank
    · exact False.elim (NonzeroCertificate.nonzero spoke116_0 spoke116_0_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke116_1 spoke116_1_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke116_2 spoke116_2_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke116_3 spoke116_3_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke116_4 spoke116_4_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke116_5 spoke116_5_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke116_6 spoke116_6_checked (at t) root measured)
  · exact False.elim (NonzeroCertificate.nonzero norm120 norm120_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm121 norm121_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm122 norm122_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm123 norm123_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm124 norm124_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm125 norm125_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm126 norm126_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm130 norm130_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm131 norm131_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm132 norm132_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm133 norm133_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm134 norm134_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm135 norm135_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm136 norm136_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm140 norm140_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm141 norm141_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm142 norm142_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm143 norm143_checked (at t) root measuredNorm)
  · obtain ⟨rank, measured⟩ := measuredSpokes 2
    fin_cases rank
    · exact False.elim (NonzeroCertificate.nonzero spoke144_0 spoke144_0_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke144_1 spoke144_1_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke144_2 spoke144_2_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke144_3 spoke144_3_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke144_4 spoke144_4_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke144_5 spoke144_5_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke144_6 spoke144_6_checked (at t) root measured)
  · exact False.elim (NonzeroCertificate.nonzero norm145 norm145_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm146 norm146_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm150 norm150_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm151 norm151_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm152 norm152_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm153 norm153_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm154 norm154_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm155 norm155_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm156 norm156_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm160 norm160_checked (at t) root measuredNorm)
  · obtain ⟨rank, measured⟩ := measuredSpokes 2
    fin_cases rank
    · exact False.elim (NonzeroCertificate.nonzero spoke161_0 spoke161_0_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke161_1 spoke161_1_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke161_2 spoke161_2_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke161_3 spoke161_3_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke161_4 spoke161_4_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke161_5 spoke161_5_checked (at t) root measured)
    · exact False.elim (NonzeroCertificate.nonzero spoke161_6 spoke161_6_checked (at t) root measured)
  · exact False.elim (NonzeroCertificate.nonzero norm162 norm162_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm163 norm163_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm164 norm164_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm165 norm165_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm166 norm166_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm200 norm200_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm201 norm201_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm202 norm202_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm203 norm203_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm204 norm204_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm205 norm205_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm206 norm206_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm210 norm210_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm211 norm211_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm212 norm212_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm213 norm213_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm214 norm214_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm215 norm215_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm216 norm216_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm220 norm220_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm221 norm221_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm222 norm222_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm223 norm223_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm224 norm224_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm225 norm225_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm226 norm226_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm230 norm230_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm231 norm231_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm232 norm232_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm233 norm233_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm234 norm234_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm235 norm235_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm236 norm236_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm240 norm240_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm241 norm241_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm242 norm242_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm243 norm243_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm244 norm244_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm245 norm245_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm246 norm246_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm250 norm250_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm251 norm251_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm252 norm252_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm253 norm253_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm254 norm254_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm255 norm255_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm256 norm256_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm260 norm260_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm261 norm261_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm262 norm262_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm263 norm263_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm264 norm264_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm265 norm265_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm266 norm266_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm300 norm300_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm301 norm301_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm302 norm302_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm303 norm303_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm304 norm304_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm305 norm305_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm306 norm306_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm310 norm310_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm311 norm311_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm312 norm312_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm313 norm313_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm314 norm314_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm315 norm315_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm316 norm316_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm320 norm320_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm321 norm321_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm322 norm322_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm323 norm323_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm324 norm324_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm325 norm325_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm326 norm326_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm330 norm330_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm331 norm331_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm332 norm332_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm333 norm333_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm334 norm334_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm335 norm335_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm336 norm336_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm340 norm340_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm341 norm341_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm342 norm342_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm343 norm343_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm344 norm344_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm345 norm345_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm346 norm346_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm350 norm350_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm351 norm351_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm352 norm352_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm353 norm353_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm354 norm354_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm355 norm355_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm356 norm356_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm360 norm360_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm361 norm361_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm362 norm362_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm363 norm363_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm364 norm364_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm365 norm365_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm366 norm366_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm400 norm400_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm401 norm401_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm402 norm402_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm403 norm403_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm404 norm404_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm405 norm405_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm406 norm406_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm410 norm410_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm411 norm411_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm412 norm412_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm413 norm413_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm414 norm414_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm415 norm415_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm416 norm416_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm420 norm420_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm421 norm421_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm422 norm422_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm423 norm423_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm424 norm424_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm425 norm425_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm426 norm426_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm430 norm430_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm431 norm431_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm432 norm432_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm433 norm433_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm434 norm434_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm435 norm435_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm436 norm436_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm440 norm440_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm441 norm441_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm442 norm442_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm443 norm443_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm444 norm444_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm445 norm445_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm446 norm446_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm450 norm450_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm451 norm451_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm452 norm452_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm453 norm453_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm454 norm454_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm455 norm455_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm456 norm456_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm460 norm460_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm461 norm461_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm462 norm462_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm463 norm463_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm464 norm464_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm465 norm465_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm466 norm466_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm500 norm500_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm501 norm501_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm502 norm502_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm503 norm503_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm504 norm504_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm505 norm505_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm506 norm506_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm510 norm510_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm511 norm511_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm512 norm512_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm513 norm513_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm514 norm514_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm515 norm515_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm516 norm516_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm520 norm520_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm521 norm521_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm522 norm522_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm523 norm523_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm524 norm524_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm525 norm525_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm526 norm526_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm530 norm530_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm531 norm531_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm532 norm532_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm533 norm533_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm534 norm534_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm535 norm535_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm536 norm536_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm540 norm540_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm541 norm541_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm542 norm542_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm543 norm543_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm544 norm544_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm545 norm545_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm546 norm546_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm550 norm550_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm551 norm551_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm552 norm552_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm553 norm553_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm554 norm554_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm555 norm555_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm556 norm556_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm560 norm560_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm561 norm561_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm562 norm562_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm563 norm563_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm564 norm564_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm565 norm565_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm566 norm566_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm600 norm600_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm601 norm601_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm602 norm602_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm603 norm603_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm604 norm604_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm605 norm605_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm606 norm606_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm610 norm610_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm611 norm611_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm612 norm612_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm613 norm613_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm614 norm614_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm615 norm615_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm616 norm616_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm620 norm620_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm621 norm621_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm622 norm622_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm623 norm623_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm624 norm624_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm625 norm625_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm626 norm626_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm630 norm630_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm631 norm631_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm632 norm632_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm633 norm633_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm634 norm634_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm635 norm635_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm636 norm636_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm640 norm640_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm641 norm641_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm642 norm642_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm643 norm643_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm644 norm644_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm645 norm645_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm646 norm646_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm650 norm650_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm651 norm651_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm652 norm652_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm653 norm653_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm654 norm654_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm655 norm655_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm656 norm656_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm660 norm660_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm661 norm661_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm662 norm662_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm663 norm663_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm664 norm664_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm665 norm665_checked (at t) root measuredNorm)
  · exact False.elim (NonzeroCertificate.nonzero norm666 norm666_checked (at t) root measuredNorm)

end Erdos132.CoreTwentyNineQuadraticFiber

#print axioms Erdos132.CoreTwentyNineQuadraticFiber.palette_value
#print axioms Erdos132.CoreTwentyNineQuadraticFiber.modulus_value
#print axioms Erdos132.CoreTwentyNineQuadraticFiber.area_nonzero
#print axioms Erdos132.CoreTwentyNineQuadraticFiber.classifies
