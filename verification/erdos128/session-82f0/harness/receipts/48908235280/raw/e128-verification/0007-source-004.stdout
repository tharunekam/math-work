import Mathlib

/-!
Exact asymmetric donor proof generated from an independently replayed rational
certificate. The finite graph, donor maps and proof pattern retain W9061604,
W160, W17, @AmfixXx and @sanchan's original attribution. New interval extension
and translation: session sess-20261211-2255-82f0. No ordering or symmetry premise.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace E128Session82f0


open scoped BigOperators

abbrev W := Fin 13 → ℝ

def mass (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 5))) + ((w 6 + (w 7 + w 8)) + ((w 9 + w 10) + (w 11 + w 12))))

def energy (w : W) : ℝ := 2 * ((((w 0 * w 3 + (w 0 * w 4 + w 0 * w 5)) + ((w 0 * w 7 + w 0 * w 10) + (w 1 * w 4 + w 1 * w 5))) + ((w 1 * w 6 + (w 1 * w 7 + w 1 * w 10)) + ((w 2 * w 5 + w 2 * w 6) + (w 2 * w 8 + w 2 * w 11)))) + (((w 3 * w 6 + (w 3 * w 8 + w 3 * w 11)) + ((w 4 * w 8 + w 4 * w 11) + (w 5 * w 9 + w 6 * w 9))) + ((w 7 * w 8 + (w 7 * w 12 + w 8 * w 9)) + ((w 9 * w 10 + w 9 * w 12) + (w 10 * w 11 + w 11 * w 12)))))

def Good (w : W) : Prop := ∃ t : W, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
  mass t = mass w / 2 ∧ energy t ≤ (mass w)^2 / 25

def alpha : ℝ := (9 / 25 : ℝ)

def f0 (w : W) : ℝ := ((((-(w 0)) + (-(w 1))) + ((-(w 2)) + (-(w 9))))) - (-9 / 25 : ℝ) * mass w

def f1 (w : W) : ℝ := ((((-(w 1)) + (-(w 2))) + ((-(w 3)) + (-(w 9))))) - (-9 / 25 : ℝ) * mass w

def f2 (w : W) : ℝ := ((((-(w 2)) + (-(w 3))) + ((-(w 4)) + ((-(w 7)) + (-(w 9)))))) - (-9 / 25 : ℝ) * mass w

def f3 (w : W) : ℝ := ((((-(w 2)) + (-(w 3))) + ((-(w 4)) + ((-(w 7)) + (-(w 10)))))) - (-9 / 25 : ℝ) * mass w

def f4 (w : W) : ℝ := ((((-(w 3)) + (-(w 4))) + ((-(w 5)) + ((-(w 7)) + (-(w 10)))))) - (-9 / 25 : ℝ) * mass w

def f5 (w : W) : ℝ := ((((-(w 4)) + (-(w 5))) + ((-(w 6)) + ((-(w 7)) + (-(w 10)))))) - (-9 / 25 : ℝ) * mass w

def f6 (w : W) : ℝ := ((((-(w 5)) + (-(w 6))) + ((-(w 7)) + (-(w 11))))) - (-9 / 25 : ℝ) * mass w

def f7 (w : W) : ℝ := ((((-(w 0)) + (-(w 1))) + ((-(w 8)) + (-(w 11))))) - (-9 / 25 : ℝ) * mass w

def f8 (w : W) : ℝ := ((((-(w 0)) + (-(w 6))) + ((-(w 8)) + (-(w 11))))) - (-9 / 25 : ℝ) * mass w

def f9 (w : W) : ℝ := ((((-(w 5)) + (-(w 6))) + ((-(w 8)) + (-(w 11))))) - (-9 / 25 : ℝ) * mass w

def f10 (w : W) : ℝ := ((((-(w 0)) + (-(w 1))) + ((-(w 9)) + (-(w 11))))) - (-9 / 25 : ℝ) * mass w

def f11 (w : W) : ℝ := (((-(w 7)) + ((-(w 9)) + (-(w 11))))) - (-9 / 25 : ℝ) * mass w

def f12 (w : W) : ℝ := ((((-(w 0)) + (-(w 1))) + ((-(w 2)) + (-(w 12))))) - (-9 / 25 : ℝ) * mass w

def f13 (w : W) : ℝ := ((((-(w 1)) + (-(w 2))) + ((-(w 3)) + (-(w 12))))) - (-9 / 25 : ℝ) * mass w

def f14 (w : W) : ℝ := ((((-(w 0)) + (-(w 1))) + ((-(w 8)) + (-(w 12))))) - (-9 / 25 : ℝ) * mass w

def f15 (w : W) : ℝ := ((((-(w 0)) + (-(w 6))) + ((-(w 8)) + (-(w 12))))) - (-9 / 25 : ℝ) * mass w

def f16 (w : W) : ℝ := ((((-(w 2)) + (-(w 3))) + ((-(w 4)) + ((-(w 10)) + (-(w 12)))))) - (-9 / 25 : ℝ) * mass w

def f17 (w : W) : ℝ := ((((-(w 3)) + (-(w 4))) + ((-(w 5)) + ((-(w 10)) + (-(w 12)))))) - (-9 / 25 : ℝ) * mass w

def f18 (w : W) : ℝ := ((((-(w 4)) + (-(w 5))) + ((-(w 6)) + ((-(w 10)) + (-(w 12)))))) - (-9 / 25 : ℝ) * mass w

def f19 (w : W) : ℝ := ((((-(w 5)) + (-(w 6))) + ((-(w 8)) + ((-(w 10)) + (-(w 12)))))) - (-9 / 25 : ℝ) * mass w

def f20 (w : W) : ℝ := ((((w 0 + w 1) + (w 2 + w 3)) + ((w 4 + w 5) + (w 6 + w 8)))) - (1 / 2 : ℝ) * mass w

def cut0 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut1 (w : W) : ℝ := (((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))) - (1 / 2 : ℝ) * mass w

def cut2 (w : W) : ℝ := (((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut3 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut4 (w : W) : ℝ := (((w 0 + w 1) + (w 8 + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut5 (w : W) : ℝ := (((w 1 + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut6 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut7 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut8 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut9 (w : W) : ℝ := (((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 11)))) - (1 / 2 : ℝ) * mass w

end E128Session82f0

