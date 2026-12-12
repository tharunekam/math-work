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
namespace E128Session82f0.QFull


open scoped BigOperators

abbrev W := Fin 13 → ℝ

def mass (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 5))) + ((w 6 + (w 7 + w 8)) + ((w 9 + w 10) + (w 11 + w 12))))

def energy (w : W) : ℝ := 2 * ((((w 0 * w 3 + (w 0 * w 4 + w 0 * w 5)) + ((w 0 * w 7 + w 0 * w 10) + (w 1 * w 4 + w 1 * w 5))) + ((w 1 * w 6 + (w 1 * w 7 + w 1 * w 10)) + ((w 2 * w 5 + w 2 * w 6) + (w 2 * w 8 + w 2 * w 11)))) + (((w 3 * w 6 + (w 3 * w 8 + w 3 * w 11)) + ((w 4 * w 8 + w 4 * w 11) + (w 5 * w 9 + w 6 * w 9))) + ((w 7 * w 8 + (w 7 * w 12 + w 8 * w 9)) + ((w 9 * w 10 + w 9 * w 12) + (w 10 * w 11 + w 11 * w 12)))))

def Good (w : W) : Prop := ∃ t : W, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
  mass t = mass w / 2 ∧ energy t ≤ (mass w)^2 / 25

def alpha : ℝ := (3 / 8 : ℝ)

def f0 (w : W) : ℝ := ((((-(w 0)) + (-(w 1))) + ((-(w 2)) + (-(w 9))))) - (-3 / 8 : ℝ) * mass w

def f1 (w : W) : ℝ := ((((-(w 1)) + (-(w 2))) + ((-(w 3)) + (-(w 9))))) - (-3 / 8 : ℝ) * mass w

def f2 (w : W) : ℝ := ((((-(w 2)) + (-(w 3))) + ((-(w 4)) + ((-(w 7)) + (-(w 9)))))) - (-3 / 8 : ℝ) * mass w

def f3 (w : W) : ℝ := ((((-(w 2)) + (-(w 3))) + ((-(w 4)) + ((-(w 7)) + (-(w 10)))))) - (-3 / 8 : ℝ) * mass w

def f4 (w : W) : ℝ := ((((-(w 3)) + (-(w 4))) + ((-(w 5)) + ((-(w 7)) + (-(w 10)))))) - (-3 / 8 : ℝ) * mass w

def f5 (w : W) : ℝ := ((((-(w 4)) + (-(w 5))) + ((-(w 6)) + ((-(w 7)) + (-(w 10)))))) - (-3 / 8 : ℝ) * mass w

def f6 (w : W) : ℝ := ((((-(w 5)) + (-(w 6))) + ((-(w 7)) + (-(w 11))))) - (-3 / 8 : ℝ) * mass w

def f7 (w : W) : ℝ := ((((-(w 0)) + (-(w 1))) + ((-(w 8)) + (-(w 11))))) - (-3 / 8 : ℝ) * mass w

def f8 (w : W) : ℝ := ((((-(w 0)) + (-(w 6))) + ((-(w 8)) + (-(w 11))))) - (-3 / 8 : ℝ) * mass w

def f9 (w : W) : ℝ := ((((-(w 5)) + (-(w 6))) + ((-(w 8)) + (-(w 11))))) - (-3 / 8 : ℝ) * mass w

def f10 (w : W) : ℝ := ((((-(w 0)) + (-(w 1))) + ((-(w 9)) + (-(w 11))))) - (-3 / 8 : ℝ) * mass w

def f11 (w : W) : ℝ := (((-(w 7)) + ((-(w 9)) + (-(w 11))))) - (-3 / 8 : ℝ) * mass w

def f12 (w : W) : ℝ := ((((-(w 0)) + (-(w 1))) + ((-(w 2)) + (-(w 12))))) - (-3 / 8 : ℝ) * mass w

def f13 (w : W) : ℝ := ((((-(w 1)) + (-(w 2))) + ((-(w 3)) + (-(w 12))))) - (-3 / 8 : ℝ) * mass w

def f14 (w : W) : ℝ := ((((-(w 0)) + (-(w 1))) + ((-(w 8)) + (-(w 12))))) - (-3 / 8 : ℝ) * mass w

def f15 (w : W) : ℝ := ((((-(w 0)) + (-(w 6))) + ((-(w 8)) + (-(w 12))))) - (-3 / 8 : ℝ) * mass w

def f16 (w : W) : ℝ := ((((-(w 2)) + (-(w 3))) + ((-(w 4)) + ((-(w 10)) + (-(w 12)))))) - (-3 / 8 : ℝ) * mass w

def f17 (w : W) : ℝ := ((((-(w 3)) + (-(w 4))) + ((-(w 5)) + ((-(w 10)) + (-(w 12)))))) - (-3 / 8 : ℝ) * mass w

def f18 (w : W) : ℝ := ((((-(w 4)) + (-(w 5))) + ((-(w 6)) + ((-(w 10)) + (-(w 12)))))) - (-3 / 8 : ℝ) * mass w

def f19 (w : W) : ℝ := ((((-(w 5)) + (-(w 6))) + ((-(w 8)) + ((-(w 10)) + (-(w 12)))))) - (-3 / 8 : ℝ) * mass w

def f20 (w : W) : ℝ := ((((w 0 + w 1) + (w 2 + w 3)) + ((w 4 + w 5) + (w 6 + w 8)))) - (1 / 2 : ℝ) * mass w

def cut0 (w : W) : ℝ := (((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))) - (1 / 2 : ℝ) * mass w

def cut1 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut2 (w : W) : ℝ := (((w 0 + w 1) + (w 2 + (w 3 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut3 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut4 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut5 (w : W) : ℝ := (((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut6 (w : W) : ℝ := (((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut7 (w : W) : ℝ := (((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut8 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut9 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut10 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut11 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut12 (w : W) : ℝ := (((w 0 + w 1) + (w 2 + (w 3 + w 9)))) - (1 / 2 : ℝ) * mass w

def cut13 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut14 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut15 (w : W) : ℝ := (((w 0 + (w 1 + w 6)) + ((w 8 + w 10) + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut16 (w : W) : ℝ := (((w 0 + (w 1 + w 6)) + ((w 7 + w 8) + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut17 (w : W) : ℝ := (((w 0 + (w 1 + w 4)) + ((w 6 + w 8) + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut18 (w : W) : ℝ := (((w 0 + w 5) + (w 6 + (w 8 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut19 (w : W) : ℝ := (((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut20 (w : W) : ℝ := (((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut21 (w : W) : ℝ := (((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut22 (w : W) : ℝ := (((w 0 + w 1) + (w 2 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut23 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut24 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut25 (w : W) : ℝ := (((w 0 + w 1) + (w 7 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut26 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 9)))) - (1 / 2 : ℝ) * mass w

def cut27 (w : W) : ℝ := (((w 0 + w 2) + (w 3 + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut28 (w : W) : ℝ := (((w 0 + w 1) + (w 3 + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut29 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut30 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut31 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut32 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut33 (w : W) : ℝ := (((w 0 + w 5) + (w 6 + (w 8 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut34 (w : W) : ℝ := (((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut35 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut36 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut37 (w : W) : ℝ := ((((w 1 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut38 (w : W) : ℝ := (((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut39 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut40 (w : W) : ℝ := (((w 0 + w 1) + (w 7 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut41 (w : W) : ℝ := ((((w 0 + w 1) + (w 2 + w 3)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut42 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut43 (w : W) : ℝ := ((((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut44 (w : W) : ℝ := (((w 0 + w 1) + (w 7 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut45 (w : W) : ℝ := (((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut46 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut47 (w : W) : ℝ := (((w 0 + w 1) + (w 2 + (w 3 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut48 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut49 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut50 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut51 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut52 (w : W) : ℝ := (((w 0 + w 1) + (w 2 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut53 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut54 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut55 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut56 (w : W) : ℝ := (((w 0 + w 1) + (w 2 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut57 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut58 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut59 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut60 (w : W) : ℝ := (((w 0 + w 1) + (w 7 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut61 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut62 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut63 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut64 (w : W) : ℝ := ((((w 2 + w 3) + (w 4 + w 5)) + ((w 6 + w 7) + (w 9 + w 10)))) - (1 / 2 : ℝ) * mass w

def cut65 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut66 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut67 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut68 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut69 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut70 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut71 (w : W) : ℝ := ((((w 0 + w 1) + (w 2 + w 3)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut72 (w : W) : ℝ := (((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut73 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut74 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut75 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut76 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut77 (w : W) : ℝ := (((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut78 (w : W) : ℝ := (((w 5 + w 6) + (w 8 + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut79 (w : W) : ℝ := (((w 0 + w 5) + (w 6 + (w 8 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut80 (w : W) : ℝ := (((w 0 + w 5) + (w 6 + (w 8 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut81 (w : W) : ℝ := (((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut82 (w : W) : ℝ := (((w 0 + w 6) + (w 8 + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut83 (w : W) : ℝ := (((w 0 + w 1) + (w 8 + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut84 (w : W) : ℝ := (((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut85 (w : W) : ℝ := (((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut86 (w : W) : ℝ := (((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut87 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut88 (w : W) : ℝ := ((((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut89 (w : W) : ℝ := (((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut90 (w : W) : ℝ := (((w 0 + w 1) + (w 8 + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut91 (w : W) : ℝ := (((w 0 + w 1) + (w 8 + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut92 (w : W) : ℝ := ((((w 0 + w 1) + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut93 (w : W) : ℝ := (((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut94 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut95 (w : W) : ℝ := (((w 0 + w 1) + (w 6 + (w 8 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut96 (w : W) : ℝ := (((w 0 + w 1) + (w 6 + (w 8 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut97 (w : W) : ℝ := (((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut98 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut99 (w : W) : ℝ := (((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut100 (w : W) : ℝ := (((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut101 (w : W) : ℝ := ((((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut102 (w : W) : ℝ := (((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut103 (w : W) : ℝ := ((((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 7) + (w 8 + (w 10 + w 12))))) - (1 / 2 : ℝ) * mass w

def cut104 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut105 (w : W) : ℝ := (((w 0 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut106 (w : W) : ℝ := (((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut107 (w : W) : ℝ := (((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut108 (w : W) : ℝ := (((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut109 (w : W) : ℝ := (((w 0 + w 1) + (w 8 + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut110 (w : W) : ℝ := ((((w 0 + w 2) + (w 3 + w 4)) + ((w 5 + w 6) + (w 8 + (w 10 + w 12))))) - (1 / 2 : ℝ) * mass w

def cut111 (w : W) : ℝ := (((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10)))) - (1 / 2 : ℝ) * mass w

def cut112 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut113 (w : W) : ℝ := (((w 0 + w 1) + (w 8 + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut114 (w : W) : ℝ := (((w 0 + w 1) + (w 8 + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut115 (w : W) : ℝ := ((((w 0 + w 2) + (w 3 + w 4)) + ((w 5 + w 6) + (w 8 + (w 10 + w 12))))) - (1 / 2 : ℝ) * mass w

def cut116 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut117 (w : W) : ℝ := (((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut118 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut119 (w : W) : ℝ := (((w 0 + w 1) + (w 6 + (w 8 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut120 (w : W) : ℝ := (((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut121 (w : W) : ℝ := (((w 0 + (w 1 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut122 (w : W) : ℝ := (((w 0 + w 1) + (w 6 + (w 8 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut123 (w : W) : ℝ := (((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut124 (w : W) : ℝ := ((((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut125 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut126 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut127 (w : W) : ℝ := (((w 0 + w 1) + (w 3 + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut128 (w : W) : ℝ := (((w 0 + w 2) + (w 3 + (w 9 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut129 (w : W) : ℝ := (((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut130 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) - (1 / 2 : ℝ) * mass w

def cut131 (w : W) : ℝ := (((w 0 + w 1) + (w 2 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

def cut132 (w : W) : ℝ := (((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) - (1 / 2 : ℝ) * mass w

end E128Session82f0.QFull

