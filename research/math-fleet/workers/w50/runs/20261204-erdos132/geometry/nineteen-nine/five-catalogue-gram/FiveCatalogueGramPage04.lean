import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern064

private abbrev tbl := table 5 3 0x11251440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -2), (30, 6), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 5), (30, -1), (45, -2), (75, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 4), (27, -2), (30, 4), (45, 2), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -3), (20, -1), (27, 2), (30, 2), (75, -3), (125, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 1), (18, -3), (20, -1), (27, 2), (30, 2), (45, -2), (50, 2), (75, 1), (125, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, 2), (20, -2), (27, -4), (45, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, 1), (18, -2), (20, -1), (27, -2), (30, 4), (45, 2), (50, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(12, 1), (18, -1), (20, -1), (30, -2), (45, -2), (50, 2), (75, 3), (125, -1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(18, 1), (20, -2), (27, -2), (30, 3), (45, 2), (50, 2), (75, -3)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, -19)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(18, -19), (20, 38), (27, 38), (30, -57), (45, -38), (50, -38), (75, 57)] := by
  change add (mul [(1, -19)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, 58)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, 58), (18, -77), (20, -20), (27, 38), (30, -173), (45, -154), (50, 78), (75, 231), (125, -58)] := by
  change add (mul [(1, 58)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -58)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(18, 39), (20, 38), (27, 154), (30, -405), (45, -270), (50, 136), (75, 231), (125, -58)] := by
  change add (mul [(1, -58)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 15)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, 69), (20, 8), (27, 94), (30, -405), (45, -180), (50, 196), (75, 231), (125, -88)] := by
  change add (mul [(1, 15)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -40)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -40), (18, 189), (20, 48), (27, 14), (30, -485), (45, -100), (50, 116), (75, 191), (125, -48)] := by
  change add (mul [(1, -40)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 48)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 8), (18, 45), (27, 110), (30, -389), (45, -100), (50, 116), (75, 47)] := by
  change add (mul [(1, 48)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -3)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 14), (18, 33), (27, 116), (30, -401), (45, -106), (50, 116), (75, 53)] := by
  change add (mul [(1, -3)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -53)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 120), (18, -232), (27, 116), (30, -348), (50, 116)] := by
  change add (mul [(1, -53)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 58)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 4)] := by
  change add (mul [(1, 58)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(0, 0), (0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(0, 0), (0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x11251440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 3 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 3 ≤ 8) x (0 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (1 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (2 : Fin 3)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 3 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 3) 0x11251440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern064

#print axioms Pattern064.checked
#print axioms Pattern064.target_value
#print axioms Pattern064.forced

namespace Pattern065

private abbrev tbl := table 5 3 0x9451440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (27, 2), (30, 4), (45, -5), (75, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 4), (27, -2), (30, 4), (45, 2), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -2), (27, 2), (30, 1), (45, -1), (75, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, 1), (45, 3), (75, -3)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (18, 4), (27, -2), (50, 2), (75, 6), (125, -4)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -2), (18, 4), (27, -2), (45, -4), (50, 2), (75, 7), (125, -4)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, 14)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, -28), (18, 56), (27, -28), (45, -56), (50, 28), (75, 98), (125, -56)] := by
  change add (mul [(1, 14)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -14)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(45, -56), (75, 14)] := by
  change add (mul [(1, -14)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 86)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, 86), (45, 202), (75, -244)] := by
  change add (mul [(1, 86)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -82)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 164), (27, -164), (30, 4), (45, 284), (75, -162)] := by
  change add (mul [(1, -82)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -40)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 80), (18, 4), (27, -84), (30, -156), (45, 204), (75, -82)] := by
  change add (mul [(1, -40)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 40)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by
  change add (mul [(1, 40)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x9451440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 3 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 3 ≤ 8) x (0 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (1 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (2 : Fin 3)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 3 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 3) 0x9451440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern065

#print axioms Pattern065.checked
#print axioms Pattern065.target_value
#print axioms Pattern065.forced

namespace Pattern066

private abbrev tbl := table 5 3 0x11451440
private def codes : List Nat := [0x3213210, 0x4214210, 0x3214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 4), (27, -2), (30, 4), (45, 2), (75, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -1), (27, 3), (45, -3)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, 2), (27, -6), (45, 6)] := by
  change add (mul [(1, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -6), (18, 14), (27, -12), (30, 12), (45, 12), (75, -6)] := by
  change add (mul [(1, 3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -3)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(18, 2)] := by
  change add (mul [(1, -3)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x11451440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 3 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 3 ≤ 8) x (0 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (1 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (2 : Fin 3)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 3 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 3) 0x11451440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern066

#print axioms Pattern066.checked
#print axioms Pattern066.target_value
#print axioms Pattern066.forced

namespace Pattern067

private abbrev tbl := table 5 3 0x2451440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -6), (18, 4), (30, 5), (45, -3), (75, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (30, 10), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -4), (20, -1), (27, 4), (30, 2), (45, -5), (50, 2), (75, 2), (125, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 4), (18, -4), (20, -3), (30, 2), (45, 5), (50, 2), (75, -6), (125, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(8, -4), (12, 4), (18, 4), (20, 4), (27, -4), (30, -8), (45, 4), (50, 4), (75, 4), (125, -4)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, 2), (20, -1), (30, -2), (45, -3), (50, 2), (75, 4), (125, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(12, 2), (20, -3), (30, -3), (45, -2), (50, 3), (75, 2)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(8, -4), (12, 4), (20, 5), (30, -6), (45, -3), (50, 2), (75, 6), (125, -3)] := by decide +kernel
private theorem minor_9 : bank.getD 9 [] = [(8, -4), (12, 2), (20, 6), (45, -2), (75, 4), (125, -2)] := by decide +kernel

private def tail_10 : List (Nat × Poly) := []
private theorem value_10 : weighted bank tail_10 = [] := rfl
private def tail_9 : List (Nat × Poly) := (9, [(1, -28)]) :: tail_10
private theorem value_9 : weighted bank tail_9 = [(8, 112), (12, -56), (20, -168), (45, 56), (75, -112), (125, 56)] := by
  change add (mul [(1, -28)] (bank.getD 9 [])) (weighted bank tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List (Nat × Poly) := (8, [(1, 27)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(8, 4), (12, 52), (20, -33), (30, -162), (45, -25), (50, 54), (75, 50), (125, -25)] := by
  change add (mul [(1, 27)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -256)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(8, 4), (12, -460), (20, 735), (30, 606), (45, 487), (50, -714), (75, -462), (125, -25)] := by
  change add (mul [(1, -256)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 312)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(8, 4), (12, 164), (20, 423), (30, -18), (45, -449), (50, -90), (75, 786), (125, -337)] := by
  change add (mul [(1, 312)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -41)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, 168), (18, -164), (20, 259), (27, 164), (30, 310), (45, -613), (50, -254), (75, 622), (125, -173)] := by
  change add (mul [(1, -41)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 108)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, 168), (12, 432), (18, -596), (20, -65), (27, 164), (30, 526), (45, -73), (50, -38), (75, -26), (125, -65)] := by
  change add (mul [(1, 108)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -65)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, 168), (12, 432), (18, -336), (27, -96), (30, 396), (45, 252), (50, -168), (75, -156)] := by
  change add (mul [(1, -65)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -84)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 168), (12, 600), (18, -336), (27, -96), (30, -444), (45, 420), (75, -156)] := by
  change add (mul [(1, -84)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 108)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 168), (12, -48), (18, 96), (27, -96), (30, 96), (45, 96), (75, -48)] := by
  change add (mul [(1, 108)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -24)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 168)] := by
  change add (mul [(1, -24)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 168, nonzeroFactors := [(0, 0), (0, 0), (0, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((168 : Int) ≠ 0) && isZero (sub
    (mul (constant 168) (mul target (product primeKey [(0, 0), (0, 0), (0, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x2451440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 3 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 3 ≤ 8) x (0 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (1 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (2 : Fin 3)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 3 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 3) 0x2451440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern067

#print axioms Pattern067.checked
#print axioms Pattern067.target_value
#print axioms Pattern067.forced

namespace Pattern068

private abbrev tbl := table 5 3 0xa451440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, -1), (27, 1), (30, 5), (45, -3), (75, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (30, 10), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -4), (20, -1), (27, 3), (30, 1), (45, -4), (50, 2), (75, 2), (125, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 1), (20, -1), (27, -1), (30, -1), (45, 6), (50, 2), (75, -6), (125, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (18, 4), (27, -2), (50, 2), (75, 6), (125, -4)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, 1), (20, -1), (27, 1), (30, -1), (45, -4), (50, 2), (75, 4), (125, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(12, 1), (18, 1), (20, -1), (30, -5), (45, -2), (50, 3), (75, 2)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(12, -2), (18, 2), (30, 3), (45, -7), (50, 1), (75, 7), (125, -3)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, 7)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(12, -14), (18, 14), (30, 21), (45, -49), (50, 7), (75, 49), (125, -21)] := by
  change add (mul [(1, 7)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -41)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, -55), (18, -27), (20, 41), (30, 226), (45, 33), (50, -116), (75, -33), (125, -21)] := by
  change add (mul [(1, -41)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 45)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, -10), (18, -27), (20, -4), (27, 45), (30, 181), (45, -147), (50, -26), (75, 147), (125, -66)] := by
  change add (mul [(1, 45)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -11)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 12), (18, -71), (20, -4), (27, 67), (30, 181), (45, -147), (50, -48), (75, 81), (125, -22)] := by
  change add (mul [(1, -11)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 9)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 21), (18, -71), (20, -13), (27, 58), (30, 172), (45, -93), (50, -30), (75, 27), (125, -13)] := by
  change add (mul [(1, 9)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -13)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 8), (18, -19), (27, 19), (30, 159), (45, -41), (50, -56), (75, 1)] := by
  change add (mul [(1, -13)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -28)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 64), (18, -19), (27, 19), (30, -121), (45, 15), (75, 1)] := by
  change add (mul [(1, -28)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 17)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 30), (18, -36), (27, 36), (30, -36), (45, -36), (75, 18)] := by
  change add (mul [(1, 17)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 9)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 12)] := by
  change add (mul [(1, 9)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 12, nonzeroFactors := [(0, 0), (0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((12 : Int) ≠ 0) && isZero (sub
    (mul (constant 12) (mul target (product primeKey [(0, 0), (0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0xa451440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 3 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 3 ≤ 8) x (0 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (1 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (2 : Fin 3)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 3 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 3) 0xa451440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern068

#print axioms Pattern068.checked
#print axioms Pattern068.target_value
#print axioms Pattern068.forced

namespace Pattern069

private abbrev tbl := table 5 3 0x12451440
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 3), (30, 1), (45, -2), (75, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (18, -3), (20, -1), (27, 4), (45, -6), (50, 2), (75, 3), (125, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -3), (20, -1), (30, 4), (45, 4), (75, -5), (125, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, 2), (20, -2), (27, -4), (45, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, 1), (18, -1), (20, -1), (45, -2), (50, 2), (75, 3), (125, -1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, 1), (20, -1), (30, -2), (45, -2), (50, 1), (75, 2)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, 1), (20, -2), (30, 1), (45, -4), (50, 4), (75, 3), (125, -2)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, -23)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(18, -23), (20, 46), (30, -23), (45, 92), (50, -92), (75, -69), (125, 46)] := by
  change add (mul [(1, -23)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 40)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 40), (18, -23), (20, 6), (30, -103), (45, 12), (50, -52), (75, 11), (125, 46)] := by
  change add (mul [(1, 40)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -46)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, -6), (18, 23), (20, 52), (30, -103), (45, 104), (50, -144), (75, -127), (125, 92)] := by
  change add (mul [(1, -46)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 5)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -6), (18, 33), (20, 42), (27, -20), (30, -103), (45, 134), (50, -124), (75, -127), (125, 82)] := by
  change add (mul [(1, 5)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -20)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -26), (18, 93), (20, 62), (27, -20), (30, -183), (45, 54), (50, -124), (75, -27), (125, 62)] := by
  change add (mul [(1, -20)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 62)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 36), (18, -93), (27, 228), (30, -183), (45, -318), (75, 159)] := by
  change add (mul [(1, 62)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -45)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 126), (18, -228), (27, 228), (30, -228), (45, -228), (75, 114)] := by
  change add (mul [(1, -45)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 57)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 12)] := by
  change add (mul [(1, 57)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 12, nonzeroFactors := [(0, 0), (0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((12 : Int) ≠ 0) && isZero (sub
    (mul (constant 12) (mul target (product primeKey [(0, 0), (0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x12451440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 3 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 3 ≤ 8) x (0 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (1 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (2 : Fin 3)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 3 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 3) 0x12451440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern069

#print axioms Pattern069.checked
#print axioms Pattern069.target_value
#print axioms Pattern069.forced

namespace Pattern070

private abbrev tbl := table 5 3 0x9091440
private def codes : List Nat := [0x3213210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (18, 6), (20, 4), (27, -4), (45, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (30, 10), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, 1), (20, -3), (27, -1), (45, 4), (50, 1), (75, -4), (125, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, 1), (12, -1), (18, -1), (20, -4), (30, 5), (45, 2), (50, 1), (75, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (30, 6), (45, -2), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, 1), (18, 5), (20, -2), (27, -3), (30, -4), (45, 3), (50, 2), (75, -1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(8, 1), (12, -2), (20, -3), (27, 1), (30, 4), (45, -6), (50, 1), (75, 4), (125, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(12, -2), (18, 2), (20, 1), (30, 5), (45, -7), (50, -2), (75, 5), (125, -1)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 3)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, -6), (18, 6), (20, 3), (30, 15), (45, -21), (50, -6), (75, 15), (125, -3)] := by
  change add (mul [(1, 3)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -5)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(8, -5), (12, 4), (18, 6), (20, 18), (27, -5), (30, -5), (45, 9), (50, -11), (75, -5), (125, 2)] := by
  change add (mul [(1, -5)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 5)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, -5), (12, 9), (18, 31), (20, 8), (27, -20), (30, -25), (45, 24), (50, -1), (75, -10), (125, 2)] := by
  change add (mul [(1, 5)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 5)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, -5), (12, -1), (18, 31), (20, 8), (27, -20), (30, 5), (45, 14), (50, -1), (75, 10), (125, -8)] := by
  change add (mul [(1, 5)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -11)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -16), (12, 10), (18, 42), (20, 52), (27, -20), (30, -50), (45, -8), (50, -12), (75, 32), (125, -8)] := by
  change add (mul [(1, -11)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 8)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -8), (12, 10), (18, 42), (20, 28), (27, -28), (30, -50), (45, 24), (50, -4)] := by
  change add (mul [(1, 8)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 5)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -8), (18, 42), (20, 28), (27, -28), (45, 14), (50, -14)] := by
  change add (mul [(1, 5)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -7)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 6)] := by
  change add (mul [(1, -7)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 6, nonzeroFactors := [(0, 0), (0, 0), (0, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((6 : Int) ≠ 0) && isZero (sub
    (mul (constant 6) (mul target (product primeKey [(0, 0), (0, 0), (0, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x9091440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 3 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 3 ≤ 8) x (0 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (1 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (2 : Fin 3)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 3 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 3) 0x9091440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern070

#print axioms Pattern070.checked
#print axioms Pattern070.target_value
#print axioms Pattern070.forced

namespace Pattern071

private abbrev tbl := table 5 3 0x2491440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -6), (18, 3), (27, -1), (30, 6), (45, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (30, 8), (45, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (18, -2), (27, 1), (30, 2), (75, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 1), (18, -1), (30, 1), (45, 2), (75, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(8, -4), (12, 2), (20, 6), (45, -2), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(8, -4), (12, 3), (18, -2), (20, 6), (27, 1), (30, -2), (45, -4), (75, 5), (125, -2)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, -1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(8, 4), (12, -3), (18, 2), (20, -6), (27, -1), (30, 2), (45, 4), (75, -5), (125, 2)] := by
  change add (mul [(1, -1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, -1), (18, 2), (27, -1), (30, 2), (45, 2), (75, -1)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 16)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 15), (18, -14), (27, -1), (30, 18), (45, 34), (75, -33)] := by
  change add (mul [(1, 16)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -23)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 38), (18, 32), (27, -24), (30, -28), (45, 34), (75, -10)] := by
  change add (mul [(1, -23)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 9)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 20), (18, 32), (27, -24), (30, 44), (45, 16), (75, -10)] := by
  change add (mul [(1, 9)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -4)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 44), (18, 20), (27, -20), (30, 20), (45, 20), (75, -10)] := by
  change add (mul [(1, -4)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -5)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 54)] := by
  change add (mul [(1, -5)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 54, nonzeroFactors := [(0, 0), (0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((54 : Int) ≠ 0) && isZero (sub
    (mul (constant 54) (mul target (product primeKey [(0, 0), (0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x2491440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 3 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 3 ≤ 8) x (0 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (1 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (2 : Fin 3)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 3 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 3) 0x2491440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern071

#print axioms Pattern071.checked
#print axioms Pattern071.target_value
#print axioms Pattern071.forced

namespace Pattern072

private abbrev tbl := table 5 3 0xa491440
private def codes : List Nat := [0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, -2), (30, 6), (45, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (30, 8), (45, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (30, 1), (45, 1), (75, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, 1), (45, 2), (75, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (30, 6), (45, -2), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (30, 6), (45, -6), (75, 5), (125, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, -3)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 6), (30, -18), (45, 18), (75, -15), (125, 6)] := by
  change add (mul [(1, -3)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 3)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(45, 12), (75, -3)] := by
  change add (mul [(1, 3)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -13)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(30, -13), (45, -14), (75, 23)] := by
  change add (mul [(1, -13)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 23)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, -46), (30, 10), (45, 9)] := by
  change add (mul [(1, 23)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 16)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -32), (18, -46), (30, 138), (45, -23)] := by
  change add (mul [(1, 16)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -23)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 14)] := by
  change add (mul [(1, -23)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 14, nonzeroFactors := [(0, 0), (0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((14 : Int) ≠ 0) && isZero (sub
    (mul (constant 14) (mul target (product primeKey [(0, 0), (0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0xa491440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 3 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 3 ≤ 8) x (0 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (1 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (2 : Fin 3)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 3 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 3) 0xa491440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern072

#print axioms Pattern072.checked
#print axioms Pattern072.target_value
#print axioms Pattern072.forced

namespace Pattern073

private abbrev tbl := table 5 3 0x12491440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 2), (27, -1), (30, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (30, 8), (45, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -1), (27, 1), (45, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -1), (30, 2), (45, 2), (75, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (30, 2), (45, -2), (50, 4), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(20, -2), (27, 1), (30, 2), (45, -6), (50, 4), (75, 4), (125, -2)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, 4)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(20, -8), (27, 4), (30, 8), (45, -24), (50, 16), (75, 16), (125, -8)] := by
  change add (mul [(1, 4)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -4)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(27, 4), (45, -16)] := by
  change add (mul [(1, -4)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 10)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, -10), (27, 4), (30, 20), (45, 4), (75, -20)] := by
  change add (mul [(1, 10)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -38)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 28), (27, -34), (30, 20), (45, 42), (75, -20)] := by
  change add (mul [(1, -38)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -2), (18, 28), (27, -34), (30, 28), (45, 40), (75, -20)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 6)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -14), (18, 40), (27, -40), (30, 40), (45, 40), (75, -20)] := by
  change add (mul [(1, 6)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -10)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 6)] := by
  change add (mul [(1, -10)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 6, nonzeroFactors := [(0, 0), (0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((6 : Int) ≠ 0) && isZero (sub
    (mul (constant 6) (mul target (product primeKey [(0, 0), (0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x12491440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 3 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 3 ≤ 8) x (0 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (1 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (2 : Fin 3)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 3 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 3) 0x12491440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern073

#print axioms Pattern073.checked
#print axioms Pattern073.target_value
#print axioms Pattern073.forced

namespace Pattern074

private abbrev tbl := table 5 4 0x1b691440
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 2), (27, -1), (30, 4), (42, -2), (45, -2), (50, -2), (63, 2), (70, 4), (75, 1), (98, -2), (105, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (30, 6), (42, 2), (45, -2), (50, -2), (70, 4), (98, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -1), (42, 2), (45, 2), (50, 1), (70, 1), (75, -2), (98, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, 1), (30, -2), (45, -1), (50, 1), (63, -1), (70, 1), (75, 2), (98, -2), (105, -2), (125, -1), (147, 2), (175, 2), (245, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(27, 1), (28, -2), (42, 2), (45, -3), (63, -3), (70, 4), (75, 3), (105, -1), (125, -1), (147, 2), (245, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(27, -1), (28, 2), (42, -2), (45, 3), (63, 3), (70, -4), (75, -3), (105, 1), (125, 1), (147, -2), (245, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 1), (27, -1), (28, 2), (30, -2), (42, -2), (45, 2), (50, 1), (63, 2), (70, -3), (75, -1), (98, -2), (105, -1), (175, 2)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, 2), (27, -1), (28, 2), (30, -2), (42, -4), (63, 2), (70, -4), (75, 1), (105, -1), (175, 2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -2), (18, 2), (27, -1), (28, 2), (30, 4), (42, -2), (45, -2), (50, -2), (63, 2), (75, 1), (98, -2), (105, -1), (175, 2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(28, 2), (70, -4), (175, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(3, 0), (0, 3), (0, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(3, 0), (0, 3), (0, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b691440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 4 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 4 ≤ 8) x (0 : Fin 4),
    key_value (by decide : 4 ≤ 8) x (1 : Fin 4),
    key_value (by decide : 4 ≤ 8) x (2 : Fin 4),
    key_value (by decide : 4 ≤ 8) x (3 : Fin 4)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 4 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 4) 0x1b691440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern074

#print axioms Pattern074.checked
#print axioms Pattern074.target_value
#print axioms Pattern074.forced

namespace Pattern075

private abbrev tbl := table 5 4 0x12699440
private def codes : List Nat := [0x3213210, 0x3214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -4), (42, 4), (63, 4), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -1), (27, 1), (63, -1)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -4)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 4), (27, -4), (63, 4)] := by
  change add (mul [(1, -4)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2), (42, -4), (147, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 0), (0, 4), (0, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 0), (0, 4), (0, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x12699440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 4 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 4 ≤ 8) x (0 : Fin 4),
    key_value (by decide : 4 ≤ 8) x (1 : Fin 4),
    key_value (by decide : 4 ≤ 8) x (2 : Fin 4),
    key_value (by decide : 4 ≤ 8) x (3 : Fin 4)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 4 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 4) 0x12699440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern075

#print axioms Pattern075.checked
#print axioms Pattern075.target_value
#print axioms Pattern075.forced

namespace Pattern076

private abbrev tbl := table 5 3 0x11242440
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (12, 4), (18, -2), (30, 6), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (30, 4), (45, 1), (50, -1), (75, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (27, -1), (30, -3), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, -1), (12, 3), (18, -3), (20, 2), (27, 1), (30, -1), (45, -1), (50, -1), (75, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(8, -1), (12, 4), (18, -3), (20, -1), (30, 2), (45, -2), (75, 2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(8, -1), (12, 3), (18, -3), (20, 2), (27, 1), (30, 1), (45, -3), (50, -3), (75, 2)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(12, -1), (18, 2), (27, -3), (30, 3), (45, 6), (75, -6)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(20, -2), (27, -2), (30, 6), (45, 4), (75, -2)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, -277)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(20, 554), (27, 554), (30, -1662), (45, -1108), (75, 554)] := by
  change add (mul [(1, -277)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, 144)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, -144), (18, 288), (20, 554), (27, 122), (30, -1230), (45, -244), (75, -310)] := by
  change add (mul [(1, 144)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -295)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(8, 295), (12, -1029), (18, 1173), (20, -36), (27, -173), (30, -1525), (45, 641), (50, 885), (75, -900)] := by
  change add (mul [(1, -295)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 267)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, 28), (12, 39), (18, 372), (20, -303), (27, -173), (30, -991), (45, 107), (50, 885), (75, -366)] := by
  change add (mul [(1, 267)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 91)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, 28), (12, -143), (18, 736), (20, -303), (27, -537), (30, -627), (45, 471), (50, 885), (75, -548)] := by
  change add (mul [(1, 91)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 396)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -368), (12, 1045), (18, -452), (20, 489), (27, -141), (30, -1023), (45, 75), (50, 489), (75, 244)] := by
  change add (mul [(1, 396)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -141)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -368), (12, 904), (18, -452), (20, 489), (30, -600), (45, -489), (50, 489), (75, 526)] := by
  change add (mul [(1, -141)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 489)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -368), (12, 904), (18, -452), (30, 1356), (75, -452)] := by
  change add (mul [(1, 489)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -226)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 84)] := by
  change add (mul [(1, -226)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 84, nonzeroFactors := [(0, 0), (0, 0), (0, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((84 : Int) ≠ 0) && isZero (sub
    (mul (constant 84) (mul target (product primeKey [(0, 0), (0, 0), (0, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x11242440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 3 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 3 ≤ 8) x (0 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (1 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (2 : Fin 3)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 3 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 3) 0x11242440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern076

#print axioms Pattern076.checked
#print axioms Pattern076.target_value
#print axioms Pattern076.forced

namespace Pattern077

private abbrev tbl := table 5 3 0x9442440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (20, 4), (30, 6), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (30, -1), (45, 2), (50, 4), (75, -3)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (30, 4), (45, -2), (50, 4), (75, 4), (125, -4)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (18, 1), (20, 2), (30, -2), (45, 1), (50, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(8, -1), (12, 2), (18, -1), (20, 3), (45, 1), (50, -4), (75, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (18, 4), (27, -2), (30, 6), (50, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(8, -1), (18, 1), (20, 3), (45, -3), (50, -2), (75, 3)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(8, -1), (12, 2), (18, -1), (20, 3), (45, 1), (50, -4), (75, -5), (125, 4)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(12, -2), (18, 4), (20, 1), (27, -2), (30, 3), (50, -2), (75, -1)] := by decide +kernel
private theorem minor_9 : bank.getD 9 [] = [(12, -2), (18, 4), (27, -2), (50, 2), (75, 6), (125, -4)] := by decide +kernel

private def tail_10 : List (Nat × Poly) := []
private theorem value_10 : weighted bank tail_10 = [] := rfl
private def tail_9 : List (Nat × Poly) := (9, [(1, 75)]) :: tail_10
private theorem value_9 : weighted bank tail_9 = [(12, -150), (18, 300), (27, -150), (50, 150), (75, 450), (125, -300)] := by
  change add (mul [(1, 75)] (bank.getD 9 [])) (weighted bank tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List (Nat × Poly) := (8, [(1, -77)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(12, 4), (18, -8), (20, -77), (27, 4), (30, -231), (50, 304), (75, 527), (125, -300)] := by
  change add (mul [(1, -77)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, 194)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(8, -194), (12, 392), (18, -202), (20, 505), (27, 4), (30, -231), (45, 194), (50, -472), (75, -443), (125, 476)] := by
  change add (mul [(1, 194)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -68)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(8, -126), (12, 392), (18, -270), (20, 301), (27, 4), (30, -231), (45, 398), (50, -336), (75, -647), (125, 476)] := by
  change add (mul [(1, -68)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, -126), (12, 388), (18, -262), (20, 301), (30, -219), (45, 398), (50, -340), (75, -647), (125, 476)] := by
  change add (mul [(1, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -126)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 136), (18, -136), (20, -77), (30, -219), (45, 272), (50, 164), (75, -773), (125, 476)] := by
  change add (mul [(1, -126)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 136)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, 195), (30, -491), (45, 408), (50, -108), (75, -773), (125, 476)] := by
  change add (mul [(1, 136)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 119)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, -43), (30, -15), (45, 170), (50, 368), (75, -297)] := by
  change add (mul [(1, 119)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -99)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 56), (30, 84), (45, -28), (50, -28)] := by
  change add (mul [(1, -99)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -14)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 28)] := by
  change add (mul [(1, -14)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 28, nonzeroFactors := [(0, 0), (0, 0), (0, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((28 : Int) ≠ 0) && isZero (sub
    (mul (constant 28) (mul target (product primeKey [(0, 0), (0, 0), (0, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x9442440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 3 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 3 ≤ 8) x (0 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (1 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (2 : Fin 3)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 3 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 3) 0x9442440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern077

#print axioms Pattern077.checked
#print axioms Pattern077.target_value
#print axioms Pattern077.forced

namespace Pattern078

private abbrev tbl := table 5 3 0x1244a440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (20, -2), (30, 10), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (20, -2), (30, 8), (45, 1), (50, -2), (75, -3), (125, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (20, -2), (30, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -1), (30, -1), (45, 2), (50, 1), (75, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -1), (27, -1), (30, 3), (45, 4), (50, -1), (75, -4), (125, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (27, -2), (30, 6), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, -1), (27, 1), (30, 1), (45, -4), (50, 1), (75, 4), (125, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(20, -2), (27, -1), (30, 4), (45, 3), (50, 2), (75, -5)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, -1)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(20, 2), (27, 1), (30, -4), (45, -3), (50, -2), (75, 5)] := by
  change add (mul [(1, -1)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(18, 1), (20, 2), (30, -5), (45, 1), (50, -3), (75, 1), (125, 1)] := by
  change add (mul [(1, -1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, 1), (20, 6), (27, 4), (30, -17), (45, -7), (50, -3), (75, 5), (125, 1)] := by
  change add (mul [(1, -2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 4)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, -3), (20, 6), (30, -5), (45, 9), (50, -7), (75, -11), (125, 5)] := by
  change add (mul [(1, 4)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -3)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, 6), (30, -2), (45, 3), (50, -10), (75, -5), (125, 5)] := by
  change add (mul [(1, -3)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, -2), (20, 4), (30, 4), (45, 3), (50, -6), (75, -5), (125, 3)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 4), (20, 10), (30, -20), (75, 4)] := by
  change add (mul [(1, -3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 6)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 6, nonzeroFactors := [(0, 0), (0, 0), (2, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((6 : Int) ≠ 0) && isZero (sub
    (mul (constant 6) (mul target (product primeKey [(0, 0), (0, 0), (2, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x1244a440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 3 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 3 ≤ 8) x (0 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (1 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (2 : Fin 3)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 3 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 3) 0x1244a440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern078

#print axioms Pattern078.checked
#print axioms Pattern078.target_value
#print axioms Pattern078.forced

namespace Pattern079

private abbrev tbl := table 5 3 0x1228a440
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 8), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (30, 4), (75, -1)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 4), (30, -8), (75, 2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (0, 0), (2, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (0, 0), (2, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x1228a440, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 3 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 3 ≤ 8) x (0 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (1 : Fin 3),
    key_value (by decide : 3 ≤ 8) x (2 : Fin 3)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 3 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 3) 0x1228a440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern079

#print axioms Pattern079.checked
#print axioms Pattern079.target_value
#print axioms Pattern079.forced

end Erdos132.FiveCatalogueGram
