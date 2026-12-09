import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern144

private abbrev tbl := table 5 5 0x198da448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(44, -2), (66, 4), (75, -2), (99, -2), (105, 4), (110, 2), (147, -2), (154, 2), (165, 2), (231, 2), (242, -2), (385, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 2), (27, -1), (28, 1), (44, -1), (45, 2), (50, 1), (63, 1), (66, -1), (70, -3), (75, -2), (105, 1), (110, 2), (125, -1), (147, -2), (154, 1), (165, -1), (175, 2), (231, 1), (275, 1), (385, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (30, 2), (42, 4), (45, -2), (50, 2), (70, -2), (75, 4), (105, 2), (125, -4), (147, -2), (175, 2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (18, 2), (27, -1), (28, 1), (30, -1), (42, 1), (44, 1), (45, 1), (50, 1), (63, 2), (66, -1), (70, -2), (75, -1), (98, -1), (105, 1), (110, -1), (147, -3), (165, 1), (175, -1), (231, -1), (245, 2), (385, -1), (539, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (18, 1), (28, -1), (42, 2), (44, 1), (45, -1), (50, 1), (63, -1), (70, 1), (75, 1), (98, 1), (105, 4), (110, -2), (125, -1), (147, -1), (154, -2), (175, -1), (275, 1), (385, -2), (539, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(28, -2), (42, 2), (63, -2), (70, 2), (98, 2), (105, 2), (147, 2), (175, -2), (245, 2), (343, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(45, -2), (63, 2), (66, 3), (99, -1), (105, 2), (110, -2), (147, -2), (154, 1), (165, 3), (231, -3), (242, -1), (275, 1), (605, -1), (847, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, 2), (30, -1), (42, -2), (45, 1), (63, -2), (70, 1), (75, -3), (105, 3), (110, -1), (125, 1), (147, 2), (165, -2), (175, -2), (275, 3), (385, -1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(18, 1), (27, -1), (30, -1), (45, 2), (66, -1), (70, 1), (75, -2), (98, -1), (110, 1), (125, 1), (147, 1), (154, 1), (165, 1), (175, -3), (231, 1), (245, 2), (275, -1), (539, -1)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(3, -2)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(54, -2), (81, 2), (90, 2), (135, -4), (198, 2), (210, -2), (225, 4), (294, 2), (330, -2), (375, -2), (441, -2), (462, -2), (495, -2), (525, 6), (693, -2), (735, -4), (825, 2), (1617, 2)] := by
  change add (mul [(3, -2)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(3, 2), (11, -2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(54, 2), (81, 2), (126, -4), (135, -2), (189, -4), (198, -2), (225, -2), (294, 2), (315, 6), (330, -2), (441, 2), (462, 2), (495, -8), (525, 2), (693, 2), (735, -4), (770, -2), (825, 14), (1155, -8), (1210, 2), (1375, -2), (1617, -2), (1815, 4), (1925, 4), (3025, -6), (4235, 2)] := by
  change add (mul [(3, 2), (11, -2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(3, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(54, 2), (81, 2), (126, -4), (135, 2), (189, -8), (198, -8), (225, -2), (294, 2), (297, 2), (315, 2), (330, 2), (441, 6), (495, -14), (525, 2), (693, 8), (726, 2), (735, -4), (770, -2), (825, 12), (1155, -8), (1210, 2), (1375, -2), (1617, -2), (1815, 6), (1925, 4), (2541, -2), (3025, -6), (4235, 2)] := by
  change add (mul [(3, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(3, 4)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(54, 2), (81, 2), (84, -8), (126, 4), (135, 2), (189, -16), (198, -8), (210, 8), (225, -2), (294, 10), (297, 2), (315, 10), (330, 2), (441, 14), (495, -14), (525, -6), (693, 8), (726, 2), (735, 4), (770, -2), (825, 12), (1029, -8), (1155, -8), (1210, 2), (1375, -2), (1617, -2), (1815, 6), (1925, 4), (2541, -2), (3025, -6), (4235, 2)] := by
  change add (mul [(3, 4)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, 2), (3, -4), (5, -6)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(24, -2), (36, 6), (54, -2), (56, -2), (60, 6), (81, 2), (88, 2), (90, -8), (100, 2), (126, -6), (132, -4), (135, 6), (140, 8), (150, -2), (189, -12), (196, 2), (198, -8), (220, -10), (250, -8), (294, 4), (297, 2), (308, -4), (330, 10), (350, -8), (375, -2), (441, 18), (462, 8), (490, -6), (495, -14), (525, -26), (550, 14), (625, 6), (693, 8), (726, 2), (735, 10), (770, 6), (825, 8), (875, 6), (1029, -8), (1078, 2), (1210, 2), (1375, -8), (1617, -6), (1815, 6), (1925, 16), (2541, -2), (2695, -6), (3025, -6), (4235, 2)] := by
  change add (mul [(2, 2), (3, -4), (5, -6)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, -3), (3, 5), (5, 7)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(24, 1), (36, -5), (54, 11), (56, -5), (60, 2), (81, -3), (84, 2), (88, -1), (90, -2), (100, -1), (126, -7), (132, 4), (135, 4), (140, 21), (150, -1), (189, -2), (196, 5), (198, -13), (210, -6), (225, 2), (250, -1), (294, 8), (297, 2), (308, -4), (315, 19), (330, -5), (350, -19), (375, -9), (441, 3), (462, 11), (490, -19), (495, -9), (525, -24), (550, 7), (625, 6), (693, 3), (726, 2), (735, -1), (770, 9), (825, 15), (875, -1), (1029, -8), (1078, -1), (1155, -12), (1210, 2), (1225, 14), (1375, -8), (1617, -1), (1815, 6), (1925, 9), (2541, -2), (2695, 1), (3025, -6), (4235, 2)] := by
  change add (mul [(2, -3), (3, 5), (5, 7)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, -2), (3, 4), (5, 4), (7, -2), (11, -6)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(24, 5), (36, -13), (54, 11), (56, -5), (60, -10), (81, -3), (84, -2), (88, -1), (90, 10), (100, -5), (126, 9), (132, 16), (135, -4), (140, 25), (150, 7), (189, -2), (196, 5), (198, -13), (210, -6), (225, 10), (250, 15), (294, 4), (297, 2), (308, -4), (315, 31), (330, -17), (350, -35), (375, -9), (441, -5), (462, -13), (490, -15), (495, 3), (525, -16), (550, -5), (625, -10), (693, 3), (726, 2), (735, -13), (770, 21), (825, -9), (875, 15), (1029, -4), (1078, -1), (1155, -24), (1210, 2), (1225, 10), (1375, 16), (1617, 11), (1815, 6), (1925, -3), (2541, -2), (2695, 1), (3025, -6), (4235, 2)] := by
  change add (mul [(2, -2), (3, 4), (5, 4), (7, -2), (11, -6)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, 5), (3, -3), (5, -10), (7, -5), (11, 6)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(88, -6), (126, 4), (132, 8), (150, -6), (198, 2), (210, 8), (220, 20), (225, -4), (294, -6), (297, -4), (308, 12), (315, 8), (330, -18), (375, 14), (441, -4), (462, -6), (484, -6), (495, 18), (525, -22), (550, -14), (693, 6), (726, -4), (735, 2), (770, -22), (825, -14), (1029, 6), (1078, -6), (1155, -20), (1210, 14), (1617, -6), (1694, 6), (1925, 14), (2541, 4), (2695, 6), (4235, -4)] := by
  change add (mul [(2, 5), (3, -3), (5, -10), (7, -5), (11, 6)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, -3), (3, -2), (5, 7), (7, 3)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(126, 4), (210, -4), (462, -4), (693, -4), (770, 4), (1155, 4), (2541, 4), (4235, -4)] := by
  change add (mul [(2, -3), (3, -2), (5, 7), (7, 3)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(3, 0), (0, 5), (1, 3), (1, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(3, 0), (0, 5), (1, 3), (1, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x198da448, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 5 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 5 ≤ 8) x (0 : Fin 5),
    key_value (by decide : 5 ≤ 8) x (1 : Fin 5),
    key_value (by decide : 5 ≤ 8) x (2 : Fin 5),
    key_value (by decide : 5 ≤ 8) x (3 : Fin 5),
    key_value (by decide : 5 ≤ 8) x (4 : Fin 5)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 5 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 5) 0x198da448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern144

#print axioms Pattern144.checked
#print axioms Pattern144.target_value
#print axioms Pattern144.forced

namespace Pattern145

private abbrev tbl := table 5 4 0x134d3448
private def codes : List Nat := [0x3213210, 0x3214310, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (45, -2), (70, 2), (105, 6), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, 2), (28, -1), (30, -2), (42, 1), (50, -2), (70, 1), (75, 2), (105, -4), (147, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -1), (42, 2), (63, -2), (70, -1), (98, 1), (105, 4), (175, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, 2), (45, -2), (50, -2), (70, 1), (75, 2), (105, 2), (147, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(42, 1), (70, -3), (98, 1), (147, -2), (175, 2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(42, 1), (70, -3), (98, 1), (147, -2), (175, 2)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(30, -2), (42, 1), (45, 2), (50, 2), (70, -4), (75, -2), (98, 1), (105, -2), (175, 2)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(28, 1), (30, -2), (42, -1), (45, 2), (50, 2), (63, 2), (70, -3), (75, -2), (105, -6), (175, 4)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 2), (30, -4), (45, 2), (63, 2), (70, -2), (105, -10), (147, 2), (175, 4)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(63, 2), (105, -4), (175, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(3, 0), (1, 3), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(3, 0), (1, 3), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x134d3448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x134d3448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern145

#print axioms Pattern145.checked
#print axioms Pattern145.target_value
#print axioms Pattern145.forced

namespace Pattern146

private abbrev tbl := table 5 4 0x1a29b448
private def codes : List Nat := [0x3213210, 0x4214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 2), (27, -2), (42, 4), (63, 4), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (30, 4), (42, -2), (45, -2), (70, 4), (105, 4), (245, -2)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(3, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(60, -2), (90, 4), (126, -2), (135, -2), (210, 4), (315, 4), (735, -2)] := by
  change add (mul [(3, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(5, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(90, 2), (126, -2)] := by
  change add (mul [(5, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0), (1, 0), (2, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0), (1, 0), (2, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1a29b448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a29b448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern146

#print axioms Pattern146.checked
#print axioms Pattern146.target_value
#print axioms Pattern146.forced

namespace Pattern147

private abbrev tbl := table 5 4 0x1269b448
private def codes : List Nat := [0x3213210, 0x4214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (63, -2), (98, 2), (147, 4), (343, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (30, 4), (42, -2), (45, -2), (70, 4), (105, 4), (245, -2)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(7, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(140, 2), (210, -4), (294, 2), (315, 2), (490, -4), (735, -4), (1715, 2)] := by
  change add (mul [(7, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(5, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(294, 2), (490, -2)] := by
  change add (mul [(5, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (3, 0), (3, 0), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (3, 0), (3, 0), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1269b448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1269b448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern147

#print axioms Pattern147.checked
#print axioms Pattern147.target_value
#print axioms Pattern147.forced

namespace Pattern148

private abbrev tbl := table 5 4 0x1a69b448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (63, -2), (98, 2), (147, 4), (343, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (30, 2), (42, -1), (45, -1), (63, 1), (70, 2), (98, -1), (105, 2), (147, -2), (245, -1), (343, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (30, 4), (42, -2), (45, -2), (70, 4), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, -1), (28, 2), (30, 2), (42, -3), (45, -1), (63, 1), (98, -1), (105, 2), (147, -2), (245, -1), (343, 1)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, -1), (28, 2), (30, 2), (42, -3), (45, -1), (63, 1), (98, -1), (105, 2), (147, -2), (245, -1), (343, 1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 1), (28, 2), (30, -2), (42, -1), (45, 1), (63, 1), (70, -4), (98, -1), (105, -2), (147, -2), (245, 1), (343, 1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, 2), (42, -2), (63, 2), (70, -2), (98, -2), (147, -4), (343, 2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(42, 2), (70, -2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (3, 0), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (3, 0), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1a69b448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a69b448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern148

#print axioms Pattern148.checked
#print axioms Pattern148.target_value
#print axioms Pattern148.forced

namespace Pattern149

private abbrev tbl := table 5 4 0x94db448
private def codes : List Nat := [0x4214320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(50, -1), (75, -2), (125, 1), (175, 1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(75, 8), (125, -4)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(75, -8), (125, 4)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -4)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(50, 4), (175, -4)] := by
  change add (mul [(1, -4)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(2, 0), (2, 0), (0, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(2, 0), (2, 0), (0, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x94db448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x94db448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern149

#print axioms Pattern149.checked
#print axioms Pattern149.target_value
#print axioms Pattern149.forced

namespace Pattern150

private abbrev tbl := table 5 3 0x824a088
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -2), (50, 2), (75, 6), (125, -4)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -1), (18, 3), (20, 3), (27, -2), (30, -3), (50, -1), (75, 3), (125, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -2), (18, 6), (20, 4), (27, -4), (45, 2), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, -1), (12, 2), (18, -1), (20, 3), (30, -1), (45, -2), (50, -3), (75, 1), (125, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (18, -1), (27, 2), (30, 4), (45, -4), (75, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (18, 4), (27, -2), (30, 4), (45, 2), (75, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -2), (18, 4), (20, 1), (27, -2), (30, 3), (45, -4), (50, -2), (75, 4), (125, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(12, -1), (18, -1), (20, 2), (27, 2), (45, -2), (50, -2), (75, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(12, -2), (18, 4), (27, -2), (30, 6), (50, -2)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, -6)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(12, 12), (18, -24), (27, 12), (30, -36), (50, 12)] := by
  change add (mul [(1, -6)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -3)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, 15), (18, -21), (20, -6), (27, 6), (30, -36), (45, 6), (50, 18), (75, -3)] := by
  change add (mul [(1, -3)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -4)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 23), (18, -37), (20, -10), (27, 14), (30, -48), (45, 22), (50, 26), (75, -19), (125, 4)] := by
  change add (mul [(1, -4)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 23)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, -23), (18, 55), (20, -10), (27, -32), (30, 44), (45, 68), (50, 26), (75, -65), (125, 4)] := by
  change add (mul [(1, 23)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 3)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -26), (18, 52), (20, -10), (27, -26), (30, 56), (45, 56), (50, 26), (75, -62), (125, 4)] := by
  change add (mul [(1, 3)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 14)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -14), (12, 2), (18, 38), (20, 32), (27, -26), (30, 42), (45, 28), (50, -16), (75, -48), (125, 18)] := by
  change add (mul [(1, 14)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -14)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 14), (12, 2), (18, -46), (20, -24), (27, 30), (30, 42), (50, 12), (75, -48), (125, 18)] := by
  change add (mul [(1, -14)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 14)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 2), (18, -4), (20, 18), (27, 2), (50, -2), (75, -6), (125, 4)] := by
  change add (mul [(1, 14)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 18)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 18, nonzeroFactors := [(0, 0), (0, 0), (2, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((18 : Int) ≠ 0) && isZero (sub
    (mul (constant 18) (mul target (product primeKey [(0, 0), (0, 0), (2, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x824a088, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x824a088 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern150

#print axioms Pattern150.checked
#print axioms Pattern150.target_value
#print axioms Pattern150.forced

namespace Pattern151

private abbrev tbl := table 5 3 0x1208a088
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4314310, 0x4214320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -4), (12, 4), (18, 4), (20, 4), (27, -4), (30, -8), (45, 4), (50, 4), (75, 4), (125, -4)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 2), (20, 2), (27, -1), (30, 2), (50, -4), (75, -1), (125, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (30, 4), (45, -2), (50, 4), (75, 2), (125, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -3), (18, 2), (20, 2), (27, 1), (30, 2), (45, -4), (50, -4), (75, 1), (125, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -2), (20, -2), (30, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -1), (18, 2), (27, -1), (30, -2), (45, 4), (75, -3)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(8, -4), (12, 2), (20, 6), (45, -2), (75, 4), (125, -2)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, 4)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(8, -16), (12, 8), (20, 24), (45, -8), (75, 16), (125, -8)] := by
  change add (mul [(1, 4)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, -16), (12, 6), (18, 4), (20, 24), (27, -2), (30, -4), (75, 10), (125, -8)] := by
  change add (mul [(1, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -10)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, -16), (12, 6), (18, 24), (20, 44), (27, -2), (30, -64), (50, -40), (75, 10), (125, 12)] := by
  change add (mul [(1, -10)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -9)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -16), (12, 33), (18, 6), (20, 26), (27, -11), (30, -82), (45, 36), (50, -4), (75, 1), (125, -6)] := by
  change add (mul [(1, -9)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 10)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -16), (12, 33), (18, 6), (20, 6), (27, -11), (30, -42), (45, 16), (50, 36), (75, 21), (125, -26)] := by
  change add (mul [(1, 10)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 5)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -16), (12, 28), (18, 16), (20, 16), (27, -16), (30, -32), (45, 16), (50, 16), (75, 16), (125, -16)] := by
  change add (mul [(1, 5)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -4)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 12)] := by
  change add (mul [(1, -4)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x1208a088, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x1208a088 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern151

#print axioms Pattern151.checked
#print axioms Pattern151.target_value
#print axioms Pattern151.forced

namespace Pattern152

private abbrev tbl := table 5 3 0x1048a088
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4314310, 0x3214320, 0x4214320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, 2), (20, -2), (27, -4), (45, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -1), (12, 1), (18, 3), (20, 2), (27, -1), (30, -3), (45, -1), (50, -1), (75, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -2), (20, 4), (30, 6), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, -1), (12, 1), (18, 1), (20, 4), (27, 1), (30, -1), (45, -3), (50, -5), (125, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -2), (20, -2), (30, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -1), (18, 2), (27, -1), (30, 3), (75, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, 1), (18, 4), (27, -1), (30, -7), (45, 2)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(12, -2), (30, 8), (45, -2)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 1)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, -2), (30, 8), (45, -2)] := by
  change add (mul [(1, 1)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 3)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 1), (18, 12), (27, -3), (30, -13), (45, 4)] := by
  change add (mul [(1, 3)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -3)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 4), (18, 6), (30, -22), (45, 4), (75, 6)] := by
  change add (mul [(1, -3)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 12)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 4), (18, -18), (20, -24), (30, 50), (45, 4), (50, 48), (75, 6), (125, -24)] := by
  change add (mul [(1, 12)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 17)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -17), (12, 21), (18, -1), (20, 44), (27, 17), (30, 33), (45, -47), (50, -37), (75, 6), (125, 10)] := by
  change add (mul [(1, 17)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -7)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -3), (12, 21), (18, -1), (20, 16), (27, 17), (30, -9), (45, -33), (50, -23), (75, 6), (125, 10)] := by
  change add (mul [(1, -7)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 18), (18, -10), (20, 10), (27, 20), (45, -30), (50, -20), (125, 10)] := by
  change add (mul [(1, -3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 5)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 18)] := by
  change add (mul [(1, 5)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 18, nonzeroFactors := [(0, 0), (0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((18 : Int) ≠ 0) && isZero (sub
    (mul (constant 18) (mul target (product primeKey [(0, 0), (0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x1048a088, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x1048a088 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern152

#print axioms Pattern152.checked
#print axioms Pattern152.target_value
#print axioms Pattern152.forced

namespace Pattern153

private abbrev tbl := table 5 4 0x1b0ca088
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -4), (12, 4), (18, 4), (20, 4), (27, -4), (30, -8), (45, 4), (50, 4), (75, 4), (125, -4)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 2), (20, 3), (27, -1), (28, -1), (42, 2), (45, 1), (50, -2), (63, -1), (70, -2), (75, 1), (105, -2), (125, -1), (175, 3)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (42, 4), (50, -2), (63, -2), (70, 6), (105, 2), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -3), (18, 2), (20, 1), (27, 1), (28, 1), (42, 2), (45, -1), (50, -2), (63, -3), (70, -2), (75, -1), (105, 2), (125, 1), (175, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(28, -6), (30, -2), (42, 5), (63, 1), (70, 5), (98, 1), (105, -2), (147, -1), (175, 1), (245, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -2), (28, -2), (42, 6), (70, 4), (105, 2), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(8, -4), (12, 3), (18, 2), (20, 3), (27, -1), (28, 3), (30, -4), (42, -2), (45, 1), (50, 2), (63, -1), (70, -2), (75, 1), (105, 2), (125, -1), (175, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(12, -1), (18, 2), (20, 3), (27, -1), (28, -3), (30, -1), (42, -1), (50, -1), (63, 4), (75, 1), (98, 1), (105, -3), (147, -1), (175, -1), (245, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(12, -3), (18, 1), (20, 1), (28, 3), (30, 1), (45, -1), (50, -2), (63, 1), (70, 1), (98, -1), (105, 3), (125, 1), (147, -1), (175, -4), (245, 1)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, -4)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(12, 12), (18, -4), (20, -4), (28, -12), (30, -4), (45, 4), (50, 8), (63, -4), (70, -4), (98, 4), (105, -12), (125, -4), (147, 4), (175, 16), (245, -4)] := by
  change add (mul [(1, -4)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, 4)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, 8), (18, 4), (20, 8), (27, -4), (28, -24), (30, -8), (42, -4), (45, 4), (50, 4), (63, 12), (70, -4), (75, 4), (98, 8), (105, -24), (125, -4), (175, 12)] := by
  change add (mul [(1, 4)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(8, 8), (12, 2), (20, 2), (27, -2), (28, -30), (45, 2), (63, 14), (75, 2), (98, 8), (105, -28), (125, -2), (175, 14)] := by
  change add (mul [(1, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, 8), (12, 2), (18, -4), (20, 2), (27, -2), (28, -34), (42, 12), (45, 2), (63, 14), (70, 8), (75, 2), (98, 8), (105, -24), (125, -2), (147, -4), (175, 10)] := by
  change add (mul [(1, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -4)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, 8), (12, 2), (18, -4), (20, 2), (27, -2), (28, -10), (30, 8), (42, -8), (45, 2), (63, 10), (70, -12), (75, 2), (98, 4), (105, -16), (125, -2), (175, 6), (245, 4)] := by
  change add (mul [(1, -4)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 3)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, 8), (12, -7), (18, 2), (20, 5), (27, 1), (28, -7), (30, 8), (42, -2), (45, -1), (50, -6), (63, 1), (70, -18), (75, -1), (98, 4), (105, -10), (125, 1), (175, 9), (245, 4)] := by
  change add (mul [(1, 3)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 8), (12, -7), (18, 2), (20, 5), (27, 1), (28, -11), (30, 8), (42, 6), (45, -1), (50, -10), (63, -3), (70, -6), (75, -1), (98, 4), (105, -6), (125, 1), (175, 9)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 8), (12, -4), (18, -4), (20, -4), (27, 4), (28, -8), (30, 8), (45, -4), (50, -4), (75, -4), (98, 4), (125, 4)] := by
  change add (mul [(1, -3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 4), (28, -8), (98, 4)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(0, 0), (0, 4), (0, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(0, 0), (0, 4), (0, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b0ca088, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b0ca088 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern153

#print axioms Pattern153.checked
#print axioms Pattern153.target_value
#print axioms Pattern153.forced

namespace Pattern154

private abbrev tbl := table 5 4 0x186ca088
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -1), (12, 1), (18, 3), (20, 3), (27, -1), (28, -1), (30, -2), (42, -1), (45, 1), (50, -1), (63, -2), (70, -1), (75, 1), (98, 1), (125, -1), (147, 1), (175, 2), (245, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -2), (20, 4), (42, 6), (50, -2), (63, -2), (105, 2), (147, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 2), (28, -3), (30, -2), (42, 2), (63, 1), (70, 6), (98, -3), (105, -2), (175, 1), (245, -2), (343, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, 4), (20, 2), (27, -1), (28, -2), (30, -2), (42, -5), (50, -2), (63, 2), (70, 2), (75, 1), (105, -2), (147, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(8, -1), (18, 1), (20, 3), (28, 2), (30, 2), (42, -4), (45, -1), (50, -3), (63, 1), (70, -3), (98, 2), (105, 2), (125, 1), (175, -3), (245, 3), (343, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, -1), (18, 1), (20, 3), (28, 2), (30, 2), (42, -4), (45, -1), (50, -3), (63, 1), (70, -3), (98, 2), (105, 2), (125, 1), (175, -3), (245, 3), (343, -1)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -1), (12, -1), (18, -3), (20, 1), (27, 1), (28, 4), (30, 4), (42, 1), (45, -1), (50, -1), (63, -1), (70, -5), (75, -1), (98, 2), (105, 4), (125, 1), (147, -1), (175, -3), (245, 3), (343, -1)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -1), (12, 1), (18, -3), (20, 1), (27, 1), (28, 1), (30, 2), (42, 3), (45, -1), (50, -1), (70, 1), (75, -1), (98, -1), (105, 2), (125, 1), (147, -1), (175, -2), (245, 1)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 1), (12, 1), (18, -3), (20, -3), (27, 1), (28, 1), (30, 2), (42, -3), (45, -1), (50, 1), (63, 2), (70, 1), (75, -1), (98, -1), (125, 1), (147, 1), (175, -2), (245, 1)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2), (42, -4), (147, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 4, word := 0x186ca088, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x186ca088 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern154

#print axioms Pattern154.checked
#print axioms Pattern154.target_value
#print axioms Pattern154.forced

namespace Pattern155

private abbrev tbl := table 5 4 0x1b6ca088
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310, 0x3214320, 0x4214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, 2), (27, -4), (28, -2), (30, -4), (42, 4), (45, 4), (50, 2), (63, 2), (70, 4), (75, 4), (98, -2), (105, -4), (125, -4), (175, 2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 2), (20, 1), (27, -1), (42, 1), (45, 1), (50, -2), (63, -1), (70, 1), (75, 1), (98, -1), (105, -2), (125, -1), (147, 1), (175, 3), (245, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -1), (18, 2), (20, 1), (27, 1), (42, -1), (45, -1), (50, -2), (63, -3), (70, -1), (75, -1), (98, 1), (105, 2), (125, 1), (147, 1), (175, 1), (245, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(28, -2), (30, -2), (42, 5), (63, 1), (70, 5), (98, -4), (105, -2), (147, -1), (175, 1), (245, -1), (343, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, 1), (27, -1), (28, -2), (30, -2), (42, 3), (45, 1), (50, 1), (70, 3), (75, 1), (125, -1), (147, -2), (245, -2), (343, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -1), (18, 2), (20, 1), (27, -1), (30, -1), (50, -1), (63, 4), (70, 2), (75, 1), (98, -3), (105, -3), (147, -2), (175, -1), (245, 1), (343, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -1), (18, 1), (20, 1), (30, 1), (42, -2), (45, -1), (50, -2), (63, 1), (98, 3), (105, 3), (125, 1), (147, -1), (175, -4), (245, 2), (343, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(28, -2), (42, 2), (63, -2), (70, 2), (98, 2), (105, 2), (147, 2), (175, -2), (245, 2), (343, -2)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 1)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(28, -2), (42, 2), (63, -2), (70, 2), (98, 2), (105, 2), (147, 2), (175, -2), (245, 2), (343, -2)] := by
  change add (mul [(1, 1)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 1), (18, -1), (20, -1), (28, -2), (30, -1), (42, 4), (45, 1), (50, 2), (63, -3), (70, 2), (98, -1), (105, -1), (125, -1), (147, 3), (175, 2), (343, -1)] := by
  change add (mul [(1, -1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, 1), (27, -1), (28, -2), (30, -2), (42, 4), (45, 1), (50, 1), (63, 1), (70, 4), (75, 1), (98, -4), (105, -4), (125, -1), (147, 1), (175, 1), (245, 1)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, 2), (27, -2), (28, -4), (30, -4), (42, 7), (45, 2), (50, 2), (63, 1), (70, 7), (75, 2), (98, -4), (105, -4), (125, -2), (147, -1), (175, 1), (245, -1), (343, 1)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 2), (27, -2), (28, -2), (30, -2), (42, 2), (45, 2), (50, 2), (70, 2), (75, 2), (105, -2), (125, -2)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 1), (20, -1), (27, -3), (28, -2), (30, -2), (42, 3), (45, 3), (50, 4), (63, 3), (70, 3), (75, 3), (98, -1), (105, -4), (125, -3), (147, -1), (175, -1), (245, 1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 2), (27, -4), (28, -2), (30, -2), (42, 4), (45, 4), (50, 2), (63, 2), (70, 4), (75, 4), (98, -2), (105, -6), (125, -4), (175, 2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2), (105, -2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 0), (2, 0), (0, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 0), (2, 0), (0, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b6ca088, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b6ca088 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern155

#print axioms Pattern155.checked
#print axioms Pattern155.target_value
#print axioms Pattern155.forced

namespace Pattern156

private abbrev tbl := table 5 4 0x1249a088
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x3214320, 0x4214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, 1), (28, -1), (30, -1), (42, 2), (50, -2), (63, -1), (70, 2), (75, 1), (125, 1), (175, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (30, 4), (45, -2), (50, 4), (75, 2), (125, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (30, 2), (50, 1), (70, 1), (75, -2), (105, 1), (125, 1), (175, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, -2), (30, 1), (42, 1), (50, 4), (63, -1), (75, -1), (105, 1), (125, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, 1), (28, -1), (30, -3), (42, 2), (45, 2), (50, -2), (63, -1), (70, 2), (75, -3), (105, 2), (125, 1), (175, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, 1), (28, -1), (30, -2), (42, 1), (50, 1), (70, 1), (75, 2), (125, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(20, -2), (30, 2), (45, -2), (50, 4), (75, 4), (125, -2)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, 1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(20, -2), (30, 2), (45, -2), (50, 4), (75, 4), (125, -2)] := by
  change add (mul [(1, 1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(20, -3), (28, 1), (30, 4), (42, -1), (45, -2), (50, 3), (70, -1), (75, 2)] := by
  change add (mul [(1, -1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(20, -1), (28, -1), (30, -2), (42, 3), (45, 2), (50, -1), (63, -2), (70, 3), (75, -4), (105, 4), (125, 2), (175, -2)] := by
  change add (mul [(1, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, 1), (28, -1), (30, -3), (42, 2), (45, 2), (50, -5), (63, -1), (70, 3), (75, -3), (105, 3), (125, 4), (175, -2)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 3), (28, -1), (30, -5), (42, 2), (45, 2), (50, -6), (63, -1), (70, 2), (75, -1), (105, 2), (125, 3), (175, -1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 1), (28, -1), (30, -1), (42, 2), (50, -2), (63, -1), (70, 2), (75, 1), (105, 2), (125, 1), (175, -1)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(105, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 0), (2, 0), (3, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 0), (2, 0), (3, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1249a088, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1249a088 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern156

#print axioms Pattern156.checked
#print axioms Pattern156.target_value
#print axioms Pattern156.forced

namespace Pattern157

private abbrev tbl := table 5 4 0x824b088
private def codes : List Nat := [0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -1), (12, 2), (18, -1), (20, 2), (28, 1), (30, 1), (42, -2), (45, -3), (50, -1), (63, 1), (70, -2), (75, 1), (175, 1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, -1), (27, 2), (30, 3), (42, 1), (45, -3), (63, -1), (105, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 4), (27, -2), (30, 4), (45, 2), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -2), (18, 4), (20, 1), (27, -2), (30, 3), (45, -4), (50, -1), (70, -1), (75, 1), (105, 3), (175, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (18, -1), (20, 2), (27, 2), (30, -1), (42, 1), (45, -1), (63, -1), (70, -2), (105, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(8, -1), (12, 2), (18, -1), (20, 2), (28, 1), (30, 1), (42, -2), (45, 3), (50, -1), (63, 1), (70, -2), (75, -1), (105, -2), (175, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -2), (18, 4), (27, -2), (30, 6), (50, -2)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, -1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 2), (18, -4), (27, 2), (30, -6), (50, 2)] := by
  change add (mul [(1, -1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, -2), (12, 6), (18, -6), (20, 4), (27, 2), (28, 2), (30, -4), (42, -4), (45, 6), (63, 2), (70, -4), (75, -2), (105, -4), (175, 2)] := by
  change add (mul [(1, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, -2), (12, 7), (18, -5), (20, 2), (28, 2), (30, -3), (42, -5), (45, 7), (63, 3), (70, -2), (75, -2), (105, -5), (175, 2)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -2), (12, 3), (18, 3), (20, 4), (27, -4), (28, 2), (30, 3), (42, -5), (45, -1), (50, -2), (63, 3), (70, -4), (105, 1)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -2), (12, 5), (18, -1), (20, 4), (27, -2), (28, 2), (30, -1), (42, -5), (45, -3), (50, -2), (63, 3), (70, -4), (75, 2), (105, 1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -2), (12, 4), (18, -2), (20, 4), (28, 2), (30, 2), (42, -4), (45, -6), (50, -2), (63, 2), (70, -4), (75, 2), (105, 2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(105, 2), (175, -2)] := by
  change add (mul [(1, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (3, 0), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (3, 0), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x824b088, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x824b088 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern157

#print axioms Pattern157.checked
#print axioms Pattern157.target_value
#print axioms Pattern157.forced

namespace Pattern158

private abbrev tbl := table 5 5 0x134e3088
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 2), (42, -2), (66, 2), (70, 4), (75, -2), (99, -2), (105, 2), (165, 4), (231, 2), (245, -2), (363, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, 1), (30, -2), (42, 1), (44, -1), (45, 1), (63, -1), (66, 2), (70, -2), (99, -1), (147, 1), (154, 2), (245, 1), (539, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (42, 4), (63, -2), (98, 4), (147, 2), (343, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, 1), (30, -1), (42, 1), (44, -1), (50, 1), (66, 1), (70, -3), (75, 1), (105, -1), (110, -2), (154, 1), (165, -2), (175, -1), (231, -1), (242, 1), (245, 2), (363, 1), (385, 2), (847, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(28, -2), (42, 2), (70, -1), (98, 2), (105, -1), (147, -1), (154, 1), (231, 1), (245, 1), (539, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (30, 3), (42, -2), (45, -1), (63, 1), (66, 1), (70, 4), (99, -1), (105, -1), (231, 1), (245, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(3, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(60, -4), (90, 6), (126, -4), (135, -2), (189, 2), (198, 2), (210, 8), (297, -2), (315, -2), (693, 2), (735, -4)] := by
  change add (mul [(3, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, -1), (3, 1), (7, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(56, 2), (60, -4), (84, -4), (90, 6), (126, -2), (135, -2), (140, 1), (189, 2), (196, -4), (198, 2), (210, 8), (294, 5), (297, -2), (308, -1), (315, -3), (441, -1), (490, -2), (686, 2), (693, 3), (735, -4), (1029, -1), (1078, 2), (1715, 1), (3773, -1)] := by
  change add (mul [(2, -1), (3, 1), (7, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, 1), (3, -3), (7, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(40, 1), (56, 2), (60, -8), (84, -3), (88, -1), (90, 9), (100, 1), (126, -5), (132, 4), (135, -2), (140, -3), (150, -2), (189, 2), (196, -4), (198, -1), (210, 17), (220, -2), (225, -3), (294, 4), (297, -2), (308, 1), (330, 4), (350, -2), (441, -1), (462, -5), (484, 1), (490, 3), (495, 6), (525, 2), (686, 2), (693, 6), (726, -2), (735, -9), (770, 4), (1029, -1), (1078, 1), (1089, -3), (1155, -4), (1225, 1), (1617, 1), (1694, -2), (1715, -1), (2541, 2), (2695, -2), (3773, -1), (5929, 1)] := by
  change add (mul [(2, 1), (3, -3), (7, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, 1), (5, -1), (11, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(40, 1), (60, -8), (84, 1), (88, -1), (90, 9), (100, 1), (126, -7), (132, 4), (135, -2), (140, -1), (150, -2), (189, 2), (198, -1), (210, 13), (220, -2), (225, -3), (294, 6), (297, -2), (308, 3), (315, 2), (330, 4), (350, -2), (441, -1), (462, -9), (484, 1), (490, -1), (495, 6), (525, 2), (693, 8), (726, -2), (735, -11), (770, 4), (1029, -1), (1078, -3), (1089, -3), (1155, -4), (1225, 1), (1617, -1), (1694, -2), (1715, 1), (2541, 2), (2695, -2), (3773, 1), (5929, 1)] := by
  change add (mul [(2, 1), (5, -1), (11, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, -1), (3, 2), (5, -1), (7, 1), (11, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(60, -4), (90, 4), (126, -4), (140, 2), (198, 4), (210, 6), (225, -4), (294, 6), (297, -4), (315, 4), (462, -2), (490, -4), (495, 8), (525, 2), (693, 6), (735, -10), (1089, -4), (1155, -4), (1617, -2), (1715, 2), (2541, 2)] := by
  change add (mul [(2, -1), (3, 2), (5, -1), (7, 1), (11, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(3, -2), (7, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(294, 4), (735, -4)] := by
  change add (mul [(3, -2), (7, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(1, 0), (3, 0), (3, 0), (0, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(1, 0), (3, 0), (3, 0), (0, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x134e3088, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 5 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 5 ≤ 8) x (0 : Fin 5),
    key_value (by decide : 5 ≤ 8) x (1 : Fin 5),
    key_value (by decide : 5 ≤ 8) x (2 : Fin 5),
    key_value (by decide : 5 ≤ 8) x (3 : Fin 5),
    key_value (by decide : 5 ≤ 8) x (4 : Fin 5)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 5 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 5) 0x134e3088 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern158

#print axioms Pattern158.checked
#print axioms Pattern158.target_value
#print axioms Pattern158.forced

namespace Pattern159

private abbrev tbl := table 5 3 0xa449288
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (27, -2), (30, 6), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, -4), (20, -2), (30, 7), (50, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (30, 8), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -3), (27, 2), (45, -5), (50, 1), (75, 4), (125, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (18, 4), (30, -3), (50, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (18, 4), (27, -2), (30, 2), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, 1), (27, -2), (30, -2), (45, 5), (50, 2), (75, -3)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(30, -3), (45, 4), (50, 2), (75, -5), (125, 1)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(30, -6), (45, 8), (50, 4), (75, -10), (125, 2)] := by
  change add (mul [(1, 2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -6)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(18, -6), (27, 12), (30, 6), (45, -22), (50, -8), (75, 8), (125, 2)] := by
  change add (mul [(1, -6)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -7)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 14), (18, -34), (27, 26), (30, -8), (45, -50), (50, -8), (75, 22), (125, 2)] := by
  change add (mul [(1, -7)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -7)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 21), (18, -62), (27, 26), (30, 13), (45, -50), (50, -15), (75, 22), (125, 2)] := by
  change add (mul [(1, -7)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 23), (18, -68), (27, 30), (30, 13), (45, -60), (50, -13), (75, 30)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 23), (18, -68), (20, -4), (27, 30), (30, 29), (45, -60), (50, -17), (75, 30)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -17)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 6), (20, 30), (27, 30), (30, -90), (45, -60), (75, 30)] := by
  change add (mul [(1, -17)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 15)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 6)] := by
  change add (mul [(1, 15)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0xa449288, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0xa449288 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern159

#print axioms Pattern159.checked
#print axioms Pattern159.target_value
#print axioms Pattern159.forced

end Erdos132.FiveCatalogueGram
