import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern208

private abbrev tbl := table 5 4 0x136d3488
private def codes : List Nat := [0x3214210, 0x4214210, 0x3214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, 1), (28, -2), (30, -1), (42, 1), (50, -1), (63, -1), (70, 2), (75, 1), (98, 1), (105, -1), (147, 2), (175, -1), (245, 1), (343, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (42, 2), (63, -2), (70, 2), (98, 2), (105, 2), (147, 2), (175, -2), (245, 2), (343, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, 1), (30, -2), (42, 1), (50, -1), (70, 1), (75, 2), (98, -1), (105, -2), (175, -2), (245, 2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, -1), (50, 1), (63, 1), (70, -1), (75, 1), (125, -1), (147, -2), (175, 2), (245, -2), (343, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, -2), (50, 1), (70, 2), (75, 2), (105, 1), (125, -1), (175, -1), (245, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, 2), (50, -1), (70, -2), (75, -2), (105, -1), (125, 1), (175, 1), (245, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(30, 1), (63, 1), (70, -3), (75, -1), (105, -1), (147, -2), (175, 3), (245, -1), (343, 1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 1), (30, -1), (42, 1), (50, -1), (63, 1), (70, -2), (75, 1), (98, -1), (105, -3), (147, -2), (175, 1), (245, 1), (343, 1)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 1), (28, -2), (30, -1), (42, 3), (50, -1), (63, -1), (75, 1), (98, 1), (105, -1), (175, -1), (245, 3), (343, -1)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(42, 2), (70, -2), (147, -2), (245, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(3, 0), (0, 4), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(3, 0), (0, 4), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x136d3488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x136d3488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern208

#print axioms Pattern208.checked
#print axioms Pattern208.target_value
#print axioms Pattern208.forced

namespace Pattern209

private abbrev tbl := table 5 4 0x1269b488
private def codes : List Nat := [0x4214210, 0x3214310, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (42, -2), (45, -2), (70, 4), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, 1), (42, -1), (98, -1), (105, -1), (147, 1), (175, 1), (245, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (28, 1), (30, 2), (42, -1), (50, 2), (70, -1), (75, -2), (105, 2), (175, 2), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(42, 1), (63, -1), (70, 1), (98, -1), (147, 1), (175, -1), (245, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, -2), (42, 1), (45, 2), (50, 2), (63, -1), (70, -2), (75, -2), (105, 1), (175, -2), (245, 2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, 2), (42, -1), (45, -2), (50, -2), (63, 1), (70, 2), (75, 2), (105, -1), (175, 2), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(30, 2), (45, -2), (50, -2), (70, 3), (75, 2), (98, -1), (105, -1), (147, 1), (175, 1), (245, -1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, -2), (28, 1), (30, 4), (42, -1), (45, -2), (70, 2), (98, -1), (105, 1), (147, 1), (175, 3), (245, -3)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, -2), (30, 4), (45, -2), (70, 2), (105, 2), (175, 2), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(42, 2), (70, -2), (105, -2), (175, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(3, 0), (0, 3), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(3, 0), (0, 3), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1269b488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1269b488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern209

#print axioms Pattern209.checked
#print axioms Pattern209.target_value
#print axioms Pattern209.forced

namespace Pattern210

private abbrev tbl := table 5 5 0x2269b488
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 2), (63, -2), (70, 2), (98, 2), (105, 2), (147, 2), (175, -2), (245, 2), (343, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (28, -1), (30, 2), (44, 1), (45, -1), (63, -1), (66, -2), (70, 3), (98, 1), (99, 1), (105, 3), (147, 1), (154, -2), (231, -2), (245, -2), (539, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (30, 4), (42, -2), (45, -2), (70, 4), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, -1), (28, 1), (30, 1), (42, -1), (44, 1), (50, 1), (66, -1), (75, -1), (98, -1), (110, -1), (147, 1), (165, 1), (175, 2), (231, -1), (245, -2), (385, -1), (539, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -1), (28, 1), (30, 1), (42, -1), (44, -1), (50, 2), (66, 1), (70, -2), (75, -2), (105, 2), (154, 1), (175, 2), (245, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(30, -1), (42, 1), (45, 1), (50, 1), (63, -1), (66, 1), (75, -1), (98, -1), (99, -1), (110, -1), (147, 1), (154, 1), (165, 1), (175, -2), (245, 2), (385, 1), (539, -1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, -1), (42, 1), (45, 1), (50, 2), (63, -1), (66, -1), (70, -2), (75, -2), (99, 1), (105, 2), (175, -2), (231, -1), (245, 2)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(3, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(90, 2), (126, -2), (135, -2), (150, -4), (189, 2), (198, 2), (210, 4), (225, 4), (297, -2), (315, -4), (525, 4), (693, 2), (735, -4)] := by
  change add (mul [(3, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(3, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(150, -2), (198, 4), (210, 4), (225, 2), (294, -2), (297, -4), (315, -4), (330, -2), (441, 2), (462, 2), (495, 2), (693, 2), (1155, 2), (1617, -2)] := by
  change add (mul [(3, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(40, -2), (56, 2), (60, 2), (84, -2), (88, -2), (100, 4), (132, 2), (140, -4), (150, -6), (198, 4), (210, 8), (225, 2), (294, -2), (297, -4), (308, 2), (315, -4), (330, -2), (350, 4), (441, 2), (462, 2), (490, -4), (495, 2), (693, 2), (1155, 2), (1617, -2)] := by
  change add (mul [(2, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, 1), (3, -3), (7, -3)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(40, -3), (56, 3), (60, 6), (84, -6), (88, -1), (90, -3), (100, 5), (126, 3), (132, -2), (140, -1), (150, -10), (196, -4), (198, 7), (210, 5), (220, -1), (225, 5), (294, 5), (297, -4), (308, -1), (315, -4), (330, 2), (350, 3), (441, -1), (462, 4), (490, -6), (495, -1), (525, -3), (686, 3), (693, 5), (735, 6), (770, 2), (1029, -3), (1078, 1), (1155, 2), (1225, -6), (1617, -2), (1715, 6), (2695, 3), (3773, -3)] := by
  change add (mul [(2, 1), (3, -3), (7, -3)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, -2), (3, -2), (5, 8), (7, 4), (11, -6)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(40, 1), (56, 3), (60, 2), (84, -2), (88, -1), (90, -7), (100, -11), (126, 7), (132, -2), (135, 4), (140, -17), (150, 22), (196, -4), (198, 7), (210, -11), (220, 11), (225, -11), (294, -3), (297, -4), (308, -1), (315, -20), (330, -22), (350, 35), (441, -1), (462, 16), (490, 14), (495, 11), (525, 29), (686, 3), (693, 5), (735, 26), (770, -22), (1029, -3), (1078, 1), (1155, -22), (1225, -22), (1617, -2), (1715, -2), (2695, 15), (3773, -3)] := by
  change add (mul [(2, -2), (3, -2), (5, 8), (7, 4), (11, -6)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, 1), (3, 4), (5, -11), (7, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(56, 2), (84, -6), (126, 6), (140, -2), (189, -4), (196, -2), (210, 2), (294, 2), (308, -4), (315, 4), (350, 2), (441, 4), (462, 8), (490, -2), (525, -4), (686, 2), (693, -4), (735, 4), (1029, -4), (1078, 4), (1617, 4), (2695, 4), (3773, -4)] := by
  change add (mul [(2, 1), (3, 4), (5, -11), (7, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, 1), (3, -2), (11, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(462, 4), (770, -4), (1155, -4), (1925, 4)] := by
  change add (mul [(2, 1), (3, -2), (11, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(3, 0), (4, 0), (0, 3), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(3, 0), (4, 0), (0, 3), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x2269b488, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x2269b488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern210

#print axioms Pattern210.checked
#print axioms Pattern210.target_value
#print axioms Pattern210.forced

namespace Pattern211

private abbrev tbl := table 5 4 0x122db488
private def codes : List Nat := [0x3213210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 2), (42, 4), (45, -2), (105, 6), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (30, -1), (42, -2), (50, 1), (75, 2), (105, -3), (125, -1), (147, 1), (175, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (20, -2), (30, -1), (42, -2), (50, 1), (70, 4), (105, -1), (125, -1), (147, 1), (175, 3), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, -2), (50, 2), (70, 4), (125, -2), (175, 4), (245, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, 1), (45, -2), (75, 4), (105, -1), (125, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(30, -1), (50, 2), (75, 2), (105, 1), (125, -1), (175, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(30, -1), (50, 2), (75, 2), (105, 1), (125, -1), (175, -2)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(45, -2), (50, 2), (75, 6), (125, -2), (175, -2)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, -2), (45, -2), (50, 4), (70, 4), (75, 6), (125, -4), (175, 2), (245, -2)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -1), (30, 1), (42, 2), (45, -2), (50, 3), (75, 6), (105, 1), (125, -3), (147, -1), (175, -1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -4), (30, 4), (42, 8), (45, -2), (105, 10), (147, -4), (175, -4)] := by
  change add (mul [(1, -3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(45, 2), (105, -2)] := by
  change add (mul [(1, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 0), (2, 0), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 0), (2, 0), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x122db488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x122db488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern211

#print axioms Pattern211.checked
#print axioms Pattern211.target_value
#print axioms Pattern211.forced

namespace Pattern212

private abbrev tbl := table 5 4 0x132db488
private def codes : List Nat := [0x3213210, 0x3214310, 0x4314310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 2), (42, 4), (45, -2), (105, 6), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (20, 1), (28, -1), (30, -1), (42, -2), (50, -1), (75, 2), (98, 2), (105, -3), (147, 1), (175, -2), (245, 3), (343, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (50, 2), (70, 4), (125, -2), (175, 4), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, 1), (45, -2), (50, -1), (70, 1), (75, 2), (105, 1), (245, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, -1), (50, 1), (70, 1), (75, 2), (105, 1), (125, -2), (245, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(3, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(90, -1), (150, 1), (210, 1), (225, 2), (315, 1), (375, -2), (735, -1)] := by
  change add (mul [(3, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(3, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(135, -2), (210, 2), (225, 4), (315, 2), (375, -2), (735, -2)] := by
  change add (mul [(3, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(3, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(60, 2), (135, -2), (150, -2), (210, -2), (225, 4), (315, 2), (525, -4)] := by
  change add (mul [(3, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(3, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(36, -2), (84, 2), (90, 2), (126, 4), (135, -2), (210, -2), (294, -4), (315, 8), (441, -2), (735, -6), (1029, 2)] := by
  change add (mul [(3, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(3, -1), (7, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(525, 2), (1225, -2)] := by
  change add (mul [(3, -1), (7, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (2, 0), (3, 0), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (2, 0), (3, 0), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x132db488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x132db488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern212

#print axioms Pattern212.checked
#print axioms Pattern212.target_value
#print axioms Pattern212.forced

namespace Pattern213

private abbrev tbl := table 5 4 0x136db488
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4314310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 2), (63, -2), (70, 2), (98, 2), (105, 2), (147, 2), (175, -2), (245, 2), (343, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, 1), (28, -2), (30, -2), (42, 2), (45, 1), (63, -2), (98, 2), (147, 2), (175, -2), (245, 3), (343, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, 1), (30, -1), (50, -1), (75, 1), (105, -1), (175, -1), (245, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, -2), (50, 2), (70, 4), (125, -2), (175, 4), (245, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, 1), (45, -1), (50, -1), (70, 1), (75, 1), (175, 1), (245, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(30, -2), (50, 1), (70, 2), (75, 1), (105, 2), (125, -2), (175, 1), (245, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(3, -2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(90, 4), (150, -2), (210, -4), (225, -2), (315, -4), (375, 4), (525, -2), (735, 4)] := by
  change add (mul [(3, -2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(3, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(90, 2), (135, 2), (210, -6), (225, -4), (315, -4), (375, 4), (525, -4), (735, 6)] := by
  change add (mul [(3, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, -1), (3, 3), (7, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(40, 2), (60, -6), (90, 2), (100, -2), (135, 2), (140, -6), (150, 6), (210, 6), (225, -4), (250, 2), (315, -4), (350, -2), (375, -2), (490, 6), (525, 8), (875, -2), (1225, 4), (1715, -2)] := by
  change add (mul [(2, -1), (3, 3), (7, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, -2), (3, 6), (5, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(60, 2), (90, -4), (100, 2), (135, 2), (140, -6), (150, -4), (210, 8), (225, 2), (315, -10), (490, 4), (735, 6), (875, -4), (1225, 6), (1715, -2)] := by
  change add (mul [(2, -2), (3, 6), (5, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(3, -2), (5, -2), (7, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(84, 4), (126, -4), (189, 4), (196, -4), (315, -4), (441, -8), (525, 4), (686, 4), (735, -4), (1029, 8), (1225, -4), (1715, 8), (2401, -4)] := by
  change add (mul [(3, -2), (5, -2), (7, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(3, 2), (7, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(210, 4), (490, -4), (735, -4), (1715, 4)] := by
  change add (mul [(3, 2), (7, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(2, 0), (3, 0), (0, 4), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(2, 0), (3, 0), (0, 4), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x136db488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x136db488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern213

#print axioms Pattern213.checked
#print axioms Pattern213.target_value
#print axioms Pattern213.forced

namespace Pattern214

private abbrev tbl := table 5 5 0x1b91b488
private def codes : List Nat := [0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(42, -2), (44, 1), (66, 1), (70, 2), (105, 2), (110, -3), (154, 1), (165, -1), (175, -2), (231, -1), (242, -1), (275, 2), (605, -1), (847, 1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (44, 1), (66, 1), (70, 4), (110, -3), (154, 2), (165, -1), (175, -2), (231, 2), (242, -2), (275, 2), (363, -1), (385, 4), (539, -2), (605, -3), (1331, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (70, 4), (154, 2), (175, -2), (385, 6), (539, -2), (605, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(63, -2), (66, 1), (99, 1), (105, 4), (110, -1), (154, 2), (165, -3), (175, -2), (231, 2), (242, -1), (275, 2), (363, -2), (385, 4), (539, -2), (605, -3), (1331, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(42, -2), (66, 1), (70, 2), (99, 1), (105, 2), (110, -1), (154, -1), (165, -3), (175, -2), (231, 1), (275, 2), (363, -1), (605, -1), (847, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(63, -2), (105, 4), (175, -2), (231, 2), (385, 6), (539, -2), (605, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, -1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(63, 2), (105, -4), (175, 2), (231, -2), (385, -6), (539, 2), (605, 2)] := by
  change add (mul [(1, -1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(42, 2), (63, 2), (66, -1), (70, -2), (99, -1), (105, -6), (110, 1), (154, 1), (165, 3), (175, 4), (231, -3), (275, -2), (363, 1), (385, -6), (539, 2), (605, 3), (847, -1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(42, 2), (70, -2), (105, -2), (154, 3), (175, 2), (231, -1), (242, -1), (363, -1), (385, -2), (847, -1), (1331, 1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(28, -2), (42, 2), (70, 2), (105, -2), (154, 5), (231, -1), (242, -1), (363, -1), (385, 4), (539, -2), (605, -2), (847, -1), (1331, 1)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(42, 2), (44, -1), (66, -1), (70, -2), (105, -2), (110, 3), (154, 3), (165, 1), (175, 2), (231, -3), (242, 1), (275, -2), (605, 1), (847, -1)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(154, 4), (231, -4)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(3, 0), (4, 0), (0, 2)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(3, 0), (4, 0), (0, 2)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x1b91b488, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x1b91b488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern214

#print axioms Pattern214.checked
#print axioms Pattern214.target_value
#print axioms Pattern214.forced

namespace Pattern215

private abbrev tbl := table 5 5 0x138e3488
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(42, -2), (44, -2), (66, 4), (70, 2), (99, -2), (105, 2), (154, 2), (175, -2), (231, 2), (245, -2), (385, 4), (847, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, 1), (28, -1), (30, -2), (44, -1), (45, 1), (63, -1), (66, 2), (98, 1), (99, -1), (147, 1), (154, 1), (175, -2), (231, 1), (245, 1), (385, 2), (539, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (42, 2), (63, -2), (70, 2), (98, 2), (105, 2), (147, 2), (175, -2), (245, 2), (343, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, 1), (28, -1), (30, -1), (42, 1), (44, 1), (50, -1), (66, -1), (75, 1), (105, -1), (154, 1), (175, -1), (231, -1), (242, -1), (245, 2), (363, 1), (385, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -1), (28, -1), (30, 1), (42, 1), (44, 1), (50, 1), (66, -1), (70, 1), (75, -1), (98, 1), (110, -1), (147, -1), (154, -1), (165, 1), (175, 1), (231, 1), (245, 1), (385, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (50, 2), (70, 2), (110, 2), (125, -2), (175, 2), (245, -2), (275, 2), (385, 2), (605, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, 1), (42, -1), (45, -1), (50, -1), (63, 1), (66, 1), (70, 1), (75, 1), (99, -1), (154, 1), (175, 1), (231, -1), (242, -1), (245, -2), (363, 1), (385, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(30, -1), (42, -1), (45, 1), (50, 1), (63, 1), (66, 1), (75, -1), (98, 1), (99, -1), (105, -1), (110, -1), (147, -1), (154, -1), (165, 1), (175, -1), (231, 1), (245, -1), (385, 2)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(30, -2), (50, 1), (70, 1), (75, 1), (105, 1), (110, 1), (125, -2), (165, 1), (175, -1), (245, -2), (275, 2), (385, 2), (605, -2)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(3, -2)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(90, 4), (150, -2), (210, -2), (225, -2), (315, -2), (330, -2), (375, 4), (495, -2), (525, 2), (735, 4), (825, -4), (1155, -4), (1815, 4)] := by
  change add (mul [(3, -2)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(3, 2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(90, 2), (126, -2), (135, 2), (189, 2), (198, 2), (210, -2), (225, -4), (294, 2), (297, -2), (315, -4), (330, -4), (375, 4), (441, -2), (462, -2), (693, 2), (735, 2), (825, -4), (1815, 4)] := by
  change add (mul [(3, 2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(3, -2), (5, 2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(135, 4), (150, 4), (210, -6), (225, -8), (250, -2), (294, 2), (315, -2), (330, -2), (350, 2), (375, 6), (441, -2), (462, -4), (495, -2), (525, -2), (693, 4), (726, 2), (735, 6), (770, 2), (825, -4), (875, 2), (1089, -2), (1155, -4), (1210, -2), (1225, -4), (1815, 6), (1925, 2)] := by
  change add (mul [(3, -2), (5, 2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(2, -1), (3, 3), (7, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(40, 2), (60, -6), (100, -2), (135, 4), (140, -4), (150, 10), (220, -2), (225, -8), (294, 2), (315, -2), (330, 4), (350, 2), (441, -2), (462, -4), (490, 4), (495, -2), (525, 4), (550, -2), (693, 4), (726, 2), (770, 2), (825, 2), (1089, -2), (1155, 2), (1225, -2), (1715, -2), (1925, 4), (2695, 2), (4235, -2)] := by
  change add (mul [(2, -1), (3, 3), (7, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, 1), (3, -4), (5, -1), (7, -2), (11, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(40, 1), (56, -1), (60, -1), (84, 5), (88, 1), (90, -4), (126, -4), (132, -5), (135, 4), (150, 4), (196, 3), (198, 4), (210, -7), (220, -5), (225, -4), (250, -1), (294, -5), (308, -4), (315, -2), (330, 11), (375, 1), (441, 2), (462, 4), (484, 1), (490, 2), (495, -6), (525, 2), (686, -2), (726, 1), (735, -3), (770, 4), (875, -1), (1029, 2), (1078, 3), (1089, -2), (1155, 7), (1210, -1), (1225, -5), (1617, -3), (1694, -1), (1715, -4), (1815, 1), (1925, 7), (2541, 1), (2695, 7), (4235, -4)] := by
  change add (mul [(2, 1), (3, -4), (5, -1), (7, -2), (11, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, -1), (3, 4), (5, -1), (7, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(60, 4), (90, -8), (135, 4), (140, 2), (196, 2), (210, -8), (220, -6), (294, -4), (308, -4), (315, -6), (330, 12), (441, 2), (462, 8), (484, 2), (495, -6), (686, -2), (693, -4), (726, -4), (735, 4), (770, 4), (1029, 2), (1078, 4), (1089, 2), (1155, 4), (1225, -8), (1617, -4), (1694, -2), (1715, -2), (1925, 8), (2541, 2), (2695, 6), (4235, -4)] := by
  change add (mul [(2, -1), (3, 4), (5, -1), (7, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(3, 2), (5, 2), (11, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(60, 4), (84, -4), (90, -8), (126, 4), (135, 4), (140, -2), (189, -4), (196, 2), (220, -6), (315, -6), (330, 12), (350, 4), (441, 6), (462, 4), (484, 2), (490, 4), (495, -6), (686, -2), (726, -4), (735, 12), (875, -4), (1029, -2), (1089, 2), (1225, -4), (1617, -8), (1694, -2), (1715, -6), (1925, 12), (2541, 2), (2695, 2), (3773, 4), (4235, -4)] := by
  change add (mul [(3, 2), (5, 2), (11, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(3, -4), (7, 2), (11, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(126, 4), (132, 4), (198, -8), (210, -4), (220, -4), (294, -4), (297, 4), (308, -4), (315, -4), (330, 8), (350, 4), (462, 4), (490, 4), (495, -4), (525, 8), (693, -8), (735, 8), (875, -4), (1078, 4), (1155, -8), (1225, -8), (1617, 4), (1715, -4), (1925, 8), (2541, 4), (2695, 8), (5929, -4)] := by
  change add (mul [(3, -4), (7, 2), (11, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(3, 2), (5, -2), (7, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(210, 4), (770, -4), (1155, -4), (4235, 4)] := by
  change add (mul [(3, 2), (5, -2), (7, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(2, 0), (3, 0), (0, 5), (1, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(2, 0), (3, 0), (0, 5), (1, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x138e3488, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x138e3488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern215

#print axioms Pattern215.checked
#print axioms Pattern215.target_value
#print axioms Pattern215.forced

namespace Pattern216

private abbrev tbl := table 5 6 0x13ae3488
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(42, -2), (52, -2), (66, 2), (70, 2), (78, 2), (99, -2), (105, 2), (110, -2), (130, 2), (165, 2), (175, -2), (182, 2), (195, -2), (231, 2), (245, -2), (286, 2), (338, -2), (363, -2), (385, 2), (429, 2), (455, 2), (1001, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, 1), (28, -1), (30, -2), (45, 1), (52, -1), (63, -1), (66, 1), (78, 1), (98, 1), (99, -1), (110, -1), (130, 1), (147, 1), (154, 1), (165, 1), (175, -2), (195, -1), (245, 1), (273, 1), (385, 1), (455, 1), (539, -1), (637, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (42, 2), (63, -2), (70, 2), (98, 2), (105, 2), (147, 2), (175, -2), (245, 2), (343, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, 1), (28, -1), (30, -1), (42, 1), (50, -1), (52, 1), (66, -1), (75, 1), (105, -1), (154, 2), (175, -1), (182, -1), (231, -1), (245, 2), (275, -1), (286, -1), (325, 1), (363, 1), (455, -1), (605, 1), (715, -1), (847, -1), (1001, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -1), (28, -1), (30, 1), (42, 1), (50, 1), (52, 1), (66, -1), (70, 1), (75, -1), (98, 1), (110, 1), (130, -2), (147, -1), (154, 1), (165, 1), (175, 1), (182, -2), (231, 1), (245, 1), (275, -1), (325, 1), (455, -2), (539, -1), (637, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (50, 2), (70, 2), (110, 2), (125, -2), (175, 2), (245, -2), (275, 2), (385, 2), (605, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, 1), (42, -1), (45, -1), (50, -1), (63, 1), (70, 1), (75, 1), (78, 1), (99, -1), (175, 1), (182, 1), (231, 1), (245, -2), (273, -2), (275, -1), (325, 1), (338, -1), (385, 1), (429, 1), (715, 1), (845, -1), (1001, -1), (1183, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(30, -1), (42, -1), (45, 1), (50, 1), (63, 1), (75, -1), (78, 1), (98, 1), (99, -1), (105, -1), (130, -1), (147, -1), (165, 2), (175, -1), (182, -1), (195, -1), (231, 2), (245, -1), (273, -1), (275, -1), (325, 1), (385, 2), (539, -1), (637, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(30, -2), (50, 1), (70, 1), (75, 1), (105, 1), (125, -2), (130, 1), (165, 1), (175, -1), (245, -2), (275, 1), (325, 1), (385, 1), (455, 1), (715, -2)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(3, -2)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(90, 4), (150, -2), (210, -2), (225, -2), (315, -2), (375, 4), (390, -2), (495, -2), (525, 2), (735, 4), (825, -2), (975, -2), (1155, -2), (1365, -2), (2145, 4)] := by
  change add (mul [(3, -2)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(3, 2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(90, 2), (126, -2), (135, 2), (189, 2), (210, -2), (225, -4), (234, 2), (294, 2), (297, -2), (315, -4), (375, 4), (390, -4), (441, -2), (495, 2), (546, -2), (585, -2), (693, 4), (735, 2), (819, -2), (825, -4), (1155, 2), (1365, -2), (1617, -2), (1911, 2), (2145, 4)] := by
  change add (mul [(3, 2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(3, -2), (5, 2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(135, 4), (150, 4), (210, -6), (225, -8), (250, -2), (294, 2), (315, -2), (350, 2), (375, 6), (390, -2), (441, -2), (525, -2), (546, -4), (585, -2), (693, 2), (735, 6), (819, 2), (825, -2), (875, 2), (910, 2), (975, -2), (1014, 2), (1155, 2), (1225, -4), (1287, -2), (1365, -6), (1375, -2), (1617, -2), (1625, 2), (1690, -2), (1911, 2), (1925, 2), (2145, 4), (2535, 2), (3003, 2), (3549, -2), (3575, 2), (4225, -2), (5005, -2), (5915, 2)] := by
  change add (mul [(3, -2), (5, 2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(2, -1), (3, 3), (7, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(40, 2), (60, -6), (100, -2), (135, 4), (140, -4), (150, 10), (220, -2), (225, -8), (294, 2), (315, -2), (330, 6), (350, 2), (390, -2), (441, -2), (490, 4), (525, 4), (546, -4), (550, -2), (585, -2), (693, 2), (819, 2), (825, 4), (910, 2), (975, -2), (1014, 2), (1155, 8), (1210, 2), (1225, -2), (1287, -2), (1365, -6), (1375, -2), (1617, -2), (1625, 2), (1690, -2), (1715, -2), (1815, -6), (1911, 2), (1925, 4), (2145, 4), (2535, 2), (2695, 2), (3003, 2), (3549, -2), (3575, 2), (4225, -2), (4235, -2), (5005, -2), (5915, 2)] := by
  change add (mul [(2, -1), (3, 3), (7, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, 1), (3, -4), (5, -1), (7, -2), (11, -1), (13, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(40, 1), (56, -1), (60, -1), (84, 5), (90, -4), (104, 1), (126, -4), (132, -1), (135, 4), (150, 4), (156, -4), (196, 3), (198, 4), (210, -7), (225, -4), (250, -1), (260, -5), (294, -5), (308, 2), (315, -2), (330, 3), (364, -6), (375, 1), (390, 8), (441, 2), (462, -2), (490, 2), (495, -4), (525, 2), (546, 6), (550, -5), (572, -1), (585, -2), (650, 5), (676, 2), (686, -2), (693, -2), (726, 1), (735, -3), (770, -4), (819, 2), (825, 8), (858, -2), (875, -1), (910, 8), (975, -8), (1014, 2), (1029, 2), (1078, -4), (1155, 5), (1210, 1), (1225, -5), (1274, 7), (1287, -2), (1365, 2), (1375, -1), (1430, 4), (1617, 1), (1625, 1), (1690, -6), (1694, -1), (1715, -4), (1815, -7), (1911, -4), (1925, 5), (2002, 4), (2145, 6), (2275, 2), (2366, -4), (2535, 2), (2541, -1), (2695, 2), (3003, 4), (3025, 1), (3185, 5), (3549, -2), (3575, -1), (3773, 2), (4235, -2), (4459, -2), (5915, -2), (5929, 1), (7007, -3), (8281, 2)] := by
  change add (mul [(2, 1), (3, -4), (5, -1), (7, -2), (11, -1), (13, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, -1), (3, 4), (5, -1), (7, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(60, 4), (90, -8), (135, 4), (140, 2), (196, 2), (210, -8), (260, -6), (294, -4), (315, -6), (330, 4), (364, -4), (390, 8), (441, 2), (462, 6), (495, -4), (546, 2), (550, -4), (585, -2), (650, 4), (676, 2), (686, -2), (693, -6), (735, 4), (770, -6), (819, 2), (825, 4), (858, -6), (910, 10), (975, -4), (1014, 2), (1029, 2), (1078, -2), (1089, 4), (1155, 6), (1225, -8), (1274, 6), (1287, -2), (1365, -2), (1430, 6), (1690, -6), (1715, -2), (1815, -4), (1911, -4), (1925, 4), (2002, 2), (2145, 2), (2275, 4), (2366, -4), (2535, 2), (2541, -4), (2695, 2), (3003, 8), (3185, 4), (3549, -2), (3773, 2), (4459, -2), (5005, -2), (5915, -2), (7007, -2), (8281, 2)] := by
  change add (mul [(2, -1), (3, 4), (5, -1), (7, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(3, 2), (5, 2), (13, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(60, 4), (84, -4), (90, -8), (126, 4), (135, 4), (140, -2), (189, -4), (196, 2), (260, -6), (315, -6), (330, 4), (350, 4), (390, 8), (441, 6), (462, 6), (490, 4), (495, -4), (546, -2), (550, -4), (585, -2), (650, 4), (676, 2), (686, -2), (693, -6), (735, 12), (770, -6), (819, 6), (825, 4), (858, -6), (875, -4), (910, 6), (975, -4), (1014, 2), (1029, -2), (1078, -2), (1089, 4), (1155, 6), (1225, -4), (1274, 2), (1287, -2), (1365, -6), (1430, 6), (1690, -6), (1715, -6), (1815, -4), (1911, -8), (1925, 4), (2002, 2), (2145, 2), (2275, 8), (2366, -4), (2535, 2), (2541, -4), (2695, 2), (3003, 8), (3549, -2), (3773, 2), (4459, 2), (5005, -2), (5915, -2), (7007, -2), (8281, 2)] := by
  change add (mul [(3, 2), (5, 2), (13, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(3, -4), (7, 2), (13, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(126, 4), (156, 4), (198, -4), (210, -4), (234, -4), (260, -4), (294, -4), (297, 4), (315, -4), (330, 8), (350, 4), (364, -4), (462, 4), (490, 4), (495, -8), (525, 8), (550, -4), (585, 4), (650, 4), (693, -8), (735, 8), (770, -8), (825, 4), (858, -4), (875, -4), (910, 8), (975, -4), (1014, 4), (1089, 4), (1155, 4), (1225, -8), (1274, 4), (1287, -4), (1365, -12), (1430, 4), (1617, 4), (1690, -4), (1715, -4), (1815, -4), (1925, 4), (2002, 4), (2145, 4), (2275, 4), (2366, -4), (2541, -4), (2695, 4), (3003, 8), (3185, 4), (7007, -4)] := by
  change add (mul [(3, -4), (7, 2), (13, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(3, 2), (5, -2), (7, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(210, 4), (770, -4), (1365, -4), (5005, 4)] := by
  change add (mul [(3, 2), (5, -2), (7, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(2, 0), (3, 0), (0, 6), (1, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(2, 0), (3, 0), (0, 6), (1, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 6, word := 0x13ae3488, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 6 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 6 ≤ 8) x (0 : Fin 6),
    key_value (by decide : 6 ≤ 8) x (1 : Fin 6),
    key_value (by decide : 6 ≤ 8) x (2 : Fin 6),
    key_value (by decide : 6 ≤ 8) x (3 : Fin 6),
    key_value (by decide : 6 ≤ 8) x (4 : Fin 6),
    key_value (by decide : 6 ≤ 8) x (5 : Fin 6)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 6 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 6) 0x13ae3488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern216

#print axioms Pattern216.checked
#print axioms Pattern216.target_value
#print axioms Pattern216.forced

namespace Pattern217

private abbrev tbl := table 5 5 0x1b700688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2), (105, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -1), (30, 1), (42, 1), (63, 1), (99, -1), (105, -1), (147, -1), (165, 1), (231, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (42, 4), (66, 4), (99, -2), (147, -2), (231, 4), (363, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, -1), (50, 1), (70, -1), (105, 1), (165, -1), (175, -1), (245, 1), (275, 1), (385, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (20, -1), (28, 1), (42, 2), (66, 2), (70, 2), (98, -2), (110, 2), (147, -1), (154, -2), (165, -2), (231, 2), (245, -1), (343, 1), (363, -1), (385, 2), (539, -2), (605, -1), (847, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (70, 4), (110, 4), (245, -2), (275, -2), (385, 4), (605, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, -1), (30, 2), (42, 2), (50, -1), (63, -1), (70, 2), (98, -1), (99, 1), (147, 2), (165, -2), (175, -1), (231, -2), (245, 2), (275, 1), (343, -1), (385, -2), (539, 1)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(7, 2), (11, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(126, -2), (198, 2), (210, 4), (294, 4), (330, -4), (350, -2), (441, -2), (462, -4), (490, 4), (550, 2), (686, -2), (693, 4), (770, -4), (1029, 4), (1078, 2), (1089, -2), (1155, -4), (1225, -2), (1617, -8), (1715, 4), (1815, 4), (1925, 4), (2401, -2), (2541, 4), (2695, -8), (3025, -2), (3773, 4), (4235, 4), (5929, -2)] := by
  change add (mul [(7, 2), (11, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(3, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(60, -4), (126, -2), (198, 2), (210, 12), (294, 4), (330, 4), (350, -2), (441, -2), (462, -4), (490, 4), (550, 2), (686, -2), (693, 4), (735, -4), (770, -4), (825, -4), (1029, 4), (1078, 2), (1089, -2), (1155, 4), (1225, -2), (1617, -8), (1715, 4), (1925, 4), (2401, -2), (2541, 4), (2695, -8), (3025, -2), (3773, 4), (4235, 4), (5929, -2)] := by
  change add (mul [(3, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(3, -2), (5, -2), (7, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(36, 2), (84, -4), (100, 2), (126, -6), (140, -4), (196, 2), (198, -2), (210, 4), (294, 12), (330, -4), (350, -6), (462, 4), (490, 12), (495, 4), (550, -2), (686, -6), (770, 4), (1078, -2), (1155, -8), (1815, 4)] := by
  change add (mul [(3, -2), (5, -2), (7, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(3, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(36, 2), (84, -4), (90, 1), (100, 2), (126, -6), (140, -4), (150, -1), (196, 2), (198, -2), (210, 5), (294, 12), (315, -1), (330, -4), (350, -6), (462, 4), (490, 12), (495, 5), (525, 1), (550, -2), (686, -6), (735, -1), (770, 4), (825, -1), (1078, -2), (1155, -7), (1815, 4)] := by
  change add (mul [(3, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(5, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(36, 2), (60, -4), (84, -4), (90, 1), (100, 2), (126, -6), (140, -4), (150, -1), (196, 2), (198, -2), (210, 13), (294, 12), (315, -1), (330, 4), (350, -6), (462, 4), (490, 12), (495, 1), (525, 1), (550, -2), (686, -6), (735, -5), (770, 4), (825, -1), (1078, -2), (1155, 1)] := by
  change add (mul [(5, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(5, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(36, 2), (60, -4), (84, -4), (100, 2), (126, -6), (140, -4), (196, 2), (198, -2), (210, 14), (294, 12), (330, 4), (350, -6), (462, 4), (490, 12), (550, -2), (686, -6), (735, -6), (770, 4), (1078, -2), (1155, 2)] := by
  change add (mul [(5, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, 1), (7, -3), (11, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(1155, 4)] := by
  change add (mul [(2, 1), (7, -3), (11, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(1, 0), (2, 0), (3, 0), (4, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(1, 0), (2, 0), (3, 0), (4, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x1b700688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x1b700688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern217

#print axioms Pattern217.checked
#print axioms Pattern217.target_value
#print axioms Pattern217.forced

namespace Pattern218

private abbrev tbl := table 5 5 0x1b718688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 2), (42, 6), (50, -2), (63, -2), (70, 4), (98, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (30, 1), (42, 1), (66, 2), (99, -1), (105, -1), (147, 1), (165, 1), (231, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (42, 4), (66, 4), (99, -2), (147, -2), (231, 4), (363, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, -1), (28, 1), (42, -2), (50, 1), (66, 1), (70, -1), (110, 1), (147, 2), (154, -1), (165, -1), (175, -1), (231, -1), (245, 2), (275, 1), (343, -1), (385, -2), (539, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -1), (28, 1), (66, 1), (70, 2), (98, -2), (110, 2), (154, -2), (165, -2), (231, 3), (245, -1), (343, 1), (363, -1), (385, 2), (539, -2), (605, -1), (847, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(28, -2), (98, 4), (110, 2), (275, -2), (343, -2), (385, 6), (605, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, 1), (42, 1), (50, -1), (63, -2), (70, 2), (98, -1), (99, 1), (105, 1), (147, 3), (165, -2), (175, -1), (231, -2), (245, 2), (275, 1), (343, -1), (385, -2), (539, 1)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(5, -2), (11, 2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(150, -2), (210, -2), (250, 2), (315, 4), (330, 2), (350, -4), (462, 2), (490, 2), (495, -2), (525, -2), (550, -2), (693, -4), (735, -6), (770, 4), (825, 4), (875, 2), (1078, -2), (1089, 2), (1155, 6), (1225, -4), (1375, -2), (1617, 6), (1715, 2), (1815, -4), (1925, 2), (2541, -4), (2695, 2), (3025, 2), (3773, -2), (4235, -4), (5929, 2)] := by
  change add (mul [(5, -2), (11, 2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(3, -2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(84, 4), (150, -2), (210, -2), (250, 2), (294, -8), (315, 4), (330, -2), (350, -4), (462, 2), (490, 2), (495, -2), (525, -2), (550, -2), (693, -4), (735, -6), (770, 4), (825, 8), (875, 2), (1029, 4), (1078, -2), (1089, 2), (1155, -6), (1225, -4), (1375, -2), (1617, 6), (1715, 2), (1925, 2), (2541, -4), (2695, 2), (3025, 2), (3773, -2), (4235, -4), (5929, 2)] := by
  change add (mul [(3, -2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(3, 1), (5, 2), (7, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(60, -1), (84, 5), (100, -2), (140, 4), (150, -2), (196, -2), (198, 1), (250, 2), (294, -10), (315, 4), (330, 2), (462, -2), (490, -6), (495, -4), (525, -2), (550, 2), (686, 4), (693, -1), (735, -7), (770, -4), (825, 4), (875, 2), (1029, 5), (1078, 2), (1089, 1), (1155, 6), (1225, -6), (1375, -2), (1617, -2), (1715, 6), (1815, -3), (1925, 6), (2401, -2), (2541, -1), (2695, -6), (3773, 2)] := by
  change add (mul [(3, 1), (5, 2), (7, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(3, 2), (5, 2), (7, -2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(60, -3), (84, 7), (100, -4), (126, -4), (140, 8), (196, -4), (198, 3), (210, -6), (250, 4), (294, -6), (315, 4), (330, 6), (350, -4), (441, 4), (462, -6), (490, -4), (495, -6), (525, -4), (550, 4), (686, 4), (693, -3), (735, 1), (770, -8), (825, 4), (1029, -1), (1078, 4), (1089, 1), (1155, 2), (1617, 2), (1815, -3), (2541, -1)] := by
  change add (mul [(3, 2), (5, 2), (7, -2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, 1), (5, -1), (7, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(24, -2), (60, -1), (84, 13), (100, -4), (126, -4), (132, 4), (140, 8), (196, -4), (198, 1), (210, -10), (250, 4), (294, -12), (315, 4), (330, 2), (350, -4), (441, 4), (462, -6), (490, -4), (495, -4), (525, -4), (550, 4), (686, 4), (693, -1), (726, -2), (735, 3), (770, -8), (825, 4), (1029, 1), (1078, 4), (1089, 1), (1155, -2), (1617, -2), (1815, -1), (2541, 1)] := by
  change add (mul [(2, 1), (5, -1), (7, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, 1), (5, -4), (7, -1), (11, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(24, -4), (60, 8), (84, 16), (100, -4), (126, -4), (132, 4), (140, 8), (150, -4), (196, -4), (210, -16), (250, 4), (294, -12), (315, 4), (330, -4), (350, -4), (441, 4), (462, -8), (490, -4), (550, 4), (686, 4), (770, -8), (1078, 4)] := by
  change add (mul [(2, 1), (5, -4), (7, -1), (11, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, -2), (5, 2), (7, 2), (11, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(462, 4), (693, -4)] := by
  change add (mul [(2, -2), (5, 2), (7, 2), (11, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(1, 0), (3, 0), (4, 0), (0, 2)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(1, 0), (3, 0), (4, 0), (0, 2)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x1b718688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x1b718688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern218

#print axioms Pattern218.checked
#print axioms Pattern218.target_value
#print axioms Pattern218.forced

namespace Pattern219

private abbrev tbl := table 5 4 0xa649688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x3214320, 0x4214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(27, -2), (28, -2), (42, 6), (45, 4), (70, 2), (75, -2), (98, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, -4), (20, -1), (27, -2), (28, -1), (30, 3), (42, 3), (45, 2), (50, 1), (63, 2), (70, -2), (98, 1), (105, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (27, -2), (30, 6), (50, -2), (63, 4), (70, 2), (147, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -3), (20, -1), (28, 1), (30, 1), (45, -3), (50, 2), (63, 3), (70, -1), (75, 4), (98, -1), (105, -3), (125, -1), (147, -1), (245, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (18, 3), (20, -1), (28, 1), (42, -1), (45, -3), (50, 1), (63, 3), (70, 1), (75, 1), (98, -2), (105, 3), (147, -4), (175, -1), (343, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, 1), (27, -2), (30, -2), (42, 2), (45, 3), (50, 1), (63, -1), (70, 2), (98, -3), (105, -4), (125, -1), (147, 4), (175, 1), (245, 1), (343, -1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, -1), (27, 2), (30, -2), (42, 2), (45, 1), (50, 3), (63, -3), (70, -2), (75, -4), (98, -1), (105, 4), (125, 1), (175, -1), (245, -1), (343, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, -3), (27, 2), (30, 2), (42, 2), (45, -1), (50, 1), (63, -1), (70, -2), (98, 1), (125, -1), (175, 1), (245, 1), (343, -1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(27, -4), (45, 4), (63, 4), (75, 4), (105, -8), (125, -4), (147, 4), (175, 4), (245, 4), (343, -4)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, 1)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(27, -4), (45, 4), (63, 4), (75, 4), (105, -8), (125, -4), (147, 4), (175, 4), (245, 4), (343, -4)] := by
  change add (mul [(1, 1)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(18, 6), (27, -8), (30, -4), (42, -4), (45, 6), (50, -2), (63, 6), (70, 4), (75, 4), (98, -2), (105, -8), (125, -2), (147, 4), (175, 2), (245, 2), (343, -2)] := by
  change add (mul [(1, -2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 3)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(18, 3), (27, -2), (30, -10), (42, 2), (45, 9), (50, 7), (63, -3), (70, -2), (75, -8), (98, -5), (105, 4), (125, 1), (147, 4), (175, -1), (245, -1), (343, 1)] := by
  change add (mul [(1, 3)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -3)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(27, 4), (30, -4), (42, -4), (50, 4), (70, -8), (75, -8), (98, 4), (105, 16), (125, 4), (147, -8), (175, -4), (245, -4), (343, 4)] := by
  change add (mul [(1, -3)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -4)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 4), (18, -12), (20, 4), (27, 4), (28, -4), (30, -4), (45, 12), (63, -12), (70, -12), (75, -12), (98, 12), (105, 4), (125, 4), (147, 8), (245, -4)] := by
  change add (mul [(1, -4)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 4)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 8), (18, -24), (27, 4), (50, 8), (70, -16), (75, 4), (98, 8), (105, -8), (147, 4)] := by
  change add (mul [(1, 4)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 8), (18, -24), (20, -4), (30, 12), (50, 4), (63, 8), (70, -12), (75, 4), (98, 8), (105, -8)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -4)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 4), (18, -8), (27, 8), (28, 4), (42, -12), (45, -8), (70, -4), (75, 4), (98, 4)] := by
  change add (mul [(1, -4)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 4), (18, -8), (27, 4)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(1, 0), (0, 2), (0, 2)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(1, 0), (0, 2), (0, 2)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0xa649688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0xa649688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern219

#print axioms Pattern219.checked
#print axioms Pattern219.target_value
#print axioms Pattern219.forced

namespace Pattern220

private abbrev tbl := table 5 4 0x12691688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (28, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (28, -1), (30, 1), (42, 3), (50, 1), (70, -2), (98, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (20, -2), (30, 6), (42, 2), (75, -2), (105, 4), (147, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(28, 1), (30, -3), (42, 1), (50, 3), (70, -2), (98, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -2), (28, 1), (30, 1), (42, 1), (50, 3), (70, -1), (75, -1), (98, -2), (105, 2), (125, -1), (147, -1), (175, 3), (245, -3), (343, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (50, 4), (70, 2), (125, -2), (175, 4), (245, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(2, 4)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(40, -8), (100, 16), (140, 8), (250, -8), (350, 16), (490, -8)] := by
  change add (mul [(2, 4)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, -8)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(40, 8), (56, -8), (60, -8), (84, -8), (100, -8), (140, 16), (150, 8), (196, 16), (210, -16), (294, 8), (350, -8), (490, 16), (686, -8)] := by
  change add (mul [(2, -8)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, 7)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(40, 8), (56, -1), (60, -29), (84, -1), (100, 13), (140, 2), (150, 8), (196, 9), (210, -16), (294, 8), (350, -8), (490, 16), (686, -8)] := by
  change add (mul [(2, 7)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, 4)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(36, -8), (56, -1), (60, -5), (84, 7), (100, 13), (140, 2), (196, 9), (350, -8), (490, 16), (686, -8)] := by
  change add (mul [(2, 4)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, -7), (3, 2), (5, -2), (7, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(36, 6), (54, -4), (56, 6), (60, -12), (84, -16), (90, 6), (100, 6), (126, 2), (140, 18), (210, -8), (250, -2), (294, 8), (350, -2), (490, 10), (686, -6)] := by
  change add (mul [(2, -7), (3, 2), (5, -2), (7, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, 3), (3, -2), (5, -1), (7, -3)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(140, 32), (210, -32)] := by
  change add (mul [(2, 3), (3, -2), (5, -1), (7, -3)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 32, nonzeroFactors := [(0, 0), (2, 0), (3, 0), (0, 2)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((32 : Int) ≠ 0) && isZero (sub
    (mul (constant 32) (mul target (product primeKey [(0, 0), (2, 0), (3, 0), (0, 2)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x12691688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x12691688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern220

#print axioms Pattern220.checked
#print axioms Pattern220.target_value
#print axioms Pattern220.forced

namespace Pattern221

private abbrev tbl := table 5 4 0xd1688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -4), (12, 4), (18, -2), (20, 4), (30, 4), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -3), (18, -2), (20, 2), (28, 2), (30, 2), (42, 2), (70, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -4), (12, 4), (18, -2), (28, 4), (42, 4), (98, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, 3), (12, -2), (28, -2), (30, -2), (42, 2), (50, 2), (70, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(8, -3), (12, 2), (20, 2), (30, -2), (42, 2), (70, 2), (98, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(8, -4), (20, 4), (28, 4), (50, -2), (70, 4), (98, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, -4), (20, 4), (28, 4), (50, -2), (70, 4), (98, -2)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, 2), (12, -4), (28, 4), (30, 4), (42, -4), (50, -2), (98, 2)] := by
  change add (mul [(1, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, 8), (12, -8), (50, 2), (70, -4), (98, 2)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 4), (12, -4), (18, -2), (28, 4), (42, 4), (50, 2), (70, -4)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 10), (12, -4), (18, 2), (20, -4), (30, -4), (50, 2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 6)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 4, word := 0xd1688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0xd1688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern221

#print axioms Pattern221.checked
#print axioms Pattern221.target_value
#print axioms Pattern221.forced

namespace Pattern222

private abbrev tbl := table 5 4 0x1a2d1688
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 8), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (20, -1), (28, 1), (30, 2), (50, 2), (70, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (20, -1), (28, 1), (30, -4), (50, 6), (70, -4)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (20, -1), (28, -1), (30, -2), (50, 2), (70, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(28, -2), (50, -2), (70, 8)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(28, -2), (50, -2), (70, 8)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -2), (20, 2), (30, 4), (50, -6), (70, 4)] := by
  change add (mul [(1, -2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(28, 2), (30, -4), (50, 6), (70, -4)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 2), (20, 2), (30, -8), (50, 2)] := by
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
  { palette := 4, word := 0x1a2d1688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a2d1688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern222

#print axioms Pattern222.checked
#print axioms Pattern222.target_value
#print axioms Pattern222.forced

namespace Pattern223

private abbrev tbl := table 5 4 0x1b4d1688
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (20, -2), (30, 8)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (20, -1), (30, 4)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 4), (20, 2), (30, -8)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(18, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 4, word := 0x1b4d1688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b4d1688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern223

#print axioms Pattern223.checked
#print axioms Pattern223.target_value
#print axioms Pattern223.forced

end Erdos132.FiveCatalogueGram
