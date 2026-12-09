import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern128

private abbrev tbl := table 5 3 0x944a448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (27, -2), (30, 6), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, 2), (20, -1), (27, -2), (30, -3), (45, 4), (50, 3), (75, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 4), (27, -2), (50, 2), (75, 6), (125, -4)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, 2), (20, 1), (27, -2), (30, -4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (18, 4), (20, 1), (27, -2), (30, -1), (45, 4), (50, -1), (75, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (18, 4), (27, -2), (30, 2), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(45, 4), (50, -1), (75, -8), (125, 4)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, -16)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(45, -64), (50, 16), (75, 128), (125, -64)] := by
  change add (mul [(1, -16)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 17)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, -34), (18, 68), (27, -34), (30, 34), (45, 4), (50, 16), (75, 94), (125, -64)] := by
  change add (mul [(1, 17)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -4)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -26), (18, 52), (20, -4), (27, -26), (30, 38), (45, -12), (50, 20), (75, 102), (125, -64)] := by
  change add (mul [(1, -4)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -26), (18, 56), (20, -2), (27, -30), (30, 30), (45, -4), (50, 20), (75, 98), (125, -64)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -16)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 6), (18, -8), (20, -2), (27, 2), (30, 30), (45, -4), (50, -12), (75, 2)] := by
  change add (mul [(1, -16)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 4)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 6), (20, -6), (27, -6), (30, 18), (45, 12), (75, -6)] := by
  change add (mul [(1, 4)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -3)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 6)] := by
  change add (mul [(1, -3)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x944a448, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x944a448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern128

#print axioms Pattern128.checked
#print axioms Pattern128.target_value
#print axioms Pattern128.forced

namespace Pattern129

private abbrev tbl := table 5 4 0x964a448
private def codes : List Nat := [0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, 2), (27, -2), (28, -1), (30, -3), (45, 3), (50, 1), (63, 1), (70, 2), (105, -2), (125, -1), (175, 1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 4), (27, -2), (50, 2), (75, 6), (125, -4)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, 2), (27, -2), (28, 1), (30, -3), (42, -1), (45, 4), (50, 1), (70, -1), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -2), (18, 4), (27, -2), (28, 1), (30, 1), (42, -2), (45, 3), (50, 1), (63, 1), (70, -2), (105, -2), (125, -1), (175, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (18, 4), (27, -2), (30, 2), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(45, 4), (70, -1), (75, -5), (105, -3), (125, 1), (175, 3)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(3, 32)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(135, 128), (210, -32), (225, -160), (315, -96), (375, 32), (525, 96)] := by
  change add (mul [(3, 32)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, 4), (3, -4)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(24, -8), (36, 24), (54, -24), (60, 8), (81, 8), (90, 8), (135, 112), (150, -8), (210, -32), (225, -152), (315, -96), (375, 32), (525, 96)] := by
  change add (mul [(2, 4), (3, -4)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, -7), (3, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(24, 6), (36, -2), (54, -14), (56, -7), (60, 1), (81, 10), (84, 13), (90, -14), (100, -7), (126, -5), (135, 109), (140, 14), (150, -9), (189, -1), (210, -16), (225, -152), (250, 7), (315, -94), (350, -7), (375, 33), (525, 95)] := by
  change add (mul [(2, -7), (3, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, 4), (3, -4)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(24, 6), (36, 6), (54, -30), (56, -3), (60, -11), (81, 18), (84, 5), (90, 14), (100, -3), (126, -1), (135, 93), (140, 10), (150, -21), (189, -1), (210, -12), (225, -144), (250, 7), (315, -94), (350, -7), (375, 33), (525, 95)] := by
  change add (mul [(2, 4), (3, -4)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, 3), (3, 6), (5, -1), (7, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(36, 6), (54, -12), (56, -3), (60, -9), (81, 6), (84, 3), (90, 10), (100, 3), (126, 3), (135, 95), (140, 10), (150, 9), (189, -3), (210, -12), (225, -108), (250, -7), (315, -94), (350, -5), (375, 3), (525, 101), (625, 4), (875, -4)] := by
  change add (mul [(2, 3), (3, 6), (5, -1), (7, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, -3), (3, 3), (5, 4)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(135, 96), (225, -96), (315, -96), (525, 96)] := by
  change add (mul [(2, -3), (3, 3), (5, 4)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 96, nonzeroFactors := [(1, 0), (2, 0), (1, 3), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((96 : Int) ≠ 0) && isZero (sub
    (mul (constant 96) (mul target (product primeKey [(1, 0), (2, 0), (1, 3), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x964a448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x964a448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern129

#print axioms Pattern129.checked
#print axioms Pattern129.target_value
#print axioms Pattern129.forced

namespace Pattern130

private abbrev tbl := table 5 3 0x52448
private def codes : List Nat := [0x3213210, 0x4214210, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -4), (12, 4), (18, -2), (20, 4), (30, 4), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -4), (12, 4), (18, 4), (20, 4), (27, -4), (30, -8), (45, 4), (50, 4), (75, 4), (125, -4)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -3), (12, 2), (18, 5), (20, 2), (27, -4), (30, -10), (45, 4), (50, 5), (75, 4), (125, -4)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 6), (12, -4), (18, -10), (20, -4), (27, 8), (30, 20), (45, -8), (50, -10), (75, -8), (125, 8)] := by
  change add (mul [(1, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 4), (50, -2)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (0, 0), (0, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (0, 0), (0, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x52448, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x52448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern130

#print axioms Pattern130.checked
#print axioms Pattern130.target_value
#print axioms Pattern130.forced

namespace Pattern131

private abbrev tbl := table 5 3 0x12252448
private def codes : List Nat := [0x3213210, 0x4214210, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 2), (27, -2), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, 2), (20, -2), (27, -4), (45, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (20, -2), (27, -3), (30, -2), (45, 4), (50, 4), (75, 1), (125, -2)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -2), (20, 4), (27, 6), (30, 4), (45, -8), (50, -8), (75, -2), (125, 4)] := by
  change add (mul [(1, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -2), (18, 4), (27, -2), (30, 4), (45, 4), (75, -2)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(18, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12252448, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12252448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern131

#print axioms Pattern131.checked
#print axioms Pattern131.target_value
#print axioms Pattern131.forced

namespace Pattern132

private abbrev tbl := table 5 3 0x12452448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (45, -2), (50, 2), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (30, 2), (45, 1), (75, -2), (125, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, 2), (20, -2), (27, -4), (45, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, 2), (20, -1), (27, -4), (30, -2), (45, 7), (50, 2), (75, -2), (125, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, 2), (45, -6), (50, -1), (75, 7), (125, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(30, 1), (45, -1), (50, -2), (75, -1), (125, 2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, -20)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(30, -20), (45, 20), (50, 40), (75, 20), (125, -40)] := by
  change add (mul [(1, -20)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 12)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, 4), (45, -52), (50, 28), (75, 104), (125, -52)] := by
  change add (mul [(1, 12)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 2), (20, -1), (27, -4), (30, 2), (45, -45), (50, 30), (75, 102), (125, -53)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 1), (30, 2), (45, -51), (50, 26), (75, 102), (125, -51)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 25)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, -24), (30, 52), (45, -26), (50, 26), (75, 52), (125, -26)] := by
  change add (mul [(1, 25)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -13)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 2)] := by
  change add (mul [(1, -13)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12452448, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12452448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern132

#print axioms Pattern132.checked
#print axioms Pattern132.target_value
#print axioms Pattern132.forced

namespace Pattern133

private abbrev tbl := table 5 4 0x12652448
private def codes : List Nat := [0x3213210, 0x4214210, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (63, -2), (70, 4), (98, -2), (105, 4), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, 2), (20, -2), (27, -4), (45, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, 2), (20, -2), (27, -4), (28, 1), (42, -2), (45, 6), (50, 4), (63, 1), (70, -2), (105, -2), (125, -2), (175, 1)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, -4), (20, 4), (27, 8), (28, -2), (42, 4), (45, -12), (50, -8), (63, -2), (70, 4), (105, 4), (125, 4), (175, -2)] := by
  change add (mul [(1, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, -2), (42, 4), (63, -2), (70, 4), (105, 4), (175, -2)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(98, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (3, 0), (3, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (3, 0), (3, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x12652448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x12652448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern133

#print axioms Pattern133.checked
#print axioms Pattern133.target_value
#print axioms Pattern133.forced

namespace Pattern134

private abbrev tbl := table 5 4 0x1b652448
private def codes : List Nat := [0x3213210, 0x4214210, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (63, -2), (70, 4), (98, -2), (105, 4), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, 2), (27, -4), (28, -2), (30, -4), (42, 4), (45, 4), (50, 2), (63, 2), (70, 4), (75, 4), (98, -2), (105, -4), (125, -4), (175, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, 2), (27, -4), (28, -1), (30, -4), (42, 2), (45, 4), (50, 2), (63, 3), (70, 2), (75, 4), (98, -2), (105, -6), (125, -4), (175, 3)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, -4), (27, 8), (28, 2), (30, 8), (42, -4), (45, -8), (50, -4), (63, -6), (70, -4), (75, -8), (98, 4), (105, 12), (125, 8), (175, -6)] := by
  change add (mul [(1, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, -2), (42, 4), (63, -2), (70, 4), (105, 4), (175, -2)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(98, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (3, 0), (3, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (3, 0), (3, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b652448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b652448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern134

#print axioms Pattern134.checked
#print axioms Pattern134.target_value
#print axioms Pattern134.forced

namespace Pattern135

private abbrev tbl := table 5 3 0x9492448
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -1), (30, -1), (50, 3)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (30, 6), (45, -2), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (20, 1), (30, 6), (45, -2), (50, -4), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, 4), (50, -3), (75, -2), (125, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(50, -1), (75, -2), (125, 2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(50, -2), (75, -4), (125, 4)] := by
  change add (mul [(1, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(30, -8), (50, 4)] := by
  change add (mul [(1, -2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -5)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 10), (20, -5), (30, -38), (45, 10), (50, 24), (75, -20), (125, 10)] := by
  change add (mul [(1, -5)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 5)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, -5), (30, -8), (50, 24)] := by
  change add (mul [(1, 5)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -8)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 3)] := by
  change add (mul [(1, -8)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 3, nonzeroFactors := [(0, 0), (0, 0), (2, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((3 : Int) ≠ 0) && isZero (sub
    (mul (constant 3) (mul target (product primeKey [(0, 0), (0, 0), (2, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x9492448, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x9492448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern135

#print axioms Pattern135.checked
#print axioms Pattern135.target_value
#print axioms Pattern135.forced

namespace Pattern136

private abbrev tbl := table 5 3 0x11492448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (45, -2), (50, 2), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 2), (27, -1), (30, -1), (45, 3), (50, 1), (75, -3), (125, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (30, 6), (45, -2), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (18, 2), (20, 2), (27, -1), (30, -1), (45, 3), (50, -3), (75, -3), (125, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (18, 1), (30, 2), (45, -2), (50, -1), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (30, 2), (45, -2), (50, 4), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, 3), (45, -1), (50, -2), (125, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, 2), (30, -3), (45, -1), (125, 1)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(18, 4), (30, -6), (45, -2), (125, 2)] := by
  change add (mul [(1, 2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(18, 4), (30, -12), (50, 4)] := by
  change add (mul [(1, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, 4), (20, 2), (30, -14), (45, 2), (75, -4), (125, 2)] := by
  change add (mul [(1, -1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -4)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 4), (20, 2), (30, -22), (45, 10), (50, 4), (75, -20), (125, 10)] := by
  change add (mul [(1, -4)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 3)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 1), (18, 6), (20, 8), (27, -3), (30, -25), (45, 19), (50, -5), (75, -29), (125, 13)] := by
  change add (mul [(1, 3)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -1), (18, 6), (20, 8), (27, -3), (30, -19), (45, 17), (50, -5), (75, -25), (125, 11)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 2), (20, 8), (30, -16), (45, 8), (50, -8), (75, -16), (125, 8)] := by
  change add (mul [(1, -3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 4)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2)] := by
  change add (mul [(1, 4)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x11492448, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x11492448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern136

#print axioms Pattern136.checked
#print axioms Pattern136.target_value
#print axioms Pattern136.forced

namespace Pattern137

private abbrev tbl := table 5 4 0x13692448
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (63, -2), (70, 4), (98, -2), (105, 4), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, 1), (28, -2), (30, -2), (42, 3), (45, 1), (50, -2), (63, -1), (70, 5), (75, -2), (98, -2), (105, 2), (125, 1), (175, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, 1), (30, -2), (42, 1), (45, 1), (50, -2), (63, -1), (70, 1), (75, -2), (105, 2), (125, 1), (175, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, -2), (30, 2), (45, -2), (50, 4), (75, 4), (125, -2)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, 2), (30, -2), (45, 2), (50, -4), (75, -4), (125, 2)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 1), (42, -1), (45, 1), (50, -2), (63, 1), (70, -1), (75, -2), (105, -2), (125, 1), (175, 1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, 2), (30, 2), (42, -4), (63, 2), (70, -6), (98, 2), (105, -4), (175, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2), (70, -2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (2, 0), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (2, 0), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x13692448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x13692448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern137

#print axioms Pattern137.checked
#print axioms Pattern137.target_value
#print axioms Pattern137.forced

namespace Pattern138

private abbrev tbl := table 5 4 0x1349a448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (45, -2), (70, 2), (105, 6), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -1), (30, -2), (42, 3), (45, 2), (50, 2), (63, -2), (70, -2), (75, -2), (98, 1), (105, 1), (147, 1), (175, 1), (245, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (42, 2), (45, -2), (70, 6), (75, 4), (98, -2), (125, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, 2), (28, -1), (30, -4), (42, 3), (45, 2), (63, -2), (70, -3), (98, 2), (105, -3), (147, 3), (245, 1), (343, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(28, -1), (30, 2), (45, -2), (50, -2), (70, 1), (75, 2), (98, 1), (105, 2), (175, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (30, 4), (42, -2), (45, -2), (70, 4), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, 2), (45, -2), (50, -2), (70, 1), (75, 2), (105, -2), (147, 2), (175, 1), (245, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(42, 1), (45, 2), (63, -2), (70, -3), (75, -4), (98, 1), (105, -1), (125, 2), (147, 3), (175, -1), (245, 2), (343, -1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(30, -2), (42, 1), (45, 2), (50, 2), (63, -2), (75, -2), (105, 3), (147, 1), (175, -2)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, 1)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(30, -2), (42, 1), (45, 2), (50, 2), (63, -2), (75, -2), (105, 3), (147, 1), (175, -2)] := by
  change add (mul [(1, 1)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -1)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(30, -2), (50, 2), (70, 3), (75, 2), (98, -1), (105, 4), (125, -2), (147, -2), (175, -1), (245, -2), (343, 1)] := by
  change add (mul [(1, -1)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(30, 2), (45, -4), (50, -2), (70, 5), (75, 6), (98, -1), (125, -2), (147, 2), (175, 1), (245, -4), (343, 1)] := by
  change add (mul [(1, 2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(20, 2), (30, -2), (42, 2), (45, -2), (50, -2), (70, 1), (75, 6), (98, -1), (105, -4), (125, -2), (147, 2), (175, 1), (245, -2), (343, 1)] := by
  change add (mul [(1, -1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(20, 2), (28, 2), (30, -6), (42, 2), (45, 2), (50, 2), (70, -1), (75, 2), (98, -3), (105, -8), (125, -2), (147, 2), (175, 5), (245, -2), (343, 1)] := by
  change add (mul [(1, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, 4), (28, 1), (30, -10), (42, 5), (45, 4), (50, 2), (63, -2), (70, -4), (75, 2), (98, -1), (105, -11), (125, -2), (147, 5), (175, 5), (245, -1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 4), (28, 3), (30, -10), (42, 3), (45, 6), (50, 2), (63, -2), (70, -10), (75, -2), (98, 1), (105, -11), (147, 5), (175, 5), (245, -1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 4), (28, 4), (30, -8), (45, 4), (70, -8), (105, -12), (147, 4), (175, 4)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(28, 4), (70, -4)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(0, 0), (3, 0), (0, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(0, 0), (3, 0), (0, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1349a448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1349a448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern138

#print axioms Pattern138.checked
#print axioms Pattern138.target_value
#print axioms Pattern138.forced

namespace Pattern139

private abbrev tbl := table 5 4 0xda448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -4), (12, 4), (18, -2), (20, 2), (28, 2), (30, 2), (42, 2), (70, -2), (75, -2), (105, 4), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -3), (12, 1), (20, 1), (28, 2), (30, -3), (42, 3), (45, 1), (50, 3), (63, -1), (70, -3), (75, -2), (105, 4), (125, -1), (147, -2), (175, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -4), (12, 2), (20, 4), (28, 2), (30, -4), (42, 4), (50, 4), (63, -2), (70, -4), (75, 2), (105, 4), (125, -4), (147, -2), (175, 2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, 3), (12, -1), (20, -2), (28, -1), (30, -1), (42, 1), (45, 1), (50, 1), (63, -1), (70, -1), (75, -1), (105, 2), (147, -1), (175, -1), (245, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(8, -3), (12, 2), (20, 1), (28, 1), (30, -3), (42, 3), (50, 3), (63, -2), (70, -3), (75, 1), (105, 4), (125, -1), (147, -1), (175, -2), (245, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(8, 1), (12, 4), (18, -2), (20, -4), (30, 3), (42, -3), (50, 1), (70, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(8, -1), (12, 1), (20, -1), (30, -3), (42, 1), (45, 1), (50, 1), (63, -1), (70, 1), (75, -2), (105, 2), (125, 1), (175, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(8, 1), (12, -1), (20, 3), (28, -2), (30, -1), (42, 3), (45, 1), (50, -3), (63, -1), (70, 1), (75, -2), (105, 2), (125, 1), (175, -1)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 1)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(8, 1), (12, -1), (20, 3), (28, -2), (30, -1), (42, 3), (45, 1), (50, -3), (63, -1), (70, 1), (75, -2), (105, 2), (125, 1), (175, -1)] := by
  change add (mul [(1, 1)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(8, 3), (12, -3), (20, 5), (28, -2), (30, 5), (42, 1), (45, -1), (50, -5), (63, 1), (70, -1), (75, 2), (105, -2), (125, -1), (175, 1)] := by
  change add (mul [(1, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, 4), (12, 1), (18, -2), (20, 1), (28, -2), (30, 8), (42, -2), (45, -1), (50, -4), (63, 1), (75, 2), (105, -2), (125, -1), (175, 1)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, 1), (12, 3), (18, -2), (20, 2), (28, -1), (30, 5), (42, 1), (45, -1), (50, -1), (63, -1), (70, -3), (75, 3), (105, 2), (125, -2), (147, -1), (175, -1), (245, 1)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 6), (45, -2), (50, -2), (70, -2), (75, 4), (125, -2)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 2), (12, 2), (18, -2), (28, -2), (30, 10), (42, -4), (45, -2), (50, -6), (63, 2), (70, 2), (75, 2), (105, -4), (125, 2), (147, 2), (175, -2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -4), (12, 4), (18, -2), (20, 2), (28, 2), (30, 4), (42, 2), (70, -4), (75, -2), (105, 4), (147, -2)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2), (70, -2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (2, 0), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (2, 0), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0xda448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0xda448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern139

#print axioms Pattern139.checked
#print axioms Pattern139.target_value
#print axioms Pattern139.forced

namespace Pattern140

private abbrev tbl := table 5 4 0x132da448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 2), (27, -2), (30, 2), (42, 2), (45, 2), (63, 2), (75, -2), (105, 2), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 1), (20, 1), (28, -1), (30, -1), (42, 2), (45, 1), (50, -1), (63, -1), (75, -3), (98, 1), (105, 4), (147, -1), (175, 1), (245, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (30, -2), (42, 4), (50, 2), (63, -2), (70, 2), (75, 2), (105, 2), (125, -4), (175, 4), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -1), (20, 1), (28, -1), (30, -2), (42, 1), (45, 3), (63, -3), (70, -2), (75, -2), (98, 2), (147, 2), (245, 1), (343, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -2), (30, 2), (63, -2), (70, 4), (75, -2), (105, 6), (245, -2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(3, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(60, 4), (90, -4), (189, 4), (210, -8), (225, 4), (315, -12), (735, 4)] := by
  change add (mul [(3, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(3, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(36, 2), (54, -2), (60, 6), (84, -2), (90, -8), (126, 2), (135, 6), (189, -2), (210, -12), (294, 4), (315, -12), (441, 4), (735, 6), (1029, -2)] := by
  change add (mul [(3, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(3, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(36, 2), (54, -2), (60, 6), (90, -6), (126, -2), (135, 6), (150, -2), (210, -14), (225, -2), (294, 4), (315, -14), (375, 4), (441, 4), (525, -4), (735, 8), (1029, -2)] := by
  change add (mul [(3, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(3, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(60, 8), (84, -2), (90, -8), (126, 2), (135, 8), (150, -4), (189, -2), (210, -14), (225, -8), (294, 6), (315, -6), (375, 4), (441, 2), (525, -2), (735, 6), (1029, -2)] := by
  change add (mul [(3, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(5, 4), (7, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(150, 4), (210, -8), (294, 4), (375, -4), (525, 8), (735, -4)] := by
  change add (mul [(5, 4), (7, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(1, 0), (0, 3), (2, 4), (2, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(1, 0), (0, 3), (2, 4), (2, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x132da448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x132da448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern140

#print axioms Pattern140.checked
#print axioms Pattern140.target_value
#print axioms Pattern140.forced

namespace Pattern141

private abbrev tbl := table 5 4 0x134da448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (45, -2), (70, 2), (105, 6), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -1), (30, -2), (42, 3), (45, 2), (50, 1), (63, -2), (70, -1), (75, -5), (98, 1), (105, 6), (125, 1), (147, -1), (245, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (30, -2), (42, 4), (50, 2), (63, -2), (70, 2), (75, 2), (105, 2), (125, -4), (175, 4), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, 2), (28, -1), (30, -4), (42, 3), (45, 2), (50, 1), (63, -2), (70, -4), (75, -1), (98, 2), (147, 1), (175, -1), (245, 2), (343, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(28, -1), (42, 2), (50, 1), (63, -2), (70, -3), (98, 2), (105, 4), (125, 1), (175, -5), (245, 3), (343, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (30, 2), (63, -2), (70, 4), (75, -2), (105, 6), (245, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(2, -2), (3, -12)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(40, 4), (60, 20), (90, -24), (126, 4), (140, -8), (150, 4), (189, 24), (210, -60), (225, 24), (315, -72), (490, 4), (735, 24)] := by
  change add (mul [(2, -2), (3, -12)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, -9), (3, 37), (5, -9)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(40, 4), (56, 9), (60, 20), (84, -55), (90, -24), (100, -9), (126, 96), (140, 28), (150, 41), (189, -50), (196, -18), (210, -225), (225, 24), (250, -18), (294, 74), (315, 94), (350, 72), (375, 37), (490, -41), (525, -221), (625, -9), (686, 9), (735, 135), (875, 45), (1029, -37), (1225, -27), (1715, 9)] := by
  change add (mul [(2, -9), (3, 37), (5, -9)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, 5), (3, -27), (5, 23)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(40, 14), (56, 4), (60, -54), (84, -13), (90, 94), (100, 42), (126, 5), (135, -54), (140, -15), (150, -83), (189, 4), (196, -8), (210, -48), (225, 97), (250, 5), (294, 25), (315, 48), (350, -25), (375, 14), (441, -27), (490, 15), (525, -194), (625, -9), (686, 4), (735, 104), (875, 22), (1029, -10), (1225, 19), (1715, -14)] := by
  change add (mul [(2, 5), (3, -27), (5, 23)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, 5), (3, -13), (5, 2), (7, -5)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(40, 14), (56, -6), (60, -64), (84, 33), (90, 120), (100, 52), (126, -57), (135, -54), (140, -9), (150, -103), (189, 30), (196, 2), (210, -46), (225, 71), (250, -11), (294, 5), (315, 18), (350, -11), (375, 70), (441, -17), (490, -5), (525, -252), (625, -17), (686, 4), (735, 120), (875, 50), (1029, -10), (1225, -5), (1715, -4)] := by
  change add (mul [(2, 5), (3, -13), (5, 2), (7, -5)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, -6), (3, 15), (5, 17), (7, -4)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(40, 14), (60, -52), (90, 78), (100, 46), (135, -24), (140, -20), (150, -92), (210, -38), (225, 30), (294, 14), (315, 66), (350, -32), (441, -24), (490, 22), (525, -130), (735, 64), (875, 46), (1029, -6), (1225, -22)] := by
  change add (mul [(2, -6), (3, 15), (5, 17), (7, -4)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, 7), (3, -12), (5, 23), (7, -3)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(90, 16), (210, -32), (225, -16), (490, 16), (525, 32), (1225, -16)] := by
  change add (mul [(2, 7), (3, -12), (5, 23), (7, -3)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 16, nonzeroFactors := [(2, 0), (0, 3), (1, 4), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((16 : Int) ≠ 0) && isZero (sub
    (mul (constant 16) (mul target (product primeKey [(2, 0), (0, 3), (1, 4), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x134da448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x134da448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern141

#print axioms Pattern141.checked
#print axioms Pattern141.target_value
#print axioms Pattern141.forced

namespace Pattern142

private abbrev tbl := table 5 4 0x1a6da448
private def codes : List Nat := [0x3213210, 0x3214310, 0x4214310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (63, -2), (70, 2), (75, -2), (105, 6), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (28, 2), (30, 1), (42, -2), (50, 1), (70, -1), (75, -1), (98, -1), (105, 4), (147, -3), (175, -1), (343, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -1), (42, 2), (50, 2), (63, -2), (70, -1), (98, -1), (105, 4), (125, -1), (175, 1), (245, -3), (343, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(42, 2), (63, -2), (70, -1), (75, -2), (105, 8), (147, -4), (175, 1), (245, -2), (343, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, 1), (42, -2), (50, -1), (70, 3), (75, -1), (125, 1), (147, 3), (175, -3), (245, 1), (343, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, -1), (42, 2), (50, 1), (70, -3), (75, 1), (125, -1), (147, -3), (175, 3), (245, -1), (343, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(30, -1), (50, 1), (63, 2), (70, -2), (75, 3), (105, -8), (125, -1), (147, 1), (175, 2), (245, 1)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 1), (30, -1), (42, -2), (50, -1), (63, 4), (70, -1), (75, 3), (98, 1), (105, -12), (147, 1), (175, 1), (245, 4), (343, -1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, 2), (42, -4), (63, 4), (70, -2), (75, 2), (105, -8), (147, -2), (245, 4)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(63, 2), (105, -2), (147, -2), (245, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(3, 0), (1, 3), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(3, 0), (1, 3), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1a6da448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a6da448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern142

#print axioms Pattern142.checked
#print axioms Pattern142.target_value
#print axioms Pattern142.forced

namespace Pattern143

private abbrev tbl := table 5 4 0x136da448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214310, 0x4314310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (63, -2), (70, 2), (75, -2), (105, 6), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, 1), (28, -2), (30, -3), (42, 4), (45, 2), (50, -1), (63, -2), (70, 2), (75, -4), (105, 4), (175, 2), (245, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -1), (42, 2), (50, 3), (63, -2), (70, -3), (105, 4), (175, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, -2), (30, 2), (63, -2), (70, 4), (75, -2), (105, 6), (245, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(42, 2), (63, -2), (70, -1), (75, 2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(30, -1), (45, 2), (63, -2), (70, 2), (75, -6), (105, 8), (245, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(30, -1), (45, 2), (63, -2), (70, 2), (75, -6), (105, 8), (245, -2)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, -1), (42, 2), (45, 2), (63, -4), (70, 1), (75, -4), (105, 8), (245, -2)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, 2), (30, -3), (42, 2), (45, 2), (63, -2), (70, -3), (75, -2), (105, 2)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 3), (30, -3), (45, 2), (50, -3), (75, -2), (105, -2), (175, 2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 2), (28, 2), (42, -4), (50, -2), (63, 2), (70, -2), (75, 2), (105, -6), (245, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 2), (50, -2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (2, 0), (0, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (2, 0), (0, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x136da448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x136da448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern143

#print axioms Pattern143.checked
#print axioms Pattern143.target_value
#print axioms Pattern143.forced

end Erdos132.FiveCatalogueGram
