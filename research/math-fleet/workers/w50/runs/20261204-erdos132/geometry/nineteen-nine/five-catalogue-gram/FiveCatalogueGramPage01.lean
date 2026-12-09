import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern016

private abbrev tbl := table 5 3 0x12491040
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -1), (27, -1), (30, 2), (45, 3), (75, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (30, 8), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -2), (27, 1), (30, -2), (75, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, 1), (45, 1), (75, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (30, 4), (45, -2), (50, 4), (75, 2), (125, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, 1), (18, -2), (20, -2), (27, 1), (30, 2), (45, -4), (50, 4), (75, 3), (125, -2)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, 15)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 15), (18, -30), (20, -30), (27, 15), (30, 30), (45, -60), (50, 60), (75, 45), (125, -30)] := by
  change add (mul [(1, 15)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -15)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 15), (18, -30), (27, 15), (30, -30), (45, -30), (75, 15)] := by
  change add (mul [(1, -15)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 32)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 15), (18, -30), (27, 15), (30, 2), (45, 2), (75, -17)] := by
  change add (mul [(1, 32)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 11)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 26), (18, -52), (27, 26), (30, -20), (45, 2), (75, -6)] := by
  change add (mul [(1, 11)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 26), (18, -54), (27, 26), (30, -12), (45, 2), (75, -8)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -14)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 26), (18, -40), (27, 40), (30, -40), (45, -40), (75, 20)] := by
  change add (mul [(1, -14)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 10)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 6)] := by
  change add (mul [(1, 10)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12491040, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12491040 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern016

#print axioms Pattern016.checked
#print axioms Pattern016.target_value
#print axioms Pattern016.forced

namespace Pattern017

private abbrev tbl := table 5 4 0x1b6c2040
private def codes : List Nat := [0x3213210, 0x4214310, 0x4314310, 0x4214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (28, 4), (30, 6), (45, -2), (75, -2), (98, -2), (105, 2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (28, 4), (70, 3), (98, -5), (105, 1), (245, -1), (343, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -2), (28, 4), (42, 6), (63, -2), (98, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(28, 4), (70, -1), (98, -5), (105, -1), (245, 1), (343, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, 1), (28, -1), (30, -2), (42, 5), (45, 1), (63, -2), (70, -2), (98, 2), (105, -2), (147, 1), (245, 1), (343, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(28, -2), (42, 4), (63, -2), (98, 4), (147, 2), (343, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, -1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(28, 2), (42, -4), (63, 2), (98, -4), (147, -2), (343, 2)] := by
  change add (mul [(1, -1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(20, 2), (30, -4), (42, 6), (45, 2), (63, -2), (70, -4), (105, -4), (245, 2)] := by
  change add (mul [(1, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, 2), (28, -4), (30, -4), (42, 6), (45, 2), (63, -2), (70, -3), (98, 5), (105, -3), (245, 1), (343, -1)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 2), (20, 2), (28, -8), (30, -4), (45, 2), (70, -3), (98, 7), (105, -3), (245, 1), (343, -1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 2), (28, -4), (30, -4), (45, 2), (98, 2), (105, -2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2), (75, -2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 0), (2, 0), (0, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 0), (2, 0), (0, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b6c2040, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b6c2040 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern017

#print axioms Pattern017.checked
#print axioms Pattern017.target_value
#print axioms Pattern017.forced

namespace Pattern018

private abbrev tbl := table 5 3 0x9452040
private def codes : List Nat := [0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(30, 8), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, 1), (30, -3), (45, 2), (50, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(30, 3), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -2), (18, 4), (27, -2), (30, 6), (50, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (18, 4), (20, 1), (27, -2), (30, 2), (50, -2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -2), (18, 4), (20, 1), (27, -2), (30, 2), (50, -2)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, 1), (30, -4)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -12)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 1), (30, -40), (50, 24)] := by
  change add (mul [(1, -12)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 8)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 9), (30, -64), (45, 16), (50, 16)] := by
  change add (mul [(1, 8)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 8)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 9)] := by
  change add (mul [(1, 8)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 9, nonzeroFactors := [(0, 0), (0, 0), (2, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((9 : Int) ≠ 0) && isZero (sub
    (mul (constant 9) (mul target (product primeKey [(0, 0), (0, 0), (2, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x9452040, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x9452040 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern018

#print axioms Pattern018.checked
#print axioms Pattern018.target_value
#print axioms Pattern018.forced

namespace Pattern019

private abbrev tbl := table 5 4 0x1b6da040
private def codes : List Nat := [0x3214310, 0x4314310, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, 1), (30, -2), (45, 1), (70, -2), (245, 1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (42, 4), (63, -2), (98, 4), (147, 2), (343, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, 1), (28, -2), (30, -2), (42, 4), (45, 1), (63, -2), (70, -2), (98, 4), (105, -2), (147, 2), (245, 1), (343, -2)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, -1), (28, 2), (30, 2), (42, -4), (45, -1), (63, 2), (70, 2), (98, -4), (105, 2), (147, -2), (245, -1), (343, 2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, -1), (30, 2), (45, -1), (70, 2), (105, 2), (245, -1)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(105, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 4, word := 0x1b6da040, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b6da040 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern019

#print axioms Pattern019.checked
#print axioms Pattern019.target_value
#print axioms Pattern019.forced

namespace Pattern020

private abbrev tbl := table 5 2 0x1248240
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (12, 6)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -5), (12, 6)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 5), (12, -6)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 3)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 3, nonzeroFactors := [(0, 0), (0, 0), (0, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((3 : Int) ≠ 0) && isZero (sub
    (mul (constant 3) (mul target (product primeKey [(0, 0), (0, 0), (0, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 2, word := 0x1248240, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 2 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 2 ≤ 8) x (0 : Fin 2),
    key_value (by decide : 2 ≤ 8) x (1 : Fin 2)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 2 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 2) 0x1248240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern020

#print axioms Pattern020.checked
#print axioms Pattern020.target_value
#print axioms Pattern020.forced

namespace Pattern021

private abbrev tbl := table 5 2 0x9248240
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (12, 6)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -2), (12, 3)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 4), (12, -6)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 2, word := 0x9248240, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 2 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 2 ≤ 8) x (0 : Fin 2),
    key_value (by decide : 2 ≤ 8) x (1 : Fin 2)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 2 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 2) 0x9248240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern021

#print axioms Pattern021.checked
#print axioms Pattern021.target_value
#print axioms Pattern021.forced

namespace Pattern022

private abbrev tbl := table 5 3 0x12488240
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (12, 4), (18, -2), (20, 2), (30, 4), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -2), (12, 3), (18, -1), (30, 2), (50, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -2), (12, 2), (18, -2), (20, 4), (30, 4), (50, -2)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 2), (12, -2), (18, 2), (20, -4), (30, -4), (50, 2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 6), (12, -8), (18, 4), (20, -4), (30, -8), (50, 4)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 2)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12488240, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12488240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern022

#print axioms Pattern022.checked
#print axioms Pattern022.target_value
#print axioms Pattern022.forced

namespace Pattern023

private abbrev tbl := table 5 3 0xa490240
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (12, 2), (18, -2), (20, 4), (30, 4), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -2), (12, -1), (18, -2), (20, 4), (30, 4), (50, -2)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 2), (12, 1), (18, 2), (20, -4), (30, -4), (50, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 3)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 3, nonzeroFactors := [(0, 0), (0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((3 : Int) ≠ 0) && isZero (sub
    (mul (constant 3) (mul target (product primeKey [(0, 0), (0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0xa490240, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0xa490240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern023

#print axioms Pattern023.checked
#print axioms Pattern023.target_value
#print axioms Pattern023.forced

namespace Pattern024

private abbrev tbl := table 5 2 0x9041240
private def codes : List Nat := [0x3213210, 0x4214210, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, 8), (27, -4)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 8), (27, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -1), (27, 2)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 8)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, -8), (27, 16)] := by
  change add (mul [(1, 8)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -6)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 12), (18, -56), (27, 28)] := by
  change add (mul [(1, -6)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 7)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 12)] := by
  change add (mul [(1, 7)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 2, word := 0x9041240, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 2 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 2 ≤ 8) x (0 : Fin 2),
    key_value (by decide : 2 ≤ 8) x (1 : Fin 2)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 2 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 2) 0x9041240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern024

#print axioms Pattern024.checked
#print axioms Pattern024.target_value
#print axioms Pattern024.forced

namespace Pattern025

private abbrev tbl := table 5 2 0x8241240
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (12, 4), (18, 4), (27, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, 2), (12, -5), (18, 6), (27, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 5), (18, -8), (27, 2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, -1), (12, 6), (18, -6), (27, 2)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, 9)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -9), (12, 54), (18, -54), (27, 18)] := by
  change add (mul [(1, 9)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -9), (12, 59), (18, -62), (27, 20)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 11)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 13), (12, 4), (18, 4), (27, -2)] := by
  change add (mul [(1, 11)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 15)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 15, nonzeroFactors := [(0, 0), (0, 0), (0, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((15 : Int) ≠ 0) && isZero (sub
    (mul (constant 15) (mul target (product primeKey [(0, 0), (0, 0), (0, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 2, word := 0x8241240, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 2 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 2 ≤ 8) x (0 : Fin 2),
    key_value (by decide : 2 ≤ 8) x (1 : Fin 2)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 2 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 2) 0x8241240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern025

#print axioms Pattern025.checked
#print axioms Pattern025.target_value
#print axioms Pattern025.forced

namespace Pattern026

private abbrev tbl := table 5 2 0x9241240
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (12, 4), (18, 4), (27, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 3), (27, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 8), (27, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, -1), (12, 5), (18, -5)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, 6)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -6), (12, 30), (18, -30)] := by
  change add (mul [(1, 6)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 10)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -6), (12, 10), (18, 50), (27, -20)] := by
  change add (mul [(1, 10)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -10)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -6), (12, 20), (18, 20), (27, -10)] := by
  change add (mul [(1, -10)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -5)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 4)] := by
  change add (mul [(1, -5)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(0, 0), (0, 0), (0, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(0, 0), (0, 0), (0, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 2, word := 0x9241240, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 2 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 2 ≤ 8) x (0 : Fin 2),
    key_value (by decide : 2 ≤ 8) x (1 : Fin 2)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 2 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 2) 0x9241240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern026

#print axioms Pattern026.checked
#print axioms Pattern026.target_value
#print axioms Pattern026.forced

namespace Pattern027

private abbrev tbl := table 5 3 0x12481240
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (18, 6), (20, 4), (27, -4), (45, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 5), (27, -4), (30, -2), (45, 4), (75, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 3), (18, -3), (20, -2), (30, -2), (45, 2), (50, 2), (75, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(8, -1), (12, 2), (18, -3), (20, 3), (30, 1), (45, 4), (50, -3), (75, -3), (125, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (30, 10), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(8, -1), (12, 2), (18, -1), (20, 1), (30, 1), (45, 2), (50, -1), (75, -3), (125, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(8, -1), (12, 2), (18, -1), (20, 3), (30, -1), (50, -3), (75, -1), (125, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(20, -1), (30, 5), (45, -6), (75, 4), (125, -1)] := by decide +kernel
private theorem minor_9 : bank.getD 9 [] = [(20, -2), (30, 4), (45, -2), (50, 2), (75, 4), (125, -2)] := by decide +kernel

private def tail_10 : List (Nat × Poly) := []
private theorem value_10 : weighted bank tail_10 = [] := rfl
private def tail_9 : List (Nat × Poly) := (9, [(1, 6)]) :: tail_10
private theorem value_9 : weighted bank tail_9 = [(20, -12), (30, 24), (45, -12), (50, 12), (75, 24), (125, -12)] := by
  change add (mul [(1, 6)] (bank.getD 9 [])) (weighted bank tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List (Nat × Poly) := (8, [(1, -4)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(20, -8), (30, 4), (45, 12), (50, 12), (75, 8), (125, -8)] := by
  change add (mul [(1, -4)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, 13)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(8, -13), (12, 26), (18, -13), (20, 31), (30, -9), (45, 12), (50, -27), (75, -5), (125, 5)] := by
  change add (mul [(1, 13)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(8, -14), (12, 28), (18, -14), (20, 32), (30, -8), (45, 14), (50, -28), (75, -8), (125, 6)] := by
  change add (mul [(1, 1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -3)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, -14), (12, 34), (18, -14), (20, 32), (30, -38), (45, 20), (50, -22), (75, -8), (125, 6)] := by
  change add (mul [(1, -3)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -6)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, -8), (12, 22), (18, 4), (20, 14), (30, -44), (45, -4), (50, -4), (75, 10)] := by
  change add (mul [(1, -6)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -3)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -8), (12, 13), (18, 13), (20, 20), (30, -38), (45, -10), (50, -10), (75, 13)] := by
  change add (mul [(1, -3)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 8)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -8), (12, -3), (18, 45), (20, 20), (27, -32), (30, -6), (45, 22), (50, -10), (75, -3)] := by
  change add (mul [(1, 8)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -8), (18, 30), (20, 20), (27, -20), (45, 10), (50, -10)] := by
  change add (mul [(1, -3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -5)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 2)] := by
  change add (mul [(1, -5)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12481240, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12481240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern027

#print axioms Pattern027.checked
#print axioms Pattern027.target_value
#print axioms Pattern027.forced

namespace Pattern028

private abbrev tbl := table 5 2 0x1249240
private def codes : List Nat := [0x3214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -4), (12, 8)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 4), (12, -8)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -8)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 4)] := by
  change add (mul [(1, -8)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(0, 0), (0, 0), (0, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(0, 0), (0, 0), (0, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 2, word := 0x1249240, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 5 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 2 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 2 ≤ 8) x (0 : Fin 2),
    key_value (by decide : 2 ≤ 8) x (1 : Fin 2)] <;> norm_num <;> ring

theorem forced (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 2 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 2) 0x1249240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern028

#print axioms Pattern028.checked
#print axioms Pattern028.target_value
#print axioms Pattern028.forced

namespace Pattern029

private abbrev tbl := table 5 3 0x12489240
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -2), (30, 6), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 5), (27, -3), (30, -1), (45, 3), (75, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (18, 3), (20, 1), (27, -2), (30, -5), (45, 2), (50, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (18, 2), (20, 1), (27, -3), (30, 1), (45, 6), (50, -2), (75, -4), (125, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (27, -2), (30, 6), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -1), (18, 2), (20, 1), (27, -1), (30, -1), (45, 4), (75, -4), (125, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(12, -1), (18, 2), (20, 1), (27, -1), (30, -1), (45, 2), (50, -2), (75, -2), (125, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(20, -2), (30, 5), (45, -5), (50, 1), (75, 3), (125, -1)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, 9)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(20, -18), (30, 45), (45, -45), (50, 9), (75, 27), (125, -9)] := by
  change add (mul [(1, 9)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -19)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, 19), (18, -38), (20, -37), (27, 19), (30, 64), (45, -83), (50, 47), (75, 65), (125, -28)] := by
  change add (mul [(1, -19)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 10)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 9), (18, -18), (20, -27), (27, 9), (30, 54), (45, -43), (50, 47), (75, 25), (125, -18)] := by
  change add (mul [(1, 10)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 4)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 9), (18, -18), (20, -35), (27, 1), (30, 78), (45, -27), (50, 47), (75, 17), (125, -18)] := by
  change add (mul [(1, 4)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 18)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -9), (18, 18), (20, -17), (27, -53), (30, 96), (45, 81), (50, 11), (75, -55)] := by
  change add (mul [(1, 18)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 17)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -26), (18, 69), (27, -87), (30, 11), (45, 115), (50, 28), (75, -55)] := by
  change add (mul [(1, 17)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -25)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 24), (18, -31), (27, 13), (30, -89), (45, 15), (50, 28), (75, -5)] := by
  change add (mul [(1, -25)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -5)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 34), (18, -56), (27, 28), (30, -84), (50, 28)] := by
  change add (mul [(1, -5)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 14)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 6)] := by
  change add (mul [(1, 14)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12489240, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12489240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern029

#print axioms Pattern029.checked
#print axioms Pattern029.target_value
#print axioms Pattern029.forced

namespace Pattern030

private abbrev tbl := table 5 3 0x9451240
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 2), (27, -1), (30, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 8), (27, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -1), (27, 1), (45, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, 1), (27, 2), (45, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (18, 4), (27, -2), (30, 2), (45, 4), (75, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, -2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 4), (18, -8), (27, 4), (30, -4), (45, -8), (75, 4)] := by
  change add (mul [(1, -2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 4)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 4), (18, -4), (27, 12), (30, -4), (45, -16), (75, 4)] := by
  change add (mul [(1, 4)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -8)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 4), (18, 4), (27, 4), (30, -4), (45, -8), (75, 4)] := by
  change add (mul [(1, -8)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 6), (18, -4), (27, 6), (30, -4), (45, -8), (75, 4)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 10), (18, -8), (27, 8), (30, -8), (45, -8), (75, 4)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 6)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x9451240, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x9451240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern030

#print axioms Pattern030.checked
#print axioms Pattern030.target_value
#print axioms Pattern030.forced

namespace Pattern031

private abbrev tbl := table 5 3 0x11451240
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 6), (27, -2), (30, -2), (45, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 8), (27, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(27, 2), (30, -1), (45, -3), (75, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(27, 2), (30, 1), (45, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (27, -2), (30, 6), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(20, -2), (27, -2), (30, 6), (75, -1)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, 4)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(20, -8), (27, -8), (30, 24), (75, -4)] := by
  change add (mul [(1, 4)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -4)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(45, -16), (75, 4)] := by
  change add (mul [(1, -4)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 10)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(27, 20), (30, 10), (45, -36), (75, 4)] := by
  change add (mul [(1, 10)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -38)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(27, -56), (30, 48), (45, 78), (75, -34)] := by
  change add (mul [(1, -38)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 16)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -32), (18, 128), (27, -88), (30, 48), (45, 78), (75, -34)] := by
  change add (mul [(1, 16)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -10)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -12), (18, 68), (27, -68), (30, 68), (45, 68), (75, -34)] := by
  change add (mul [(1, -10)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -17)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 22)] := by
  change add (mul [(1, -17)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 22, nonzeroFactors := [(0, 0), (0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((22 : Int) ≠ 0) && isZero (sub
    (mul (constant 22) (mul target (product primeKey [(0, 0), (0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x11451240, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x11451240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern031

#print axioms Pattern031.checked
#print axioms Pattern031.target_value
#print axioms Pattern031.forced

end Erdos132.FiveCatalogueGram
