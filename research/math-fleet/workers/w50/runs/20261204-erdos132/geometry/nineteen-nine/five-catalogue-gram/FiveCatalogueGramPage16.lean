import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern256

private abbrev tbl := table 5 4 0x1b693688
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (30, 2), (45, -2), (50, -2), (70, 6), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -1), (30, 2), (42, -2), (45, -2), (50, -1), (63, 1), (70, 3), (75, -1), (105, 5), (147, -2), (175, 1), (245, -3), (343, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, 1), (42, -1), (50, 1), (70, -3), (75, -2), (98, 1), (105, 2), (175, 2), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(42, 1), (63, -1), (70, 1), (75, -1), (98, -1), (125, 1), (147, 2), (175, -4), (245, 4), (343, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(42, -2), (70, 1), (98, 2), (105, 3), (125, -1), (175, 3), (245, -5)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(42, 2), (70, -1), (98, -2), (105, -3), (125, 1), (175, -3), (245, 5)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(42, 1), (63, 1), (70, -2), (75, 1), (98, -1), (105, -3), (147, -2), (175, 1), (245, 1), (343, 1)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(28, 1), (50, 1), (63, 1), (70, -5), (75, -1), (105, -1), (147, -2), (175, 3), (245, -1), (343, 1)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, 2), (30, -2), (42, 2), (45, 2), (50, 2), (70, -8), (105, -6), (175, 2), (245, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(42, 2), (70, -2), (105, -2), (175, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 4, word := 0x1b693688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b693688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern256

#print axioms Pattern256.checked
#print axioms Pattern256.target_value
#print axioms Pattern256.forced

namespace Pattern257

private abbrev tbl := table 5 4 0x1b4d3688
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (42, -2), (45, -2), (70, 4), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (30, 2), (42, -2), (45, -1), (70, 2), (105, 2), (245, -1)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 2), (30, -4), (42, 4), (45, 2), (70, -4), (105, -4), (245, 2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(42, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0), (3, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0), (3, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b4d3688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b4d3688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern257

#print axioms Pattern257.checked
#print axioms Pattern257.target_value
#print axioms Pattern257.forced

namespace Pattern258

private abbrev tbl := table 5 4 0x136d3688
private def codes : List Nat := [0x3214210, 0x4214210, 0x3214310, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, 1), (28, -2), (30, -1), (42, 1), (63, -1), (70, -1), (98, 3), (147, 2), (343, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (42, 2), (63, -2), (98, 4), (147, 4), (343, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, 1), (30, -2), (42, 1), (98, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, -1), (42, 1), (70, 4), (98, -3)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, 1), (42, -1), (70, -4), (98, 3)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 2), (30, -2), (70, -4), (98, 2)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 2), (28, -2), (30, -2), (42, 2), (63, -2), (70, -4), (98, 6), (147, 4), (343, -2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(28, 2), (70, -2)] := by
  change add (mul [(1, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (3, 0), (0, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (3, 0), (0, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x136d3688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x136d3688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern258

#print axioms Pattern258.checked
#print axioms Pattern258.target_value
#print axioms Pattern258.forced

namespace Pattern259

private abbrev tbl := table 5 4 0x1b6d3688
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (30, 2), (45, -2), (50, -2), (70, 6), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -1), (30, 1), (42, -1), (45, -1), (70, 1), (98, 1), (105, 2), (245, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, 1), (30, -1), (50, 2), (70, -3)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(28, -1), (30, -1), (42, 2), (70, 3), (98, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(42, 1), (45, -1), (70, 1), (75, 1), (98, -1), (175, -1), (245, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(42, -2), (70, 1), (75, -1), (98, 2), (105, 4), (175, 1), (245, -4)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, -2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(42, 4), (70, -2), (75, 2), (98, -4), (105, -8), (175, -2), (245, 8)] := by
  change add (mul [(1, -2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -4)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(45, 4), (70, -6), (75, -2), (105, -8), (175, 2), (245, 4)] := by
  change add (mul [(1, -4)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(28, 1), (30, 1), (42, -2), (45, 4), (70, -9), (75, -2), (98, 2), (105, -8), (175, 2), (245, 4)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 3)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(28, 4), (30, -2), (42, -2), (45, 4), (50, 6), (70, -18), (75, -2), (98, 2), (105, -8), (175, 2), (245, 4)] := by
  change add (mul [(1, 3)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, 6), (30, -4), (45, 6), (50, 6), (70, -20), (75, -2), (105, -12), (175, 2), (245, 6)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 3)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2), (70, -2), (75, -2), (175, 2)] := by
  change add (mul [(1, 3)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (0, 3), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (0, 3), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b6d3688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b6d3688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern259

#print axioms Pattern259.checked
#print axioms Pattern259.target_value
#print axioms Pattern259.forced

namespace Pattern260

private abbrev tbl := table 5 5 0x248d3688
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(30, 2), (42, -2), (44, -2), (45, -2), (50, -2), (66, 2), (70, 2), (105, 4), (110, 4), (154, 2), (242, -2), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(30, 1), (42, -1), (44, -1), (45, -1), (63, -1), (70, -1), (98, 1), (99, 1), (105, 2), (110, 2), (147, 2), (154, 2), (231, -2), (242, -2), (245, -1), (343, -1), (539, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(30, -1), (42, 1), (44, 1), (50, 2), (66, -1), (70, -3), (98, 1), (154, -3), (242, 2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(45, -1), (63, 1), (66, 1), (75, 1), (99, -1), (110, 1), (147, -1), (154, -2), (175, -1), (242, 1), (245, 1), (363, 1), (539, 1), (847, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(66, -2), (75, -1), (105, 2), (110, 1), (147, -1), (154, 1), (165, 2), (175, 1), (231, 2), (242, 1), (245, -2), (343, 1), (363, -1), (385, -2), (539, -2), (847, 1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(66, 2), (75, 1), (105, -2), (110, -1), (147, 1), (154, -1), (165, -2), (175, -1), (231, -2), (242, -1), (245, 2), (343, -1), (363, 1), (385, 2), (539, 2), (847, -1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(45, 1), (63, -1), (66, 1), (99, 1), (105, -2), (110, -2), (147, 2), (154, 1), (165, -2), (231, -2), (242, -2), (245, 1), (343, -1), (385, 2), (539, 1)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(30, -1), (42, 1), (44, 1), (45, 1), (50, 2), (63, -1), (70, -3), (98, 1), (99, 1), (105, -2), (110, -2), (147, 2), (154, -2), (165, -2), (231, -2), (245, 1), (343, -1), (385, 2), (539, 1)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(30, -2), (42, 2), (44, 2), (45, 2), (50, 2), (70, -2), (105, -4), (110, -4), (154, -4), (165, -2), (242, 2), (245, 2), (385, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(66, 2), (154, -2), (165, -2), (385, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(4, 0), (0, 3), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(4, 0), (0, 3), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x248d3688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x248d3688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern260

#print axioms Pattern260.checked
#print axioms Pattern260.target_value
#print axioms Pattern260.forced

namespace Pattern261

private abbrev tbl := table 5 5 0x24913688
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(30, 2), (42, -2), (44, -2), (45, -2), (50, -2), (66, 2), (70, 2), (105, 4), (110, 4), (154, 2), (242, -2), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(30, 1), (42, -2), (44, -1), (45, -1), (66, 1), (98, 1), (105, 3), (110, 1), (147, 1), (154, 1), (165, -1), (231, -2), (242, -1), (245, -2), (343, -1), (363, 1), (385, 1), (539, 2), (847, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(30, -1), (44, 1), (50, 2), (70, -2), (98, 1), (105, 2), (110, -1), (154, -2), (165, -2), (242, 1), (245, -2), (385, 2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(45, -1), (66, 1), (75, 1), (105, 2), (110, 1), (147, -1), (154, -2), (165, -2), (175, -2), (231, 2), (242, 1), (245, 1), (275, 1), (363, -1), (385, 2), (539, 1), (605, -2), (847, -2), (1331, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(66, -2), (75, -1), (105, 1), (110, 1), (154, 1), (165, 3), (175, 2), (242, 1), (245, -3), (275, -1), (343, 1), (385, -1), (539, -3), (847, 3), (1331, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(66, 2), (75, 1), (105, -1), (110, -1), (154, -1), (165, -3), (175, -2), (242, -1), (245, 3), (275, 1), (343, -1), (385, 1), (539, 3), (847, -3), (1331, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(45, 1), (66, 1), (105, -3), (110, -2), (147, 1), (154, 1), (165, -1), (231, -2), (242, -2), (245, 2), (343, -1), (363, 1), (385, -1), (539, 2), (605, 2), (847, -1)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(30, -1), (44, 1), (45, 1), (50, 2), (66, 1), (70, -2), (98, 1), (105, -1), (110, -3), (147, 1), (154, -1), (165, -3), (231, -2), (242, -1), (343, -1), (363, 1), (385, 1), (539, 2), (605, 2), (847, -1)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(30, -2), (42, 2), (44, 2), (45, 2), (50, 2), (70, -2), (105, -4), (110, -4), (154, -2), (165, -2), (245, 2), (605, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(66, 2), (165, -2), (242, -2), (605, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(4, 0), (0, 3), (1, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(4, 0), (0, 3), (1, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x24913688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x24913688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern261

#print axioms Pattern261.checked
#print axioms Pattern261.target_value
#print axioms Pattern261.forced

namespace Pattern262

private abbrev tbl := table 5 4 0x1b45b688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x4314310, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 2), (63, -2), (70, 4), (75, -2), (105, 6), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, 1), (20, -1), (27, -1), (30, 1), (42, -2), (45, 2), (63, -1), (70, 2), (105, -1), (147, 2), (245, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, 2), (27, -4), (28, -2), (63, 6), (98, 4), (343, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(28, -2), (30, 2), (45, -2), (75, -2), (98, 4), (105, 6), (343, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(27, 1), (30, 1), (42, -2), (45, -2), (105, -1), (147, 2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(27, -2), (30, -2), (42, 4), (45, 4), (105, 2), (147, -4)] := by
  change add (mul [(1, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(27, -2), (28, -2), (42, 4), (45, 2), (75, -2), (98, 4), (105, 8), (147, -4), (343, -2)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, -2), (27, 2), (42, 4), (45, 2), (63, -6), (75, -2), (105, 8), (147, -4)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, -2), (30, 2), (45, 6), (63, -8), (70, 4), (75, -2), (105, 6), (245, -2)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(45, 6), (63, -6)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 6, nonzeroFactors := [(1, 0), (1, 0), (2, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((6 : Int) ≠ 0) && isZero (sub
    (mul (constant 6) (mul target (product primeKey [(1, 0), (1, 0), (2, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b45b688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b45b688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern262

#print axioms Pattern262.checked
#print axioms Pattern262.target_value
#print axioms Pattern262.forced

namespace Pattern263

private abbrev tbl := table 5 4 0x1329b688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 2), (42, 4), (45, -2), (105, 6), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 1), (20, 1), (28, -1), (45, 1), (50, -1), (63, -2), (75, 1), (98, 2), (105, -4), (147, 5), (175, 1), (245, -1), (343, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (30, 2), (45, -2), (75, -2), (98, 4), (105, 6), (343, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (20, 1), (28, -1), (42, -3), (50, -2), (70, 1), (75, -1), (98, 2), (105, -1), (125, 1), (147, 2), (343, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 1), (20, -1), (28, -1), (42, -3), (50, 2), (70, -1), (75, -1), (98, 4), (105, -1), (125, -1), (147, 2), (175, 2), (245, 2), (343, -3)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (50, 4), (98, 2), (125, -2), (245, 6), (343, -4)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, 3), (42, -2), (45, -2), (50, -1), (70, 1), (75, -3), (105, 4), (125, 1), (147, 2), (175, -1), (245, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, 1), (30, -1), (42, -3), (45, 1), (63, -2), (70, 2), (75, 1), (105, -5), (147, 7), (245, -2)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(30, -2), (42, 1), (70, 3), (75, 2), (98, -1), (105, 3), (147, -2), (175, -3), (245, -1), (343, 1)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, -2)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(30, 4), (42, -2), (70, -6), (75, -4), (98, 2), (105, -6), (147, 4), (175, 6), (245, 2), (343, -2)] := by
  change add (mul [(1, -2)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, 3)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(18, 3), (30, 1), (42, -11), (45, 3), (63, -6), (75, -1), (98, 2), (105, -21), (147, 25), (175, 6), (245, -4), (343, -2)] := by
  change add (mul [(1, 3)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -3)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(18, 3), (30, -8), (42, -5), (45, 9), (50, 3), (63, -6), (70, -3), (75, 8), (98, 2), (105, -33), (125, -3), (147, 19), (175, 9), (245, -1), (343, -2)] := by
  change add (mul [(1, -3)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, 3), (20, -2), (30, -8), (42, -5), (45, 9), (50, 7), (63, -6), (70, -3), (75, 8), (98, 4), (105, -33), (125, -5), (147, 19), (175, 9), (245, 5), (343, -6)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -4)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -4), (18, 3), (20, 2), (28, 4), (30, -8), (42, 7), (45, 9), (50, -1), (63, -6), (70, 1), (75, 12), (98, -12), (105, -29), (125, -1), (147, 11), (175, 1), (245, -3), (343, 6)] := by
  change add (mul [(1, -4)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -3), (18, 3), (20, 3), (28, 3), (30, -8), (42, 4), (45, 9), (50, -3), (63, -6), (70, 2), (75, 11), (98, -10), (105, -30), (147, 13), (175, 1), (245, -3), (343, 5)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 4)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -3), (18, 3), (20, 3), (28, -5), (42, 4), (45, 1), (50, -3), (63, -6), (70, 2), (75, 3), (98, 6), (105, -6), (147, 13), (175, 1), (245, -3), (343, -3)] := by
  change add (mul [(1, 4)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, -2), (42, 4), (45, -2), (70, 2), (105, 6), (147, -2), (175, -2)] := by
  change add (mul [(1, -3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2), (28, -2), (30, -2), (70, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (0, 3), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (0, 3), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1329b688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1329b688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern263

#print axioms Pattern263.checked
#print axioms Pattern263.target_value
#print axioms Pattern263.forced

namespace Pattern264

private abbrev tbl := table 5 4 0x1a2db688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 2), (42, 4), (45, -2), (105, 6), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 1), (20, -1), (28, 1), (30, -1), (42, 1), (50, 1), (63, -1), (70, 2), (75, -1), (98, -2), (105, 3), (175, 1), (245, -3), (343, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (30, 2), (50, -2), (63, -2), (70, 6), (147, 4), (343, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (20, -1), (28, 1), (30, -1), (42, -2), (50, 2), (70, 1), (98, -2), (105, -1), (125, -1), (147, 1), (175, 4), (245, -4), (343, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 1), (20, -1), (28, -1), (42, -3), (50, 1), (70, 1), (98, 3), (105, -2), (147, 2), (245, 2), (343, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(28, -2), (70, 2), (98, 4), (175, -2), (245, 4), (343, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, 1), (45, -2), (50, 1), (70, -1), (75, 2), (105, 1), (125, -1), (175, -1), (245, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, 1), (30, -2), (42, -2), (50, 3), (63, -1), (70, -2), (75, -1), (98, 1), (105, 2), (125, 1), (147, 2), (175, -4), (245, 2), (343, -1)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(3, 9)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(54, 9), (90, -18), (126, -18), (150, 27), (189, -9), (210, -18), (225, -9), (294, 9), (315, 18), (375, 9), (441, 18), (525, -36), (735, 18), (1029, -9)] := by
  change add (mul [(3, 9)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(3, -9)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(54, 9), (90, -27), (126, -18), (135, 18), (150, 18), (189, -9), (210, -9), (225, -27), (294, 9), (315, 9), (375, 18), (441, 18), (525, -27), (735, 9), (1029, -9)] := by
  change add (mul [(3, -9)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(2, -3), (3, -6), (5, 12)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(54, 9), (56, 6), (84, 12), (90, -27), (126, -18), (135, 18), (140, -30), (150, 18), (189, -9), (196, -12), (210, -21), (225, -27), (294, -15), (315, 9), (350, 30), (375, 18), (441, 18), (490, 36), (525, -15), (686, 6), (735, -15), (875, -24), (1029, 3), (1225, 48), (1715, -24)] := by
  change add (mul [(2, -3), (3, -6), (5, 12)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, 2), (3, -17), (5, -14)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(24, 2), (36, -17), (40, -2), (54, 9), (56, 4), (60, 3), (84, 23), (90, -27), (100, 16), (126, 33), (135, 18), (140, -14), (150, 1), (189, -9), (196, -6), (225, -27), (250, -14), (294, -62), (315, 43), (350, 16), (375, 18), (441, -16), (490, -2), (525, 13), (686, 2), (735, -77), (875, -24), (1029, 37), (1225, 20), (1715, 4)] := by
  change add (mul [(2, 2), (3, -17), (5, -14)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, -12), (3, 18), (7, 12)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(24, -10), (36, 1), (40, 10), (54, 9), (56, -8), (60, -3), (84, 77), (90, -45), (100, -8), (126, -3), (135, 18), (140, -38), (150, 37), (189, -9), (196, 30), (210, 18), (225, -27), (250, -2), (294, -134), (315, 25), (350, -8), (441, 2), (490, 58), (525, 85), (686, -34), (735, -161), (875, -36), (1029, 67), (1225, 68), (1715, -44), (2401, 12)] := by
  change add (mul [(2, -12), (3, 18), (7, 12)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, 1), (5, -1), (7, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(24, -10), (36, 1), (40, 8), (54, 9), (56, -8), (60, -1), (84, 77), (90, -45), (100, -8), (126, -5), (135, 18), (140, -30), (150, 35), (189, -9), (196, 30), (210, 16), (225, -27), (294, -130), (315, 27), (350, -12), (441, 4), (490, 52), (525, 85), (686, -36), (735, -165), (875, -36), (1029, 63), (1225, 68), (1715, -42), (2401, 14)] := by
  change add (mul [(2, 1), (5, -1), (7, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, 8), (3, -9), (7, -14)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(24, -18), (36, 18), (84, 90), (90, -36), (126, -36), (135, 18), (150, 18), (210, 36), (225, -18), (294, -126), (350, -18), (441, 18), (525, 90), (735, -180), (875, -36), (1029, 54), (1225, 54)] := by
  change add (mul [(2, 8), (3, -9), (7, -14)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, -9), (3, 9), (5, -9), (7, 27)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(525, 18), (875, -18)] := by
  change add (mul [(2, -9), (3, 9), (5, -9), (7, 27)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 18, nonzeroFactors := [(2, 0), (2, 0), (3, 0), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((18 : Int) ≠ 0) && isZero (sub
    (mul (constant 18) (mul target (product primeKey [(2, 0), (2, 0), (3, 0), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1a2db688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a2db688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern264

#print axioms Pattern264.checked
#print axioms Pattern264.target_value
#print axioms Pattern264.forced

namespace Pattern265

private abbrev tbl := table 5 4 0x194db688
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 2), (63, -2), (70, 4), (75, -2), (105, 6), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 1), (20, -1), (28, 1), (45, -1), (70, 3), (98, -2), (105, 3), (147, -1), (245, -2), (343, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -1), (20, 1), (28, 1), (30, 2), (42, 1), (50, -1), (70, -2), (75, -1), (98, -2), (105, 1), (175, 2), (245, -3), (343, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -1), (30, 3), (42, 1), (45, 1), (70, -2), (75, -2), (147, -1), (245, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, 1), (42, -2), (50, -1), (70, 3), (75, -1), (105, 2), (147, 2), (175, 2), (245, -5)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, -1), (42, 2), (50, 1), (70, -3), (75, 1), (105, -2), (147, -2), (175, -2), (245, 5)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 1), (30, -4), (42, 1), (45, -1), (50, 1), (70, -1), (75, 3), (105, -2), (147, -1), (175, -2), (245, 3)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -1), (18, 1), (20, 1), (28, 1), (30, -2), (42, 2), (45, -1), (70, -3), (75, 2), (98, -2), (105, -1), (147, -1), (343, 1)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 2), (30, -2), (42, 2), (70, -6), (75, 2), (105, -4), (245, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(42, 2), (63, -2), (70, -2), (105, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(3, 0), (0, 2), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(3, 0), (0, 2), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x194db688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x194db688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern265

#print axioms Pattern265.checked
#print axioms Pattern265.target_value
#print axioms Pattern265.forced

namespace Pattern266

private abbrev tbl := table 5 5 0x1b4d4688
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (45, -2), (66, -2), (110, 4), (165, 4), (605, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (30, 2), (45, -1), (66, -2), (110, 2), (165, 2), (605, -1)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 2), (30, -4), (45, 2), (66, 4), (110, -4), (165, -4), (605, 2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(66, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0), (4, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0), (4, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x1b4d4688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x1b4d4688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern266

#print axioms Pattern266.checked
#print axioms Pattern266.target_value
#print axioms Pattern266.forced

namespace Pattern267

private abbrev tbl := table 5 5 0x234d4688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (45, -2), (66, -2), (110, 4), (165, 4), (605, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (28, -1), (30, 2), (42, 2), (44, 1), (45, -1), (63, -1), (66, -4), (99, 1), (110, 2), (154, 2), (165, 2), (231, 2), (242, -2), (363, -2), (605, -1), (847, -1), (1331, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (42, 4), (63, -2), (66, -2), (154, 4), (231, 4), (847, -2)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(5, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(140, -2), (210, 4), (315, -2), (330, -2), (770, 4), (1155, 4), (4235, -2)] := by
  change add (mul [(5, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(5, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(100, 2), (150, -4), (220, -2), (225, 2), (330, 6), (495, -2), (550, -4), (825, -4), (1210, 4), (1815, 4), (3025, 2), (6655, -2)] := by
  change add (mul [(5, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(5, 1), (11, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(726, 2)] := by
  change add (mul [(5, 1), (11, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0), (4, 0), (4, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0), (4, 0), (4, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x234d4688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x234d4688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern267

#print axioms Pattern267.checked
#print axioms Pattern267.target_value
#print axioms Pattern267.forced

namespace Pattern268

private abbrev tbl := table 5 6 0x2b4d4688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (45, -2), (66, -2), (110, 4), (165, 4), (605, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (28, -1), (30, 2), (42, 2), (45, -1), (52, 1), (63, -1), (66, -2), (78, -2), (110, 2), (117, 1), (154, 2), (165, 2), (231, 2), (286, -2), (429, -2), (605, -1), (847, -1), (1573, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (42, 4), (63, -2), (66, -2), (154, 4), (231, 4), (847, -2)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(5, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(140, -2), (210, 4), (315, -2), (330, -2), (770, 4), (1155, 4), (4235, -2)] := by
  change add (mul [(5, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(5, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(100, 2), (150, -4), (225, 2), (260, -2), (330, 2), (390, 4), (550, -4), (585, -2), (825, -4), (1430, 4), (2145, 4), (3025, 2), (7865, -2)] := by
  change add (mul [(5, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(5, 1), (13, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(858, 2)] := by
  change add (mul [(5, 1), (13, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0), (4, 0), (5, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0), (4, 0), (5, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 6, word := 0x2b4d4688, codes := codes, equations := [equation] }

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
      x (colour (k := 6) 0x2b4d4688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern268

#print axioms Pattern268.checked
#print axioms Pattern268.target_value
#print axioms Pattern268.forced

namespace Pattern269

private abbrev tbl := table 5 5 0x1429c688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 2), (42, 4), (45, -2), (70, -2), (105, 2), (110, 2), (147, -2), (165, 4), (275, -2), (385, 2), (605, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 1), (20, 1), (42, 2), (44, -1), (45, 1), (50, -1), (63, -2), (66, -2), (75, 1), (98, -1), (105, -2), (147, 1), (154, 2), (165, -2), (231, 4), (242, 1), (275, 1), (385, -2), (539, 1), (605, 1), (847, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(30, 2), (44, -2), (45, -2), (70, -2), (75, -2), (105, 2), (110, 2), (154, 4), (165, 4), (385, 2), (539, -2), (605, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (20, 1), (42, -3), (44, -1), (50, -2), (70, 1), (75, -1), (98, -1), (105, -1), (125, 1), (147, 2), (154, 3), (175, -1), (245, -1), (275, 1), (343, 1), (385, 1), (539, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 1), (20, -1), (42, -3), (44, -1), (50, 2), (70, -1), (75, -1), (98, 1), (105, -1), (125, -1), (147, 2), (154, 3), (175, 1), (245, 1), (275, 1), (343, -1), (385, 1), (539, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (50, 4), (98, 2), (125, -2), (245, 6), (343, -4)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, 3), (42, -2), (45, -2), (50, -1), (75, -3), (110, 1), (125, 1), (147, 2), (165, 4), (245, -1), (275, -1), (385, 2), (605, -2)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, 1), (30, -1), (42, -1), (45, 1), (63, -2), (66, -2), (70, 1), (75, 1), (105, -3), (110, 1), (147, 3), (154, -1), (165, -2), (175, 1), (231, 4), (242, 1), (275, -1), (343, -1), (385, -3), (539, 3), (605, 1), (847, -2)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(30, -2), (42, 1), (70, 1), (75, 2), (105, 3), (110, 2), (147, -2), (154, -1), (175, -1), (245, 2), (275, -2), (343, -1), (385, -3), (539, 2)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, -2)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(30, 4), (42, -2), (70, -2), (75, -4), (105, -6), (110, -4), (147, 4), (154, 2), (175, 2), (245, -4), (275, 4), (343, 2), (385, 6), (539, -4)] := by
  change add (mul [(1, -2)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, 3)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(18, 3), (30, 1), (42, -5), (45, 3), (63, -6), (66, -6), (70, 1), (75, -1), (105, -15), (110, -1), (147, 13), (154, -1), (165, -6), (175, 5), (231, 12), (242, 3), (245, -4), (275, 1), (343, -1), (385, -3), (539, 5), (605, 3), (847, -6)] := by
  change add (mul [(1, 3)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -3)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(18, 3), (30, -8), (42, 1), (45, 9), (50, 3), (63, -6), (66, -6), (70, 1), (75, 8), (105, -15), (110, -4), (125, -3), (147, 7), (154, -1), (165, -18), (175, 5), (231, 12), (242, 3), (245, -1), (275, 4), (343, -1), (385, -9), (539, 5), (605, 9), (847, -6)] := by
  change add (mul [(1, -3)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, 3), (20, -2), (30, -8), (42, 1), (45, 9), (50, 7), (63, -6), (66, -6), (70, 1), (75, 8), (98, 2), (105, -15), (110, -4), (125, -5), (147, 7), (154, -1), (165, -18), (175, 5), (231, 12), (242, 3), (245, 5), (275, 4), (343, -5), (385, -9), (539, 5), (605, 9), (847, -6)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -4)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -4), (18, 3), (20, 2), (30, -8), (42, 13), (44, 4), (45, 9), (50, -1), (63, -6), (66, -6), (70, 5), (75, 12), (98, -2), (105, -11), (110, -4), (125, -1), (147, -1), (154, -13), (165, -18), (175, 1), (231, 12), (242, 3), (245, 1), (343, -1), (385, -13), (539, 13), (605, 9), (847, -6)] := by
  change add (mul [(1, -4)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -3), (18, 3), (20, 3), (30, -8), (42, 10), (44, 3), (45, 9), (50, -3), (63, -6), (66, -6), (70, 6), (75, 11), (98, -3), (105, -12), (110, -4), (147, 1), (154, -10), (165, -18), (231, 12), (242, 3), (275, 1), (385, -12), (539, 11), (605, 9), (847, -6)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 4)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -3), (18, 3), (20, 3), (42, 10), (44, -5), (45, 1), (50, -3), (63, -6), (66, -6), (70, -2), (75, 3), (98, -3), (105, -4), (110, 4), (147, 1), (154, 6), (165, -2), (231, 12), (242, 3), (275, 1), (385, -4), (539, 3), (605, 1), (847, -6)] := by
  change add (mul [(1, 4)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(42, 4), (44, -2), (45, -2), (70, -2), (105, 2), (110, 4), (147, -2), (165, 4), (275, -2), (385, 2), (605, -2)] := by
  change add (mul [(1, -3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2), (30, -2), (44, -2), (110, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (0, 3), (1, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (0, 3), (1, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x1429c688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x1429c688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern269

#print axioms Pattern269.checked
#print axioms Pattern269.target_value
#print axioms Pattern269.forced

namespace Pattern270

private abbrev tbl := table 5 5 0x1c29c688
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -1), (18, 1), (28, 1), (30, 2), (44, -1), (50, -1), (63, -1), (66, -2), (75, 1), (98, -1), (105, -2), (110, 2), (147, 1), (231, 2), (242, 1), (275, 1), (385, -2), (539, 1), (847, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(30, 2), (44, -2), (45, -2), (70, -2), (75, -2), (105, 2), (110, 2), (154, 4), (165, 4), (385, 2), (539, -2), (605, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (28, -1), (30, -1), (42, -2), (44, -1), (50, 1), (70, -1), (75, -2), (98, 2), (105, 1), (110, 1), (125, -1), (147, 1), (154, 2), (175, 1), (245, 1), (275, 2), (343, -1), (385, -1), (539, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, 1), (45, -2), (70, -1), (75, -4), (105, 3), (110, 1), (125, 1), (165, 4), (245, -1), (275, -2), (385, 3), (605, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, 1), (42, -2), (63, -1), (66, -2), (75, -1), (98, 1), (110, 2), (147, 2), (154, -2), (175, 1), (231, 2), (242, 1), (275, -1), (343, -1), (385, -2), (539, 2), (847, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, 1), (42, -2), (63, -1), (66, -2), (75, -1), (98, 1), (110, 2), (147, 2), (154, -2), (175, 1), (231, 2), (242, 1), (275, -1), (343, -1), (385, -2), (539, 2), (847, -1)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 1), (30, -1), (42, -2), (45, 2), (63, -1), (66, -2), (70, 1), (75, 3), (98, 1), (105, -3), (110, 1), (125, -1), (147, 2), (154, -2), (165, -4), (175, 1), (231, 2), (242, 1), (245, 1), (275, 1), (343, -1), (385, -5), (539, 2), (605, 2), (847, -1)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -1), (18, 1), (28, 1), (44, 1), (45, 2), (50, -1), (63, -1), (66, -2), (70, 2), (75, 5), (98, -1), (105, -4), (147, 1), (154, -4), (165, -4), (231, 2), (242, 1), (275, -1), (385, -4), (539, 3), (605, 2), (847, -1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -1), (18, 1), (28, 1), (30, 2), (44, -1), (50, -1), (63, -1), (66, -2), (75, 3), (98, -1), (105, -2), (110, 2), (147, 1), (231, 2), (242, 1), (275, -1), (385, -2), (539, 1), (847, -1)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(75, 2), (275, -2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (2, 0), (1, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (2, 0), (1, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x1c29c688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x1c29c688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern270

#print axioms Pattern270.checked
#print axioms Pattern270.target_value
#print axioms Pattern270.forced

namespace Pattern271

private abbrev tbl := table 5 5 0xa724688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x3214320, 0x4214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 2), (70, 2), (98, -2), (99, -2), (105, -2), (154, 4), (165, 4), (231, 2), (275, -2), (385, 2), (847, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (28, -1), (30, 1), (42, 1), (50, 1), (66, -2), (70, -2), (75, -1), (98, 1), (99, -4), (110, 2), (147, -1), (154, 2), (165, 3), (231, 3), (275, 1), (363, 1), (385, -2), (539, 1), (605, -1), (847, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (30, 2), (50, -2), (70, 2), (99, -2), (105, -2), (110, 4), (165, 2), (231, 4), (385, 2), (539, -2), (605, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -1), (20, -1), (28, 1), (30, -1), (42, 2), (45, 1), (50, 2), (66, -2), (70, -1), (98, -1), (99, -1), (110, 2), (125, -1), (154, -2), (165, -3), (231, 2), (245, 1), (275, 4), (363, 1), (385, -3), (539, -1), (605, -1), (847, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (18, 1), (20, -1), (28, 1), (30, -2), (42, 1), (50, 1), (63, -1), (66, 2), (70, 1), (98, -2), (99, 1), (110, 2), (154, -2), (165, -2), (175, -1), (231, 3), (275, 1), (343, 1), (363, -1), (385, 3), (539, -4), (605, -1), (847, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, 1), (27, -1), (30, -2), (42, 2), (45, 1), (50, 1), (63, 1), (70, 2), (75, 1), (98, -3), (99, -1), (105, -2), (125, -1), (147, 1), (165, 2), (175, 1), (231, -2), (245, 1), (275, -1), (343, -1), (385, -2), (539, 3)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, -1), (27, 1), (30, -2), (42, 2), (45, -1), (50, 3), (63, -1), (70, -2), (75, -1), (98, -1), (99, 1), (105, 2), (125, 1), (147, -1), (165, 2), (175, -1), (231, -2), (245, -1), (275, -3), (343, 1), (385, 2), (539, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, -3), (27, -1), (30, 2), (42, 2), (45, 1), (50, 1), (63, 1), (70, -2), (75, 1), (98, 1), (99, 3), (105, -2), (125, -1), (147, 1), (165, -2), (175, 1), (231, -2), (245, 1), (275, -1), (343, -1), (385, 2), (539, -1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(27, -4), (45, 4), (63, 4), (75, 4), (105, -8), (125, -4), (147, 4), (175, 4), (245, 4), (343, -4)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, 1)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(27, -4), (45, 4), (63, 4), (75, 4), (105, -8), (125, -4), (147, 4), (175, 4), (245, 4), (343, -4)] := by
  change add (mul [(1, 1)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(18, 6), (27, -2), (30, -4), (42, -4), (45, 2), (50, -2), (63, 2), (70, 4), (75, 2), (98, -2), (99, -6), (105, -4), (125, -2), (147, 2), (165, 4), (175, 2), (231, 4), (245, 2), (275, 2), (343, -2), (385, -4), (539, 2)] := by
  change add (mul [(1, -2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 3)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(18, 3), (27, 1), (30, -10), (42, 2), (45, -1), (50, 7), (63, -1), (70, -2), (75, -1), (98, -5), (99, -3), (105, 2), (125, 1), (147, -1), (165, 10), (175, -1), (231, -2), (245, -1), (275, -7), (343, 1), (385, 2), (539, 5)] := by
  change add (mul [(1, 3)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -3)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(27, 4), (30, -4), (42, -4), (45, -4), (50, 4), (63, -4), (70, -8), (75, -4), (98, 4), (105, 8), (125, 4), (147, -4), (165, 4), (175, -4), (231, 4), (245, -4), (275, -4), (343, 4), (385, 8), (539, -4)] := by
  change add (mul [(1, -3)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -4)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 4), (18, -4), (20, 4), (27, 4), (28, -4), (30, 4), (42, -8), (45, -4), (66, -8), (70, -12), (75, -4), (98, 12), (99, -4), (105, 8), (110, -8), (125, 4), (147, -4), (154, 8), (165, 12), (231, -8), (245, -4), (275, -8), (363, 4), (385, -4), (539, 12), (605, 4), (847, -4)] := by
  change add (mul [(1, -4)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 4)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 8), (18, -8), (27, 4), (50, 8), (66, -16), (70, -16), (75, -4), (98, 8), (99, -8), (105, 8), (147, -4), (275, 8), (363, 8), (385, -16), (539, 8)] := by
  change add (mul [(1, 4)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 8), (18, -8), (20, -4), (27, 4), (30, 4), (50, 4), (66, -16), (70, -12), (75, -4), (98, 8), (99, -12), (105, 4), (110, 8), (147, -4), (165, 4), (231, 8), (275, 8), (363, 8), (385, -12), (539, 4), (605, -4)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -4)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 4), (28, 4), (42, -4), (66, -8), (70, -4), (98, 4), (99, 4), (105, 4), (154, -8), (165, -8), (231, -4), (275, 4), (363, 4), (385, -4), (847, 4)] := by
  change add (mul [(1, -4)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 4), (66, -8), (363, 4)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(1, 0), (0, 5), (0, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(1, 0), (0, 5), (0, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0xa724688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0xa724688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern271

#print axioms Pattern271.checked
#print axioms Pattern271.target_value
#print axioms Pattern271.forced

end Erdos132.FiveCatalogueGram
