import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern000

private abbrev tbl := table 4 1 0x0
private def codes : List Nat := [0x3213210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, 4)] := by decide +kernel

private def tail_1 : List (Nat × Poly) := []
private theorem value_1 : weighted bank tail_1 = [] := rfl
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 4)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 1, word := 0x0, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 4 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 1 → ℝ) :
    eval (assign x) target = ((1 : ℝ) * (1 : ℝ)) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 1 ≤ 8) x (0 : Fin 1)] <;> norm_num <;> ring

theorem forced (p : Fin 4 → Plane) (hp : Function.Injective p)
    (x : Fin 1 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 1) 0x0 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 4)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern000

#print axioms Pattern000.checked
#print axioms Pattern000.target_value
#print axioms Pattern000.forced

namespace Pattern001

private abbrev tbl := table 5 2 0x9248000
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (12, 8), (18, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -2), (12, 5), (18, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 1)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, -6)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 12), (18, -6)] := by
  change add (mul [(1, -6)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -4)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 8), (12, -8), (18, 2)] := by
  change add (mul [(1, -4)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 2, word := 0x9248000, codes := codes, equations := [equation] }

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
      x (colour (k := 2) 0x9248000 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern001

#print axioms Pattern001.checked
#print axioms Pattern001.target_value
#print axioms Pattern001.forced

namespace Pattern002

private abbrev tbl := table 5 2 0x9208200
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (12, 8), (18, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, 1), (12, -1), (18, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, 2), (12, -7), (18, 5), (27, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -3), (18, 5), (27, -1)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, -3)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 9), (18, -15), (27, 3)] := by
  change add (mul [(1, -3)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 3)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 6), (12, -12)] := by
  change add (mul [(1, 3)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 4)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 10), (12, -16), (18, 4)] := by
  change add (mul [(1, 4)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 6)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 2, word := 0x9208200, codes := codes, equations := [equation] }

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
      x (colour (k := 2) 0x9208200 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern002

#print axioms Pattern002.checked
#print axioms Pattern002.target_value
#print axioms Pattern002.forced

namespace Pattern003

private abbrev tbl := table 5 2 0x1248200
private def codes : List Nat := [0x3214210, 0x4214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -4), (12, 5)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -2), (12, 6)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, 5)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -10), (12, 30)] := by
  change add (mul [(1, 5)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -6)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 14)] := by
  change add (mul [(1, -6)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 14, nonzeroFactors := [(0, 0), (0, 0), (0, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((14 : Int) ≠ 0) && isZero (sub
    (mul (constant 14) (mul target (product primeKey [(0, 0), (0, 0), (0, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 2, word := 0x1248200, codes := codes, equations := [equation] }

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
      x (colour (k := 2) 0x1248200 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern003

#print axioms Pattern003.checked
#print axioms Pattern003.target_value
#print axioms Pattern003.forced

namespace Pattern004

private abbrev tbl := table 5 2 0x9248200
private def codes : List Nat := [0x3214210, 0x4214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -1), (12, 2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -2), (12, 6)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -2), (12, 6)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -3)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 1)] := by
  change add (mul [(1, -3)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 1, nonzeroFactors := [(0, 0), (0, 0), (0, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((1 : Int) ≠ 0) && isZero (sub
    (mul (constant 1) (mul target (product primeKey [(0, 0), (0, 0), (0, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 2, word := 0x9248200, codes := codes, equations := [equation] }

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
      x (colour (k := 2) 0x9248200 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern004

#print axioms Pattern004.checked
#print axioms Pattern004.target_value
#print axioms Pattern004.forced

namespace Pattern005

private abbrev tbl := table 5 2 0x9209200
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, 6), (27, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 2), (18, -2), (27, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -2), (12, 4), (18, 4), (27, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, -2), (12, 4), (27, -1)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, 4)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -8), (12, 16), (27, -4)] := by
  change add (mul [(1, 4)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -5)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 2), (12, -4), (18, -20), (27, 6)] := by
  change add (mul [(1, -5)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 2), (18, -24), (27, 8)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 4)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 2)] := by
  change add (mul [(1, 4)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 2, word := 0x9209200, codes := codes, equations := [equation] }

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
      x (colour (k := 2) 0x9209200 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern005

#print axioms Pattern005.checked
#print axioms Pattern005.target_value
#print axioms Pattern005.forced

namespace Pattern006

private abbrev tbl := table 5 3 0x12489200
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x4214310, 0x3214320, 0x4214320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(30, 8), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(30, 1), (45, 1), (75, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -2), (18, 4), (20, 1), (27, -4), (30, 2), (45, 5), (50, -2), (75, -4), (125, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, 2), (45, 2), (50, -1), (75, -3), (125, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, 1), (30, -2), (45, 3), (50, -2), (75, -2), (125, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(20, -2), (30, 4), (45, -2), (50, 4), (75, 2), (125, -2)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, -7)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(20, 14), (30, -28), (45, 14), (50, -28), (75, -14), (125, 14)] := by
  change add (mul [(1, -7)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -8)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(20, 6), (30, -12), (45, -10), (50, -12), (75, 2), (125, 6)] := by
  change add (mul [(1, -8)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(20, 6), (30, -16), (45, -14), (50, -10), (75, 8), (125, 4)] := by
  change add (mul [(1, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -4)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 8), (18, -16), (20, 2), (27, 16), (30, -24), (45, -34), (50, -2), (75, 24)] := by
  change add (mul [(1, -4)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 4)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 2), (30, -8), (45, -18), (50, -2), (75, 16)] := by
  change add (mul [(1, 4)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 16)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 2), (30, 8), (45, -2), (50, -2)] := by
  change add (mul [(1, 16)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12489200, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12489200 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern006

#print axioms Pattern006.checked
#print axioms Pattern006.target_value
#print axioms Pattern006.forced

namespace Pattern007

private abbrev tbl := table 5 3 0xa491200
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310, 0x4314310, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (30, 8), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -5), (30, 6), (45, 2), (75, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (30, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (18, 3), (30, 1), (45, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -2), (20, -2), (30, 10), (75, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, 1), (18, -6), (20, -2), (30, 10), (75, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 1), (18, -6), (20, -2), (30, 10), (75, -2)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 1), (18, -4)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 3), (18, -10), (30, -2), (45, 4)] := by
  change add (mul [(1, -2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 3), (18, -6), (30, -4), (45, 4)] := by
  change add (mul [(1, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 3), (18, 4), (30, -16), (75, 4)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 3)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0xa491200, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0xa491200 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern007

#print axioms Pattern007.checked
#print axioms Pattern007.target_value
#print axioms Pattern007.forced

namespace Pattern008

private abbrev tbl := table 5 3 0x1128a200
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(30, 8), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(30, 4), (45, 1), (50, -3), (75, -2), (125, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (20, -2), (30, 10), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, 4), (27, -1), (30, -5), (75, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, 1), (20, -1), (27, 1), (30, 1), (45, -5), (50, 2), (75, 3), (125, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, 4), (27, -1), (30, -5), (45, 2), (50, 2), (75, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, 3), (20, 1), (30, -8), (45, 2), (50, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(12, -2), (18, 5), (20, 1), (27, -3), (30, 1), (45, 3), (50, -2), (75, -3), (125, 1)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, -6)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(12, 12), (18, -30), (20, -6), (27, 18), (30, -6), (45, -18), (50, 12), (75, 18), (125, -6)] := by
  change add (mul [(1, -6)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -12)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, 12), (18, -66), (20, -18), (27, 18), (30, 90), (45, -42), (75, 18), (125, -6)] := by
  change add (mul [(1, -12)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 15)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 12), (18, -6), (20, -18), (27, 3), (30, 15), (45, -12), (50, 30), (75, 3), (125, -6)] := by
  change add (mul [(1, 15)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -3)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 18), (18, -18), (20, -18), (27, 15), (30, 3), (45, -24), (50, 30), (75, 9), (125, -6)] := by
  change add (mul [(1, -3)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -10)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 18), (18, -28), (20, -8), (27, 5), (30, -7), (45, 26), (50, 10), (75, -21), (125, 4)] := by
  change add (mul [(1, -10)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 5)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 18), (18, -8), (20, -8), (30, -32), (45, 26), (50, 10), (75, -16), (125, 4)] := by
  change add (mul [(1, 5)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -4)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 18), (30, -72), (45, 26), (50, 10), (75, -8), (125, 4)] := by
  change add (mul [(1, -4)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -4)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 18), (30, -88), (45, 22), (50, 22)] := by
  change add (mul [(1, -4)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 11)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 18)] := by
  change add (mul [(1, 11)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x1128a200, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x1128a200 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern008

#print axioms Pattern008.checked
#print axioms Pattern008.target_value
#print axioms Pattern008.forced

namespace Pattern009

private abbrev tbl := table 5 3 0xa252200
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (30, 8), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, 2), (30, -5), (50, 4), (75, 1), (125, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (20, -2), (30, 10), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, -5), (50, 4), (75, 1), (125, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 1), (18, -4), (20, -2), (30, 7), (50, 1), (75, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -3), (30, 4), (45, 1), (75, -1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, 1), (18, -1), (30, -6), (45, 1), (50, 3), (75, 2), (125, -1)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, 1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 1), (18, -1), (30, -6), (45, 1), (50, 3), (75, 2), (125, -1)] := by
  change add (mul [(1, 1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 1), (18, 2), (30, -10), (50, 3), (75, 3), (125, -1)] := by
  change add (mul [(1, -1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 2), (18, -2), (20, -2), (30, -3), (50, 4), (75, 1), (125, -1)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 2), (18, -2), (20, -2), (30, 7), (50, -4), (75, -1), (125, 1)] := by
  change add (mul [(1, -2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 2), (30, -3), (50, -4), (75, 1), (125, 1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 2), (18, 2), (30, -8), (75, 2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0xa252200, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0xa252200 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern009

#print axioms Pattern009.checked
#print axioms Pattern009.target_value
#print axioms Pattern009.forced

namespace Pattern010

private abbrev tbl := table 5 3 0x9452200
private def codes : List Nat := [0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(50, 1)] := by decide +kernel

private def tail_1 : List (Nat × Poly) := []
private theorem value_1 : weighted bank tail_1 = [] := rfl
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(50, 1)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 1, nonzeroFactors := [(0, 0), (2, 0), (2, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((1 : Int) ≠ 0) && isZero (sub
    (mul (constant 1) (mul target (product primeKey [(0, 0), (2, 0), (2, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x9452200, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x9452200 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern010

#print axioms Pattern010.checked
#print axioms Pattern010.target_value
#print axioms Pattern010.forced

namespace Pattern011

private abbrev tbl := table 5 2 0x1040
private def codes : List Nat := [0x4214210, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, 6), (18, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, 1)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 2)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 6)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 2, word := 0x1040, codes := codes, equations := [equation] }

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
      x (colour (k := 2) 0x1040 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern011

#print axioms Pattern011.checked
#print axioms Pattern011.target_value
#print axioms Pattern011.forced

namespace Pattern012

private abbrev tbl := table 5 3 0x12481040
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (18, 6), (20, 4), (27, -4), (45, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 2), (18, -1), (27, -1), (30, -1), (45, 3), (75, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (30, 8), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, 2), (18, -3), (20, -4), (27, 1), (30, 1), (45, 1), (50, 2), (75, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (20, 4), (30, 3), (45, 1), (50, -5), (75, -1), (125, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(8, -2), (20, 4), (30, 6), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -1), (18, 2), (20, 1), (27, -1), (30, 3), (50, -2), (75, -2), (125, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(20, 4), (30, -1), (45, -1), (50, -5), (75, 1), (125, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(20, -2), (30, 4), (45, -2), (50, 4), (75, 2), (125, -2)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, 5)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(20, -10), (30, 20), (45, -10), (50, 20), (75, 10), (125, -10)] := by
  change add (mul [(1, 5)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -1)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(20, -14), (30, 21), (45, -9), (50, 25), (75, 9), (125, -11)] := by
  change add (mul [(1, -1)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 10)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, -10), (18, 20), (20, -4), (27, -10), (30, 51), (45, -9), (50, 5), (75, -11), (125, -1)] := by
  change add (mul [(1, 10)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 10)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, -20), (12, -10), (18, 20), (20, 36), (27, -10), (30, 111), (45, -29), (50, -15), (75, -11), (125, -1)] := by
  change add (mul [(1, 10)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, -20), (12, -12), (18, 20), (20, 40), (27, -10), (30, 114), (45, -28), (50, -20), (75, -12)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 7)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -6), (12, -12), (18, -1), (20, 12), (27, -3), (30, 121), (45, -21), (50, -6), (75, -19)] := by
  change add (mul [(1, 7)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -14)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -6), (12, -12), (18, 27), (20, 12), (27, -3), (30, 9), (45, -21), (50, -6), (75, 9)] := by
  change add (mul [(1, -14)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 9)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -6), (12, 6), (18, 18), (20, 12), (27, -12), (45, 6), (50, -6)] := by
  change add (mul [(1, 9)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 3, word := 0x12481040, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12481040 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern012

#print axioms Pattern012.checked
#print axioms Pattern012.target_value
#print axioms Pattern012.forced

namespace Pattern013

private abbrev tbl := table 5 3 0x12489040
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -2), (30, 6), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, 1), (27, -1), (45, 2), (75, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (30, 8), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -1), (30, -4), (45, 2), (50, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -2), (30, 7), (45, 1), (50, -4), (75, -2), (125, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -2), (20, -2), (30, 10), (75, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -1), (18, 2), (27, -1), (30, 3), (45, 1), (50, -1), (75, -3), (125, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(30, 3), (45, -1), (50, -4), (125, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(12, 1), (18, -2), (20, -2), (27, 1), (30, 3), (45, -3), (50, 3), (75, 1), (125, -1)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, -5)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(12, -5), (18, 10), (20, 10), (27, -5), (30, -15), (45, 15), (50, -15), (75, -5), (125, 5)] := by
  change add (mul [(1, -5)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, 7)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, -5), (18, 10), (20, 10), (27, -5), (30, 6), (45, 8), (50, -43), (75, -5), (125, 12)] := by
  change add (mul [(1, 7)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -3)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, -2), (18, 4), (20, 10), (27, -2), (30, -3), (45, 5), (50, -40), (75, 4), (125, 9)] := by
  change add (mul [(1, -3)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 5)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, -2), (18, -6), (27, -2), (30, 47), (45, 5), (50, -40), (75, -6), (125, 9)] := by
  change add (mul [(1, 5)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -9)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -2), (18, 12), (27, -2), (30, -16), (45, -4), (50, -4), (75, 12)] := by
  change add (mul [(1, -9)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -4)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -6), (18, 16), (27, -2), (45, -12), (50, -8), (75, 12)] := by
  change add (mul [(1, -4)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 3)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -6), (18, 10), (27, -2), (30, 24), (45, -12), (50, -8), (75, 6)] := by
  change add (mul [(1, 3)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 6)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -6), (18, 16), (27, -8), (30, 24), (50, -8)] := by
  change add (mul [(1, 6)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -4)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2)] := by
  change add (mul [(1, -4)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12489040, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12489040 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern013

#print axioms Pattern013.checked
#print axioms Pattern013.target_value
#print axioms Pattern013.forced

namespace Pattern014

private abbrev tbl := table 5 3 0x12411040
private def codes : List Nat := [0x3214210, 0x4214210, 0x3214310, 0x4314310, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, 1), (27, -1), (45, 2), (75, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, 1), (12, -1), (18, 1), (20, -3), (27, 1), (30, -2), (45, -3), (50, 3), (75, 3), (125, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, -2), (12, 2), (18, -2), (20, 4), (30, 4), (50, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -1), (30, -2), (45, -1), (50, 2), (75, 2), (125, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(20, 2), (30, 4), (45, 2), (50, -4), (75, -4), (125, 2)] := by
  change add (mul [(1, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, 2), (12, -2), (18, 2), (20, -2), (45, 2), (50, -2), (75, -4), (125, 2)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 4), (12, -4), (18, 4), (20, -8), (27, 2), (30, -4), (45, -4), (50, 4), (75, 2)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 4), (27, 2), (45, -4), (75, 2)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 3, word := 0x12411040, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12411040 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern014

#print axioms Pattern014.checked
#print axioms Pattern014.target_value
#print axioms Pattern014.forced

namespace Pattern015

private abbrev tbl := table 5 3 0x2491040
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -4), (27, -1), (30, 6), (45, 2), (75, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (30, 8), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -3), (27, 1), (45, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 2), (30, -2), (45, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(8, -2), (20, 4), (30, 6), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(8, -2), (18, -4), (20, 4), (27, 1), (30, 6), (45, -2), (50, -2)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(8, 4), (18, 8), (20, -8), (27, -2), (30, -12), (45, 4), (50, 4)] := by
  change add (mul [(1, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, 8), (27, -2)] := by
  change add (mul [(1, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 4), (18, 8), (27, -2), (30, -4), (45, 2)] := by
  change add (mul [(1, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 4), (18, 2), (30, -4), (45, 4)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 3)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 4), (18, -4), (30, 20), (45, 4), (75, -6)] := by
  change add (mul [(1, 3)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -4)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 20), (18, -4), (27, 4), (30, -4), (45, -4), (75, 2)] := by
  change add (mul [(1, -4)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 18)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x2491040, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x2491040 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern015

#print axioms Pattern015.checked
#print axioms Pattern015.target_value
#print axioms Pattern015.forced

end Erdos132.FiveCatalogueGram
