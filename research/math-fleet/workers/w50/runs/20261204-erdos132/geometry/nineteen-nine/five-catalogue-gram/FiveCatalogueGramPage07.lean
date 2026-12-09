import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern112

private abbrev tbl := table 5 3 0x9449448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 8), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (30, 1), (50, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 4), (27, -2), (30, 2), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -2), (18, 4), (20, 1), (27, -2), (45, 5), (50, -2), (75, -4), (125, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, 4), (45, -4), (50, -3), (75, 5), (125, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(50, -1), (75, -1), (125, 1)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, 15)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(50, -15), (75, -15), (125, 15)] := by
  change add (mul [(1, 15)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -5)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, -20), (45, 20), (75, -40), (125, 20)] := by
  change add (mul [(1, -5)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -20)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 40), (18, -80), (20, -20), (27, 40), (30, -20), (45, -80), (50, 40), (75, 40)] := by
  change add (mul [(1, -20)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 20)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, -20), (30, 20), (50, 40)] := by
  change add (mul [(1, 20)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -36)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 16), (30, -16), (50, 4)] := by
  change add (mul [(1, -36)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 12)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 12, nonzeroFactors := [(0, 0), (0, 0), (2, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((12 : Int) ≠ 0) && isZero (sub
    (mul (constant 12) (mul target (product primeKey [(0, 0), (0, 0), (2, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x9449448, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x9449448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern112

#print axioms Pattern112.checked
#print axioms Pattern112.target_value
#print axioms Pattern112.forced

namespace Pattern113

private abbrev tbl := table 5 3 0x12489448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 8), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (30, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (20, -2), (30, 8)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -2), (20, -1), (30, 8), (50, -4)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 2), (20, 1), (30, -8), (50, 4)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, -1), (50, 4)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -8)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 7), (30, -16), (50, 4)] := by
  change add (mul [(1, -8)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 3)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12489448, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12489448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern113

#print axioms Pattern113.checked
#print axioms Pattern113.target_value
#print axioms Pattern113.forced

namespace Pattern114

private abbrev tbl := table 5 4 0x9689448
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -1), (70, 2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (30, 8), (50, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (28, 1), (30, 8), (50, -2), (70, -4)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 2), (28, -1), (30, -8), (50, 2), (70, 4)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, -1), (70, 4)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(28, 1)] := by
  change add (mul [(1, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 1, nonzeroFactors := [(0, 0), (0, 0), (3, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((1 : Int) ≠ 0) && isZero (sub
    (mul (constant 1) (mul target (product primeKey [(0, 0), (0, 0), (3, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x9689448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x9689448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern114

#print axioms Pattern114.checked
#print axioms Pattern114.target_value
#print axioms Pattern114.forced

namespace Pattern115

private abbrev tbl := table 5 4 0x12689448
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 8), (98, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -1), (42, 2)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -4)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, 4), (42, -8)] := by
  change add (mul [(1, -4)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(28, 2), (98, -2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (3, 0), (0, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (3, 0), (0, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x12689448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x12689448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern115

#print axioms Pattern115.checked
#print axioms Pattern115.target_value
#print axioms Pattern115.forced

namespace Pattern116

private abbrev tbl := table 5 5 0x1a8c9448
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(44, -2), (66, 8), (242, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (28, 1), (30, 4), (42, -4), (44, -1), (66, 2), (110, -1), (154, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -1), (28, 1), (30, 4), (42, -4), (44, 1), (66, -2), (110, -1), (154, 1)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, -2), (28, 2), (30, 8), (42, -8), (44, 2), (66, -4), (110, -2), (154, 2)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(44, 4), (66, -8)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(44, 2), (242, -2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (4, 0), (0, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (4, 0), (0, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x1a8c9448, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x1a8c9448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern116

#print axioms Pattern116.checked
#print axioms Pattern116.target_value
#print axioms Pattern116.forced

namespace Pattern117

private abbrev tbl := table 5 3 0x91448
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -3), (12, 1), (18, -1), (20, 3), (30, 2), (50, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -4), (12, 4), (18, -2), (20, 4), (30, 4), (50, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -3), (12, 3), (18, -1), (20, 1), (30, 2), (50, -1)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 3), (12, -3), (18, 1), (20, -1), (30, -2), (50, 1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -1), (12, 1), (18, -1), (20, 3), (30, 2), (50, -1)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 3, word := 0x91448, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x91448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern117

#print axioms Pattern117.checked
#print axioms Pattern117.target_value
#print axioms Pattern117.forced

namespace Pattern118

private abbrev tbl := table 5 3 0x12291448
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -2), (30, 2), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 1), (30, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (18, -2), (27, 1), (45, -2), (75, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, 1), (27, -1), (45, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, 1), (27, 1), (30, -2), (45, -5), (75, 4)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, 1), (27, 1), (30, -2), (45, -5), (75, 4)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -3)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, -2), (27, 4), (30, -2), (45, -8), (75, 4)] := by
  change add (mul [(1, -3)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 4)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 4), (18, -10), (27, 8), (30, -2), (45, -16), (75, 8)] := by
  change add (mul [(1, 4)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -6)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 10), (18, -16), (27, 8), (30, -8), (45, -16), (75, 8)] := by
  change add (mul [(1, -6)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 3, word := 0x12291448, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12291448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern118

#print axioms Pattern118.checked
#print axioms Pattern118.target_value
#print axioms Pattern118.forced

namespace Pattern119

private abbrev tbl := table 5 3 0x11491448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (27, -2), (30, 6), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 2), (30, -1), (50, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (30, 8), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (18, 1), (20, 2), (45, 1), (50, -3), (75, -2), (125, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (30, 5), (50, -3)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (30, 2), (45, -2), (50, 4), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(27, -2), (30, 3), (45, 4), (50, -2), (75, -3), (125, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, 2), (30, -3), (45, -4), (75, 5), (125, -1)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 7)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(18, 14), (30, -21), (45, -28), (75, 35), (125, -7)] := by
  change add (mul [(1, 7)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -21)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(18, 14), (27, 42), (30, -84), (45, -112), (50, 42), (75, 98), (125, -28)] := by
  change add (mul [(1, -21)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -7)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, 14), (20, 14), (27, 42), (30, -98), (45, -98), (50, 14), (75, 70), (125, -14)] := by
  change add (mul [(1, -7)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -18)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 18), (18, 14), (20, 14), (27, 42), (30, -188), (45, -98), (50, 68), (75, 70), (125, -14)] := by
  change add (mul [(1, -18)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 14)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 4), (18, 28), (20, 42), (27, 42), (30, -188), (45, -84), (50, 26), (75, 42)] := by
  change add (mul [(1, 14)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 6)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -8), (18, 28), (20, 42), (27, 42), (30, -140), (45, -84), (50, 14), (75, 42)] := by
  change add (mul [(1, 6)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -14)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 6), (20, 42), (27, 42), (30, -126), (45, -84), (75, 42)] := by
  change add (mul [(1, -14)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 21)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 6)] := by
  change add (mul [(1, 21)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x11491448, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x11491448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern119

#print axioms Pattern119.checked
#print axioms Pattern119.target_value
#print axioms Pattern119.forced

namespace Pattern120

private abbrev tbl := table 5 3 0xa491448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (27, -2), (30, 6), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, -5), (20, -2), (30, 7)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (20, -2), (30, 8)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -4), (27, 1), (30, 4), (45, -2), (50, -2), (75, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (18, 1), (30, 3), (50, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(27, 2), (30, 3), (45, -5), (50, -2), (75, 3)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, -1), (27, 1), (30, 2), (45, -5), (50, -2), (75, 4)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(18, 2), (27, -2), (30, -4), (45, 10), (50, 4), (75, -8)] := by
  change add (mul [(1, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 6)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, 2), (27, 10), (30, 14), (45, -20), (50, -8), (75, 10)] := by
  change add (mul [(1, 6)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -12)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 12), (18, -10), (27, 10), (30, -22), (45, -20), (50, 16), (75, 10)] := by
  change add (mul [(1, -12)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 8)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 20), (18, -42), (27, 18), (30, 10), (45, -36), (75, 18)] := by
  change add (mul [(1, 8)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 20), (18, -40), (20, 2), (27, 18), (30, 2), (45, -36), (75, 18)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -8)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 12), (20, 18), (27, 18), (30, -54), (45, -36), (75, 18)] := by
  change add (mul [(1, -8)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 3, word := 0xa491448, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0xa491448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern120

#print axioms Pattern120.checked
#print axioms Pattern120.target_value
#print axioms Pattern120.forced

namespace Pattern121

private abbrev tbl := table 5 3 0x12491448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (27, -2), (30, 6), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -1), (20, -1), (30, 3)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (20, -2), (30, 8)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -1), (20, 1), (27, 1), (45, -2), (50, -1), (75, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -1), (20, -1), (30, 5), (50, -2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, 1), (20, 1), (30, -5), (50, 2)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, -1), (20, 3), (27, 2), (30, -5), (45, -4), (75, 2)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, -3), (20, 1), (27, 2), (30, 3), (45, -4), (75, 2)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 4), (27, 2), (30, -6), (45, -4), (75, 2)] := by
  change add (mul [(1, -3)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 3, word := 0x12491448, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12491448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern121

#print axioms Pattern121.checked
#print axioms Pattern121.target_value
#print axioms Pattern121.forced

namespace Pattern122

private abbrev tbl := table 5 4 0x1b691448
private def codes : List Nat := [0x3214210, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -1), (28, -1), (30, 2), (42, 1), (50, -1), (70, 3), (98, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -1), (28, -1), (30, 2), (42, 3), (50, -1), (70, 1), (98, -2)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, -1), (28, -1), (30, 2), (42, 3), (50, -1), (70, 1), (98, -2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(42, 2), (70, -2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 4, word := 0x1b691448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b691448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern122

#print axioms Pattern122.checked
#print axioms Pattern122.target_value
#print axioms Pattern122.forced

namespace Pattern123

private abbrev tbl := table 5 4 0xb459448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (27, -2), (30, 6), (50, -2), (63, 4), (70, 2), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, -5), (20, -1), (27, 2), (28, -1), (30, 4), (42, 4), (45, -2), (50, 1), (63, -2), (70, -3), (98, 1), (105, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(27, -2), (28, -2), (42, 6), (45, 4), (70, 2), (75, -2), (98, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -4), (20, 1), (27, 3), (28, -1), (30, 1), (42, 2), (45, -2), (50, -1), (63, -5), (70, -2), (75, 1), (98, 2), (105, 1), (147, 3), (175, -1), (245, 1), (343, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (18, 4), (20, 1), (27, -3), (28, -1), (30, -2), (42, -1), (45, 5), (50, -2), (63, 2), (70, 2), (75, -3), (98, 1), (105, -1), (125, 1), (147, -1), (175, -1), (245, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(27, 2), (30, 3), (45, -5), (50, -3), (63, -4), (70, 1), (75, 4), (105, 2), (125, -1), (147, 2), (175, 1), (245, -1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, -1), (27, 3), (30, 2), (45, -5), (50, -1), (63, -5), (70, -2), (75, 1), (98, 1), (105, 3), (125, 1), (147, 3), (175, -2), (245, 2), (343, -1)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(3, 4)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(54, -4), (81, 12), (90, 8), (135, -20), (150, -4), (189, -20), (210, -8), (225, 4), (294, 4), (315, 12), (375, 4), (441, 12), (525, -8), (735, 8), (1029, -4)] := by
  change add (mul [(3, 4)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(3, -4)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(54, -4), (81, 4), (90, -4), (150, 8), (189, -4), (210, -12), (225, -12), (294, 4), (315, 4), (375, 8), (441, 4), (525, -12), (735, 12), (1029, -4)] := by
  change add (mul [(3, -4)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(24, -2), (36, 8), (40, 2), (54, -10), (56, -2), (60, -4), (81, 4), (84, -2), (90, 6), (100, -4), (126, 4), (140, 4), (150, 2), (189, -4), (196, 2), (210, -14), (225, -12), (250, 2), (294, 2), (315, 4), (350, -2), (375, 8), (441, 4), (490, 2), (525, -12), (735, 12), (1029, -4)] := by
  change add (mul [(2, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, 3)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(24, 1), (36, -4), (40, 5), (54, -1), (56, -5), (60, -1), (81, 4), (84, 4), (100, -7), (126, -11), (140, -2), (150, 5), (189, -4), (196, 8), (210, -11), (225, -12), (250, 2), (294, 11), (315, 4), (350, -5), (375, 8), (441, 4), (490, 5), (525, -12), (686, -3), (735, 12), (1029, -4)] := by
  change add (mul [(2, 3)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, 2), (3, 2), (5, 4), (7, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(24, 1), (36, -4), (40, 5), (54, -5), (56, -9), (60, -1), (84, 12), (90, 8), (100, -7), (126, 1), (140, -6), (150, 1), (196, 8), (210, 17), (250, 2), (294, -5), (315, -4), (350, 3), (441, 4), (490, -7), (525, -8), (686, 1), (735, 12), (1029, -4)] := by
  change add (mul [(2, 2), (3, 2), (5, 4), (7, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, -1), (3, -1), (7, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(40, 6), (54, -2), (56, -8), (60, -4), (81, -2), (84, 8), (90, 6), (100, -8), (126, 4), (135, 2), (140, -2), (196, 8), (210, 14), (250, 2), (294, -10), (315, -4), (350, 2), (441, 6), (490, -4), (525, -8), (735, 10), (1029, -4)] := by
  change add (mul [(2, -1), (3, -1), (7, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, -1), (3, -1), (5, 1), (7, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(40, 8), (56, -8), (60, -8), (84, 8), (100, -8), (150, 8), (196, 8), (294, -8), (350, 8), (490, -8), (525, -8), (735, 8)] := by
  change add (mul [(2, -1), (3, -1), (5, 1), (7, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 8, nonzeroFactors := [(0, 2), (0, 3), (0, 4), (2, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((8 : Int) ≠ 0) && isZero (sub
    (mul (constant 8) (mul target (product primeKey [(0, 2), (0, 3), (0, 4), (2, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0xb459448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0xb459448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern123

#print axioms Pattern123.checked
#print axioms Pattern123.target_value
#print axioms Pattern123.forced

namespace Pattern124

private abbrev tbl := table 5 4 0xa659448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(27, -2), (28, -2), (42, 6), (63, 4), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, -5), (20, -1), (27, 2), (28, -1), (30, 4), (42, 4), (45, -2), (63, -2), (70, -1), (105, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (27, -2), (30, 6), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -4), (20, -1), (27, 3), (28, 1), (30, 3), (45, -2), (63, -5), (98, -1), (105, 3), (147, 2), (245, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (18, 4), (20, -1), (27, -3), (28, 1), (42, -3), (45, 5), (50, 1), (63, 2), (75, -2), (105, -3), (175, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (18, 4), (27, -2), (70, 2), (105, 6), (175, -2), (245, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(27, 2), (42, 3), (45, -2), (63, -7), (70, -1), (98, -1), (105, 6), (147, 2), (245, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, -1), (27, 3), (30, 1), (42, 1), (45, -8), (63, -2), (70, -2), (75, 2), (105, 5)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(18, -2), (27, 2), (30, 3), (45, -7), (50, -1), (70, 1), (75, 2), (105, 6), (175, -1), (245, -2)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, 4)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(18, -8), (27, 8), (30, 12), (45, -28), (50, -4), (70, 4), (75, 8), (105, 24), (175, -4), (245, -8)] := by
  change add (mul [(1, 4)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -3)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(18, -5), (27, -1), (30, 9), (42, -3), (45, -4), (50, -4), (63, 6), (70, 10), (75, 2), (105, 9), (175, -4), (245, -8)] := by
  change add (mul [(1, -3)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 3)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(18, -5), (27, 5), (30, 9), (42, 6), (45, -10), (50, -4), (63, -15), (70, 7), (75, 2), (98, -3), (105, 27), (147, 6), (175, -4), (245, -11)] := by
  change add (mul [(1, 3)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 4), (18, -13), (27, 9), (30, 9), (42, 6), (45, -10), (50, -4), (63, -15), (70, 3), (75, 2), (98, -3), (105, 15), (147, 6), (245, -7)] := by
  change add (mul [(1, -2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 2), (18, -5), (20, -2), (27, 3), (28, 2), (30, 9), (50, -2), (63, -11), (70, 3), (75, -2), (98, -3), (105, 9), (147, 6), (175, 2), (245, -7)] := by
  change add (mul [(1, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -5)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -3), (18, 15), (20, 3), (27, -12), (28, -3), (30, -6), (45, 10), (50, -2), (63, 14), (70, 3), (75, -2), (98, 2), (105, -6), (147, -4), (175, 2), (245, -2)] := by
  change add (mul [(1, -5)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -3), (18, 15), (20, 5), (27, -10), (28, -3), (30, -12), (45, 6), (50, -2), (63, 14), (70, 3), (98, 2), (105, -6), (147, -4), (175, 2), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 2), (27, -4), (28, -6), (42, 12), (50, -2), (63, 8), (98, 2), (147, -4), (175, 2), (245, -2)] := by
  change add (mul [(1, 3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 2), (28, -2), (50, -2), (98, 2), (175, 2), (245, -2)] := by
  change add (mul [(1, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 3), (0, 4), (2, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 3), (0, 4), (2, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0xa659448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0xa659448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern124

#print axioms Pattern124.checked
#print axioms Pattern124.target_value
#print axioms Pattern124.forced

namespace Pattern125

private abbrev tbl := table 5 4 0x1a699448
private def codes : List Nat := [0x3213210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(27, -2), (28, -2), (42, 6), (63, 4), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (20, -2), (30, 8)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -1), (20, -1), (27, 1), (28, 2), (30, 3), (42, -3), (63, -2), (70, -1), (147, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -1), (20, -1), (30, 4), (42, 1), (70, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(28, -2), (30, 2), (45, -2), (50, -2), (70, 6), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(42, 2), (45, -2), (63, 1), (70, -1), (105, 2), (147, -1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(27, 1), (30, 1), (45, -4), (63, -1), (70, -2), (105, 4)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(27, 1), (30, 1), (42, -2), (45, -3), (50, -1), (63, -2), (70, 3), (105, 5), (147, 1), (245, -2)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(27, 2), (30, 2), (42, -4), (45, -6), (50, -2), (63, -4), (70, 6), (105, 10), (147, 2), (245, -4)] := by
  change add (mul [(1, 2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(27, 1), (30, 1), (42, -4), (45, -2), (50, -2), (63, -3), (70, 8), (105, 6), (147, 2), (245, -4)] := by
  change add (mul [(1, -1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(27, 1), (30, 1), (42, -2), (45, -4), (50, -2), (63, -2), (70, 7), (105, 8), (147, 1), (245, -4)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(27, 1), (28, 4), (30, -3), (42, -2), (50, 2), (63, -2), (70, -5), (147, 1)] := by
  change add (mul [(1, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 1), (20, 1), (27, 1), (28, 4), (30, -7), (42, -3), (50, 2), (63, -2), (70, -3), (147, 1)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -3)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, 4), (20, 4), (27, -2), (28, -2), (30, -16), (42, 6), (50, 2), (63, 4), (147, -2)] := by
  change add (mul [(1, -3)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(27, -2), (28, -2), (42, 6), (50, 2), (63, 4), (147, -2)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(50, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (2, 0), (2, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (2, 0), (2, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1a699448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a699448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern125

#print axioms Pattern125.checked
#print axioms Pattern125.target_value
#print axioms Pattern125.forced

namespace Pattern126

private abbrev tbl := table 5 4 0x1a4d9448
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -1), (20, -2), (28, 1), (30, 6), (42, -3), (45, -2), (50, -1), (63, 2), (70, 1), (105, 2), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (20, -2), (30, 6), (42, 2), (75, -2), (105, 4), (147, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -1), (28, -1), (30, 2), (42, 3), (45, 1), (50, -1), (63, -1), (70, -2), (75, -2), (98, 1), (105, 3), (125, 1), (147, -1), (175, -2), (245, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(27, 1), (30, 2), (42, -1), (45, -4), (50, -2), (63, -1), (75, 3), (105, -1), (147, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(27, 1), (42, -1), (45, -3), (63, -2), (70, 3), (75, 3), (98, -1), (125, -1), (147, 3), (245, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(27, -1), (42, 1), (45, 3), (63, 2), (70, -3), (75, -3), (98, 1), (125, 1), (147, -3), (245, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(30, 2), (45, -1), (50, -2), (63, 1), (70, -3), (98, 1), (105, -1), (125, 1), (147, -1), (245, 1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, 1), (28, 1), (42, -3), (45, -2), (50, -1), (63, 2), (70, -1), (75, 2), (105, -4), (175, 2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, -1), (20, -2), (28, 1), (30, 6), (42, -1), (45, -2), (50, -1), (63, 2), (70, -1), (147, -2), (175, 2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 4, word := 0x1a4d9448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a4d9448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern126

#print axioms Pattern126.checked
#print axioms Pattern126.target_value
#print axioms Pattern126.forced

namespace Pattern127

private abbrev tbl := table 5 4 0x1b4d9448
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (27, -2), (30, 6), (50, -2), (63, 4), (70, 2), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -1), (20, -1), (30, 3), (45, -2), (50, 1), (63, 2), (70, -2), (98, 1), (105, 2), (147, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (28, -2), (30, 2), (42, 6), (75, -2), (105, 4), (147, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -1), (20, 1), (27, 1), (45, -1), (50, -1), (63, -1), (70, -1), (75, 1), (98, 1), (105, -1), (147, 1), (175, -1), (245, 2), (343, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -1), (20, 1), (28, -2), (30, 1), (42, 4), (45, 1), (50, -2), (63, -1), (70, -1), (75, -1), (98, 1), (105, 1), (125, 1), (175, -3), (245, 3), (343, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(28, -2), (42, 2), (63, -2), (70, 2), (98, 2), (105, 2), (147, 2), (175, -2), (245, 2), (343, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, 2), (45, -1), (50, -3), (70, 2), (75, 3), (105, -2), (125, -1), (175, 2), (245, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(27, 1), (30, 1), (45, -2), (50, -1), (63, -3), (70, -1), (75, 2), (105, -1), (125, 1), (147, 3), (175, -3), (245, 3), (343, -1)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(3, -8)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(81, -8), (90, -8), (135, 16), (150, 8), (189, 24), (210, 8), (225, -16), (315, 8), (375, -8), (441, -24), (525, 24), (735, -24), (1029, 8)] := by
  change add (mul [(3, -8)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(3, -8)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(81, -8), (90, -24), (135, 24), (150, 32), (189, 24), (210, -8), (225, -40), (315, 24), (441, -24), (525, 8), (735, -16), (1029, 8)] := by
  change add (mul [(3, -8)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(2, -4), (3, 24), (5, 32), (7, -16)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(56, 8), (81, -8), (84, -56), (90, -24), (126, 56), (135, 24), (140, -72), (150, 32), (189, -24), (196, 24), (210, 96), (225, -40), (294, 8), (315, 8), (350, 72), (441, 56), (490, 24), (525, 24), (686, -24), (735, 64), (875, -64), (1029, -72), (1225, 96), (1715, -96), (2401, 32)] := by
  change add (mul [(2, -4), (3, 24), (5, 32), (7, -16)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, -1), (7, 36)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(36, 1), (40, -1), (56, 10), (60, -1), (81, -8), (84, -60), (90, -25), (100, 2), (126, 21), (135, 24), (140, -35), (150, 33), (189, -24), (196, -49), (210, 131), (225, -40), (250, -1), (294, 152), (315, 44), (350, 3), (441, 20), (490, -15), (525, -12), (686, 13), (735, 100), (875, -28), (1029, -72), (1225, -12), (1715, 12), (2401, -4)] := by
  change add (mul [(2, -1), (7, 36)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, 2), (5, 4), (7, -4)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(36, -1), (40, 1), (54, 2), (56, 10), (60, -1), (81, -8), (84, -60), (90, -31), (100, 4), (126, 23), (135, 28), (140, -41), (150, 35), (189, -28), (196, -47), (210, 129), (225, -44), (250, -5), (294, 154), (315, 44), (350, 1), (375, 4), (441, 24), (490, -3), (525, -20), (686, 7), (735, 108), (875, -32), (1029, -76)] := by
  change add (mul [(2, 2), (5, 4), (7, -4)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, 5), (3, -15), (5, 2), (7, -29)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(36, -11), (40, 1), (54, 32), (60, 9), (81, -8), (90, -65), (100, 4), (126, -9), (135, 28), (140, -45), (150, 29), (189, -28), (196, 11), (210, 103), (225, -14), (250, -5), (294, -30), (315, -16), (350, 1), (441, 54), (490, -3), (525, 46), (686, 7), (735, -12), (875, -32), (1029, -18)] := by
  change add (mul [(2, 5), (3, -15), (5, 2), (7, -29)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, -11), (3, 20), (5, -7), (7, -7)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(40, 12), (54, 12), (60, -44), (81, -8), (90, 24), (126, -24), (135, -12), (140, -16), (150, 28), (189, 12), (210, 20), (250, -12), (294, 12), (315, 24), (350, 8), (490, 4), (525, 32), (735, -12), (875, -32), (1029, -4)] := by
  change add (mul [(2, -11), (3, 20), (5, -7), (7, -7)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, 6), (3, -4), (5, -6), (7, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(525, 32), (875, -32)] := by
  change add (mul [(2, 6), (3, -4), (5, -6), (7, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 32, nonzeroFactors := [(2, 0), (2, 0), (3, 0), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((32 : Int) ≠ 0) && isZero (sub
    (mul (constant 32) (mul target (product primeKey [(2, 0), (2, 0), (3, 0), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b4d9448, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b4d9448 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern127

#print axioms Pattern127.checked
#print axioms Pattern127.target_value
#print axioms Pattern127.forced

end Erdos132.FiveCatalogueGram
