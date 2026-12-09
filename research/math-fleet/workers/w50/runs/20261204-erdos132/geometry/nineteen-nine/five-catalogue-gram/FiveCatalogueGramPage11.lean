import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern176

private abbrev tbl := table 5 4 0x1b691488
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (28, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (28, -1), (30, 4), (50, -2), (70, 4), (98, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, 1), (42, -2), (70, -2), (98, 2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(28, -2), (70, 8), (98, -2)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(28, -2), (70, 8), (98, -2)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 4)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(28, 2), (42, -8), (98, 6)] := by
  change add (mul [(1, 4)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 4), (28, 4), (30, -8), (42, -8), (50, 4), (70, -8), (98, 10)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(98, 6)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 6, nonzeroFactors := [(0, 0), (3, 0), (3, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((6 : Int) ≠ 0) && isZero (sub
    (mul (constant 6) (mul target (product primeKey [(0, 0), (3, 0), (3, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b691488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b691488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern176

#print axioms Pattern176.checked
#print axioms Pattern176.target_value
#print axioms Pattern176.forced

namespace Pattern177

private abbrev tbl := table 5 4 0x1b6d1488
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (28, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (28, -1), (30, 3), (42, 1), (50, -1), (70, 2), (98, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, 1), (30, -1), (42, -1), (50, 1), (70, -2), (98, 1)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(28, 1), (30, -1), (42, -1), (50, 1), (70, -2), (98, 1)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 2), (28, 2), (30, -4), (42, -2), (50, 2), (70, -4), (98, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 4, word := 0x1b6d1488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b6d1488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern177

#print axioms Pattern177.checked
#print axioms Pattern177.target_value
#print axioms Pattern177.forced

namespace Pattern178

private abbrev tbl := table 5 4 0x1b4d9488
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (20, -2), (30, 6), (42, 2), (75, -2), (105, 4), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (20, -1), (30, 4), (50, 1), (70, -2), (75, -2), (98, 1), (105, 4), (147, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (28, -2), (30, 2), (42, 6), (75, -2), (105, 4), (147, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, 1), (28, -2), (42, 2), (50, -2), (70, 1), (98, 1), (125, 1), (175, -3), (245, 3), (343, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, 1), (50, -2), (70, 2), (75, 1), (147, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(30, 1), (42, -2), (50, -1), (70, 1), (75, 1), (105, -4), (125, 1), (147, 3), (175, -3), (245, 3), (343, -1)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, -1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(30, -1), (42, 2), (50, 1), (70, -1), (75, -1), (105, 4), (125, -1), (147, -3), (175, 3), (245, -3), (343, 1)] := by
  change add (mul [(1, -1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, -2), (42, 2), (50, 3), (70, -3), (75, -2), (105, 4), (125, -1), (147, -2), (175, 3), (245, -3), (343, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, 1), (28, -2), (30, -2), (42, 4), (50, 1), (70, -2), (75, -2), (98, 1), (105, 4), (147, -2)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, 2), (20, 1), (30, -4), (42, -2), (50, 1), (70, -2), (98, 1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 4), (20, 2), (30, -8), (42, -2), (75, 2), (105, -4), (147, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(18, 2), (30, -2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b4d9488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b4d9488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern178

#print axioms Pattern178.checked
#print axioms Pattern178.target_value
#print axioms Pattern178.forced

namespace Pattern179

private abbrev tbl := table 5 4 0x136d9488
private def codes : List Nat := [0x3214310, 0x4314310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, 1), (30, -2), (50, -1), (70, 1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (50, 2), (70, 4), (125, -2), (175, 4), (245, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(30, 1), (50, -1), (70, 1), (75, 2), (105, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, -2), (50, 1), (70, 2), (75, -2), (105, 2), (125, -2), (175, 4), (245, -2)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(30, -2), (50, 1), (70, 2), (75, -2), (105, 2), (125, -2), (175, 4), (245, -2)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(30, -1), (70, 3), (125, -2), (175, 4), (245, -2)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 2), (30, -1), (50, -2), (70, -1)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 3), (70, -3)] := by
  change add (mul [(1, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 3, nonzeroFactors := [(0, 0), (2, 0), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((3 : Int) ≠ 0) && isZero (sub
    (mul (constant 3) (mul target (product primeKey [(0, 0), (2, 0), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x136d9488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x136d9488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern179

#print axioms Pattern179.checked
#print axioms Pattern179.target_value
#print axioms Pattern179.forced

namespace Pattern180

private abbrev tbl := table 5 3 0x11482488
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (20, -2), (30, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, 1), (20, -1), (30, -3), (45, -1), (50, 3), (75, 3), (125, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (30, 6), (45, -2), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, 2), (30, 3), (50, -7), (75, -1), (125, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (20, 1), (30, 5), (50, -4), (75, -2), (125, 2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (50, 8), (125, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, 3), (45, 2), (50, -1), (75, -7), (125, 2)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(30, 1), (50, 1), (75, 1), (125, -2)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, -6)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(30, -6), (50, -6), (75, -6), (125, 12)] := by
  change add (mul [(1, -6)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(45, 4), (50, -8), (75, -20), (125, 16)] := by
  change add (mul [(1, 2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 18)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(20, -36), (45, 4), (50, 136), (75, -20), (125, -20)] := by
  change add (mul [(1, 18)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -24)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 24), (20, -60), (30, -120), (45, 4), (50, 232), (75, 28), (125, -68)] := by
  change add (mul [(1, -24)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 26)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 24), (20, -8), (30, -42), (45, 4), (50, 50), (75, 2), (125, -16)] := by
  change add (mul [(1, 26)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 7)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 10), (20, -8), (45, -10), (50, 50), (75, 30), (125, -30)] := by
  change add (mul [(1, 7)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -10)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, -10), (20, 2), (30, 30), (50, 20), (125, -10)] := by
  change add (mul [(1, -10)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -5)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 12)] := by
  change add (mul [(1, -5)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x11482488, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x11482488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern180

#print axioms Pattern180.checked
#print axioms Pattern180.target_value
#print axioms Pattern180.forced

namespace Pattern181

private abbrev tbl := table 5 4 0xb64a488
private def codes : List Nat := [0x3213210, 0x3214210, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, 2), (27, -4), (28, -2), (30, -4), (42, 4), (45, 4), (50, 2), (63, 2), (70, 4), (75, 4), (98, -2), (105, -4), (125, -4), (175, 2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (27, -3), (28, -2), (30, -6), (42, 4), (45, 2), (50, 2), (63, 2), (70, 4), (75, 5), (98, -2), (105, -4), (125, -4), (175, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 2), (27, -2), (30, 4), (45, 4), (75, -2)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 2), (18, -2), (27, 2), (30, -4), (45, -4), (75, 2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, -2), (27, 8), (28, 4), (30, 8), (42, -8), (45, -8), (50, -4), (63, -4), (70, -8), (75, -8), (98, 4), (105, 8), (125, 8), (175, -4)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(18, 2)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 4, word := 0xb64a488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0xb64a488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern181

#print axioms Pattern181.checked
#print axioms Pattern181.target_value
#print axioms Pattern181.forced

namespace Pattern182

private abbrev tbl := table 5 4 0x1368a488
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, 2), (27, -4), (28, -2), (30, -4), (42, 4), (45, 4), (50, 2), (63, 2), (70, 4), (75, 4), (98, -2), (105, -4), (125, -4), (175, 2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, 1), (20, 1), (27, -1), (28, -2), (30, -4), (42, 3), (50, -1), (63, 1), (70, 5), (75, 3), (98, -2), (105, -2), (125, -2), (175, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (42, 2), (45, -2), (70, 6), (75, 4), (98, -2), (125, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -1), (20, 1), (27, 1), (42, 1), (50, -3), (63, -1), (70, 1), (75, -3), (105, 2), (125, 2), (175, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -1), (20, -1), (30, 3), (42, 1), (45, 2), (50, 2), (70, -3), (75, -4), (125, 2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (30, 2), (45, -2), (50, 4), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(27, -1), (30, 1), (50, -1), (63, 2), (70, 1), (75, -1), (105, 1), (125, 2), (147, -1), (175, -3), (245, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(27, -1), (30, -1), (45, 4), (50, 1), (63, 2), (70, -1), (75, -3), (105, -1), (147, -1), (175, -1), (245, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(30, -2), (45, 1), (50, 1), (70, 2), (75, 3), (105, -1), (125, -4), (175, 1)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, -2)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(30, 4), (45, -2), (50, -2), (70, -4), (75, -6), (105, 2), (125, 8), (175, -2)] := by
  change add (mul [(1, -2)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, 2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(27, -2), (30, 2), (45, 6), (63, 4), (70, -6), (75, -12), (125, 8), (147, -2), (175, -4), (245, 2)] := by
  change add (mul [(1, 2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(45, 6), (50, 2), (70, -8), (75, -10), (105, -2), (125, 4), (175, 2)] := by
  change add (mul [(1, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(20, -2), (30, 2), (45, 4), (50, 6), (70, -8), (75, -6), (105, -2), (125, 2), (175, 2)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, 2), (30, -4), (42, -2), (50, 2), (70, -2), (75, 2), (105, -2), (125, -2), (175, 2)] := by
  change add (mul [(1, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, 2), (27, 2), (30, -4), (50, -4), (63, -2), (75, -4), (105, 2), (125, 2)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 2), (27, 2), (28, -2), (30, -4), (42, 2), (45, -2), (50, -4), (63, -2), (70, 6), (98, -2), (105, 2)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, -2), (27, 4), (28, 2), (30, 4), (42, -4), (45, -2), (50, -2), (63, -4), (70, -4), (75, -6), (98, 2), (105, 6), (125, 4), (175, -2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(45, 2), (63, -2), (75, -2), (105, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 0), (1, 3), (2, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 0), (1, 3), (2, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1368a488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1368a488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern182

#print axioms Pattern182.checked
#print axioms Pattern182.target_value
#print axioms Pattern182.forced

namespace Pattern183

private abbrev tbl := table 5 3 0x12052488
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214310, 0x4314310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -4), (12, 2), (20, 6), (45, -2), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -1), (12, 2), (18, 2), (27, -1), (30, -5), (50, 3), (75, 3), (125, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, 1), (12, -2), (18, 2), (20, -4), (27, -1), (30, -1), (50, 5), (75, 3), (125, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, -2), (30, 2), (45, -2), (50, 4), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(8, -1), (12, 2), (18, -2), (27, 1), (30, -1), (45, -4), (50, 3), (75, 5), (125, -2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, 1), (12, -2), (18, 2), (27, -1), (30, 1), (45, 4), (50, -3), (75, -5), (125, 2)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 3)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, 1), (12, -2), (18, 2), (20, -6), (27, -1), (30, 7), (45, -2), (50, 9), (75, 7), (125, -4)] := by
  change add (mul [(1, 3)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -3)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -2), (12, 4), (18, -4), (20, 6), (27, 2), (30, 10), (45, -2), (50, -6), (75, -2), (125, 2)] := by
  change add (mul [(1, -3)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -4), (12, 8), (20, 6), (45, -2), (75, 4), (125, -2)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 6)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12052488, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12052488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern183

#print axioms Pattern183.checked
#print axioms Pattern183.target_value
#print axioms Pattern183.forced

namespace Pattern184

private abbrev tbl := table 5 3 0x9292488
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4314310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 6), (45, -2), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, -2), (27, 1), (30, 4), (45, -4), (75, 5), (125, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (18, 1), (30, -3)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -2), (18, -2), (30, 8)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, 2), (30, -1), (45, -1), (75, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -1), (27, -1), (30, 2), (45, 5), (75, -4)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, -1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, 1), (27, 1), (30, -2), (45, -5), (75, 4)] := by
  change add (mul [(1, -1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -3)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, -5), (27, 1), (30, 1), (45, -2), (75, 1)] := by
  change add (mul [(1, -3)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 3)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -6), (18, -11), (27, 1), (30, 25), (45, -2), (75, 1)] := by
  change add (mul [(1, 3)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 9)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 3), (18, -2), (27, 1), (30, -2), (45, -2), (75, 1)] := by
  change add (mul [(1, 9)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 4), (30, -6), (45, 2), (75, -4), (125, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 3, word := 0x9292488, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x9292488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern184

#print axioms Pattern184.checked
#print axioms Pattern184.target_value
#print axioms Pattern184.forced

namespace Pattern185

private abbrev tbl := table 5 3 0x11292488
private def codes : List Nat := [0x3214310, 0x4314310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, 1), (30, 1), (50, -3)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (50, 6)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(30, 2), (50, -1), (75, -1), (125, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(50, 1), (75, 3), (125, -3)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, -3)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(50, -3), (75, -9), (125, 9)] := by
  change add (mul [(1, -3)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -9)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(30, -18), (50, 6)] := by
  change add (mul [(1, -9)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 8)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, -16), (30, -18), (50, 54)] := by
  change add (mul [(1, 8)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 18)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 2)] := by
  change add (mul [(1, 18)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x11292488, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x11292488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern185

#print axioms Pattern185.checked
#print axioms Pattern185.target_value
#print axioms Pattern185.forced

namespace Pattern186

private abbrev tbl := table 5 3 0x12292488
private def codes : List Nat := [0x3214310, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, 1), (30, -3), (50, 1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (20, -2), (30, -3), (50, 5)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (50, 6)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, -4), (50, 12)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -3), (20, 2), (30, 9), (50, -3)] := by
  change add (mul [(1, -3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 3)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 2)] := by
  change add (mul [(1, 3)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12292488, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12292488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern186

#print axioms Pattern186.checked
#print axioms Pattern186.target_value
#print axioms Pattern186.forced

namespace Pattern187

private abbrev tbl := table 5 4 0x1b292488
private def codes : List Nat := [0x3213210, 0x4214210, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 6), (45, -2), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (42, 2), (45, -2), (70, 6), (75, 4), (98, -2), (125, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (28, -2), (30, -4), (42, 1), (70, 7), (98, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(28, -2), (70, 8), (98, -2)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(28, -2), (70, 8), (98, -2)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -2), (28, 2), (30, 8), (42, -2), (70, -6), (98, 2)] := by
  change add (mul [(1, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -2), (30, 8), (45, -2), (75, 4), (125, -2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0), (2, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0), (2, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b292488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b292488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern187

#print axioms Pattern187.checked
#print axioms Pattern187.target_value
#print axioms Pattern187.forced

namespace Pattern188

private abbrev tbl := table 5 4 0x1a492488
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 2), (45, -2), (50, 4), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (28, 1), (30, 2), (42, -2), (45, -2), (50, 4), (63, 1), (70, -2), (75, 4), (105, -2), (125, -2), (175, 1)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(5, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(100, 4), (140, -2), (150, -4), (210, 4), (225, 4), (250, -8), (315, -2), (350, 4), (375, -8), (525, 4), (625, 4), (875, -2)] := by
  change add (mul [(5, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(5, 2), (7, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(210, 2)] := by
  change add (mul [(5, 2), (7, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0), (2, 0), (3, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0), (2, 0), (3, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1a492488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a492488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern188

#print axioms Pattern188.checked
#print axioms Pattern188.target_value
#print axioms Pattern188.forced

namespace Pattern189

private abbrev tbl := table 5 4 0x126d2488
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 2), (45, -2), (70, 6), (75, 4), (98, -2), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -1), (30, -2), (42, 2), (50, 2), (63, -1), (70, -1), (75, 2), (98, 1), (105, -1), (125, -2), (147, 1), (175, 2), (245, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, 1), (30, -2), (42, 1), (50, 2), (70, -2), (75, 2), (98, -1), (105, -2), (125, -2), (175, 2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, -2), (28, 1), (42, 1), (50, 4), (70, -1), (98, -2), (105, 1), (125, -2), (147, -1), (175, 4), (245, -3), (343, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -2), (50, 4), (70, 2), (125, -2), (175, 4), (245, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(42, 1), (45, -2), (63, 1), (70, 1), (75, 4), (98, -1), (105, -1), (125, -2), (147, -2), (175, 4), (245, -3), (343, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, -2), (42, 1), (50, 2), (63, 1), (70, -2), (75, 2), (105, -2), (125, -2), (147, -1), (175, 2)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(30, -2), (50, 2), (70, 1), (75, 2), (105, 1), (125, -2), (175, -2), (245, 1)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 1)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(30, -2), (50, 2), (70, 1), (75, 2), (105, 1), (125, -2), (175, -2), (245, 1)] := by
  change add (mul [(1, 1)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(30, 2), (42, -2), (50, -2), (63, -2), (70, 5), (75, -2), (105, 5), (125, 2), (147, 2), (175, -6), (245, 1)] := by
  change add (mul [(1, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(30, 2), (42, -1), (45, -2), (50, -2), (63, -1), (70, 6), (75, 2), (98, -1), (105, 4), (175, -2), (245, -2), (343, 1)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(20, -2), (30, 2), (42, -1), (45, -2), (50, 2), (63, -1), (70, 8), (75, 2), (98, -1), (105, 4), (125, -2), (175, 2), (245, -4), (343, 1)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(28, -1), (30, 2), (42, -2), (45, -2), (50, -2), (63, -1), (70, 9), (75, 2), (98, 1), (105, 3), (147, 1), (175, -2), (245, -1)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(28, 1), (30, -2), (45, -2), (50, 2), (63, -1), (70, 5), (75, 6), (98, -1), (105, -1), (125, -4), (147, 1), (175, 2), (245, -1)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, 2), (42, -2), (45, -2), (70, 6), (75, 4), (98, -2), (125, -2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(28, 4), (42, -4)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(0, 0), (3, 0), (0, 2)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(0, 0), (3, 0), (0, 2)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x126d2488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x126d2488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern189

#print axioms Pattern189.checked
#print axioms Pattern189.target_value
#print axioms Pattern189.forced

namespace Pattern190

private abbrev tbl := table 5 4 0x1a6d2488
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 2), (45, -2), (70, 6), (75, 4), (98, -2), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (45, -1), (50, 4), (70, -3), (75, 4), (98, 1), (105, -3), (125, -3), (147, 1), (175, 3), (245, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (42, 2), (50, 4), (63, -2), (105, 6), (125, -2), (147, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, -1), (28, 2), (30, -1), (50, 5), (70, -7), (75, 2), (98, 1), (105, -2), (125, -2), (175, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -1), (30, -1), (42, 2), (50, 4), (70, -2), (75, 1), (98, -1), (105, -1), (125, -3), (175, 6), (245, -4), (343, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(30, -1), (45, -1), (50, 2), (63, 2), (70, -2), (75, 5), (105, -7), (125, -2), (147, 1), (175, 2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(3, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(90, -2), (135, -2), (150, 4), (189, 4), (210, -4), (225, 10), (315, -14), (375, -4), (441, 2), (525, 4)] := by
  change add (mul [(3, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, 1), (3, -5), (5, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(40, -1), (60, 4), (84, 2), (90, 3), (100, 5), (126, -10), (135, -2), (140, -2), (150, -14), (189, 4), (196, -1), (210, 3), (225, 5), (250, -7), (294, 5), (315, -9), (350, 8), (375, 10), (441, 2), (490, -3), (525, -25), (625, 3), (686, 1), (735, 20), (875, -6), (1029, -5), (1225, 4), (1715, -1)] := by
  change add (mul [(2, 1), (3, -5), (5, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, 1), (3, 1), (5, -3)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(40, -2), (56, 2), (60, 2), (84, 4), (90, 2), (100, 13), (126, -10), (135, -2), (140, -15), (150, -4), (189, 4), (210, -6), (225, 7), (250, -24), (294, 6), (315, -11), (350, 31), (375, 2), (441, 2), (490, -6), (525, -17), (625, 9), (686, 1), (735, 20), (875, -12), (1029, -5), (1225, 4), (1715, -1)] := by
  change add (mul [(2, 1), (3, 1), (5, -3)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, -2), (3, 2), (5, 6), (7, -3)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(40, 2), (56, 2), (60, -2), (90, 2), (100, -7), (126, -2), (135, -2), (140, -9), (150, 4), (210, -6), (225, 7), (250, 4), (294, 4), (315, -11), (350, 19), (375, -2), (441, 4), (490, -6), (525, 19), (625, -3), (686, 1), (735, -10), (875, -6), (1029, 1), (1225, 4), (1715, -1)] := by
  change add (mul [(2, -2), (3, 2), (5, 6), (7, -3)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, 2), (3, -4), (5, 1), (7, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(56, 2), (60, 2), (126, -2), (135, 2), (140, -14), (150, -4), (196, 2), (225, -10), (250, 2), (294, 2), (315, 2), (350, 18), (375, 14), (490, -4), (625, -6), (735, -2)] := by
  change add (mul [(2, 2), (3, -4), (5, 1), (7, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, 1), (3, 1), (5, -3)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(60, 2), (90, -2), (140, -2), (315, 2), (490, 2), (735, -2)] := by
  change add (mul [(2, 1), (3, 1), (5, -3)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (0, 2), (0, 4), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (0, 2), (0, 4), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1a6d2488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a6d2488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern190

#print axioms Pattern190.checked
#print axioms Pattern190.target_value
#print axioms Pattern190.forced

namespace Pattern191

private abbrev tbl := table 5 4 0x1b6d2488
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 2), (45, -2), (70, 6), (75, 4), (98, -2), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -1), (30, -1), (42, 1), (45, -1), (50, 1), (70, 2), (75, 4), (98, -1), (105, -3), (125, -3), (147, 1), (175, 3), (245, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, 1), (30, -1), (50, 1), (70, -3), (75, 2), (98, 1), (105, -2), (125, -2), (175, 2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(42, 1), (45, -1), (70, -1), (75, 2), (98, 1), (125, -1), (147, -1), (175, 4), (245, -4), (343, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(42, -2), (70, 2), (98, 1), (105, 3), (175, -5), (245, 3), (343, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(42, 2), (70, -2), (98, -1), (105, -3), (175, 5), (245, -3), (343, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(42, 1), (45, 1), (70, -1), (75, -2), (98, -2), (105, -3), (125, 1), (147, 1), (175, 1), (245, 1)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(28, 1), (30, -1), (42, 1), (45, 1), (50, 1), (70, -4), (98, -1), (105, -5), (125, -1), (147, 1), (175, 3), (245, 1)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, 2), (45, 2), (70, -6), (75, -4), (105, -2), (125, 2), (245, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(42, 2), (98, -2), (105, -2), (245, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(3, 0), (0, 3), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(3, 0), (0, 3), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b6d2488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b6d2488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern191

#print axioms Pattern191.checked
#print axioms Pattern191.target_value
#print axioms Pattern191.forced

end Erdos132.FiveCatalogueGram
