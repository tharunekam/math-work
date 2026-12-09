import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern048

private abbrev tbl := table 5 4 0x116d2240
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x4214310, 0x4314310, 0x3214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (45, -2), (70, 6), (98, -2), (105, 2), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (30, 7), (42, -2), (45, -1), (50, -3), (75, -2), (98, 2), (105, 2), (125, 1), (245, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (20, -2), (30, 6), (42, 4), (70, 2), (75, -2), (98, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (18, 2), (20, -1), (27, -1), (28, 2), (30, 1), (42, -3), (50, 1), (63, 3), (70, 3), (75, -1), (98, -3), (105, 2), (147, -3), (175, -1), (343, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -2), (30, 4), (45, -2), (70, 2), (105, 6), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -1), (18, 2), (20, -1), (27, -1), (28, 2), (30, 3), (42, -3), (45, -2), (50, -1), (63, 3), (70, 3), (75, 1), (98, -3), (105, 2), (147, -3), (175, -1), (343, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(20, -2), (30, 5), (45, 1), (50, -1), (63, -2), (70, 2), (75, -4), (125, 1), (147, 2), (245, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(20, -2), (27, -2), (30, 6), (50, -2), (63, 4), (70, 2), (147, -2)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 1)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(20, -2), (27, -2), (30, 6), (50, -2), (63, 4), (70, 2), (147, -2)] := by
  change add (mul [(1, 1)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(20, -6), (27, -2), (30, 16), (45, 2), (50, -4), (70, 6), (75, -8), (125, 2), (147, 2), (245, -2)] := by
  change add (mul [(1, 2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, -1), (18, 2), (20, -7), (27, -3), (28, 2), (30, 19), (42, -3), (50, -5), (63, 3), (70, 9), (75, -7), (98, -3), (105, 2), (125, 2), (147, -1), (175, -1), (245, -2), (343, 1)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -1), (18, 2), (20, -9), (27, -3), (28, 2), (30, 23), (42, -3), (45, -2), (50, -5), (63, 3), (70, 11), (75, -7), (98, -3), (105, 8), (125, 2), (147, -3), (175, -3), (245, -2), (343, 1)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, -8), (27, -2), (30, 22), (45, -2), (50, -6), (70, 8), (75, -6), (105, 6), (125, 2), (175, -2), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, 2), (20, -6), (27, -2), (30, 16), (42, -4), (45, -2), (50, -6), (70, 6), (75, -4), (98, 2), (105, 6), (125, 2), (175, -2), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 2), (20, -2), (27, -2), (30, 2), (70, 6), (98, -2), (105, 2), (175, -2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(18, 2), (27, -2), (30, -2), (45, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 0), (0, 2), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 0), (0, 2), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x116d2240, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x116d2240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern048

#print axioms Pattern048.checked
#print axioms Pattern048.target_value
#print axioms Pattern048.forced

namespace Pattern049

private abbrev tbl := table 5 4 0x136d2240
private def codes : List Nat := [0x3214210, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (45, -2), (50, -3), (70, 3), (75, -1), (105, 3), (125, 1), (175, -1), (245, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (30, 4), (45, -2), (50, -1), (70, 3), (75, -3), (105, 3), (125, 1), (175, -1), (245, -1)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, -2), (30, 4), (45, -2), (50, -1), (70, 3), (75, -3), (105, 3), (125, 1), (175, -1), (245, -1)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(50, 2), (75, -2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (2, 0), (0, 2)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (2, 0), (0, 2)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x136d2240, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x136d2240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern049

#print axioms Pattern049.checked
#print axioms Pattern049.target_value
#print axioms Pattern049.forced

namespace Pattern050

private abbrev tbl := table 5 4 0xa69a240
private def codes : List Nat := [0x4314310, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 2), (27, -2), (30, 2), (42, 2), (45, 2), (63, 2), (75, -2), (105, 2), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 2), (27, -2), (30, 2), (42, 2), (45, -1), (63, 2), (75, -2), (105, 2), (147, -2)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 2), (18, -2), (27, 2), (30, -2), (42, -2), (45, 1), (63, -2), (75, 2), (105, -2), (147, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(45, 3)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 3, nonzeroFactors := [(1, 0), (1, 0), (2, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((3 : Int) ≠ 0) && isZero (sub
    (mul (constant 3) (mul target (product primeKey [(1, 0), (1, 0), (2, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0xa69a240, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0xa69a240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern050

#print axioms Pattern050.checked
#print axioms Pattern050.target_value
#print axioms Pattern050.forced

namespace Pattern051

private abbrev tbl := table 5 4 0x136da240
private def codes : List Nat := [0x3213210, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (45, -2), (70, 4), (75, -2), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (30, 4), (45, -2), (50, -2), (70, 4), (105, 4), (245, -2)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 2), (30, -4), (45, 2), (50, 2), (70, -4), (105, -4), (245, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(50, 2), (75, -2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (2, 0), (0, 2)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (2, 0), (0, 2)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x136da240, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x136da240 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern051

#print axioms Pattern051.checked
#print axioms Pattern051.target_value
#print axioms Pattern051.forced

namespace Pattern052

private abbrev tbl := table 5 3 0x11488440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (12, 4), (18, -2), (20, 2), (30, 4), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -2), (12, 3), (18, 2), (30, -4), (50, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -2), (12, 2), (18, -2), (20, 4), (30, 4), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -3), (18, 6), (20, 2), (30, -6)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -3), (18, 2), (20, 4), (30, 2), (50, -4)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -9)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 27), (18, -18), (20, -36), (30, -18), (50, 36)] := by
  change add (mul [(1, -9)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 9)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 36), (20, -18), (30, -72), (50, 36)] := by
  change add (mul [(1, 9)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -2), (12, 2), (18, 34), (20, -14), (30, -68), (50, 34)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -10)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 18), (12, -28), (18, 14), (20, -14), (30, -28), (50, 14)] := by
  change add (mul [(1, -10)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 7)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 4)] := by
  change add (mul [(1, 7)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x11488440, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x11488440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern052

#print axioms Pattern052.checked
#print axioms Pattern052.target_value
#print axioms Pattern052.forced

namespace Pattern053

private abbrev tbl := table 5 3 0x2081440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, 8), (27, -4)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -4), (18, 3), (27, -1), (30, 4), (45, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (30, 8), (45, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -3), (27, 1), (45, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 1), (18, -1), (30, -1), (45, 2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 4)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 4), (18, -4), (30, -4), (45, 8)] := by
  change add (mul [(1, 4)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -7)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 4), (18, 17), (27, -7), (30, -4), (45, 1)] := by
  change add (mul [(1, -7)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, 17), (27, -7), (30, 12), (45, -3)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 12), (18, 8), (27, -4)] := by
  change add (mul [(1, -3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 12)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x2081440, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x2081440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern053

#print axioms Pattern053.checked
#print axioms Pattern053.target_value
#print axioms Pattern053.forced

namespace Pattern054

private abbrev tbl := table 5 3 0x10481440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (18, 6), (20, 4), (27, -4), (45, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, 2), (12, -1), (18, 3), (20, -4), (27, -1), (30, 1), (45, -1), (50, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -2), (20, 4), (30, 6), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 5), (18, -3), (27, 1), (30, -5), (45, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(8, -1), (12, 1), (18, -1), (20, 5), (30, -1), (45, 2), (50, -4)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (30, 8), (45, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(8, -1), (12, 4), (18, -2), (20, 2), (27, -1), (30, -3), (45, 4), (50, -1), (75, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(12, 2), (20, 3), (30, -5), (45, -1), (50, -3), (75, 3)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, -3)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, -6), (20, -9), (30, 15), (45, 3), (50, 9), (75, -9)] := by
  change add (mul [(1, -3)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -9)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(8, 9), (12, -42), (18, 18), (20, -27), (27, 9), (30, 42), (45, -33), (50, 18)] := by
  change add (mul [(1, -9)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 11)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, 9), (12, -64), (18, 18), (20, -27), (27, 9), (30, 130), (45, -55), (50, 18)] := by
  change add (mul [(1, 11)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 3)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, 6), (12, -61), (18, 15), (20, -12), (27, 9), (30, 127), (45, -49), (50, 6)] := by
  change add (mul [(1, 3)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 15)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, 6), (12, 14), (18, -30), (20, -12), (27, 24), (30, 52), (45, -34), (50, 6)] := by
  change add (mul [(1, 15)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -8)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 22), (12, 14), (18, -30), (20, -44), (27, 24), (30, 4), (45, -18), (50, 22)] := by
  change add (mul [(1, -8)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -4)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 14), (12, 18), (18, -42), (20, -28), (27, 28), (45, -14), (50, 14)] := by
  change add (mul [(1, -4)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 7)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 18)] := by
  change add (mul [(1, 7)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x10481440, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x10481440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern054

#print axioms Pattern054.checked
#print axioms Pattern054.target_value
#print axioms Pattern054.forced

namespace Pattern055

private abbrev tbl := table 5 3 0x11481440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (18, 6), (20, 4), (27, -4), (45, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, 2), (20, -2), (30, -1), (45, -1), (50, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (30, 10), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, 2), (30, -5), (45, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(8, -1), (20, 5), (30, -1), (45, 2), (50, -4)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (30, 8), (45, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(8, -1), (12, 1), (18, 4), (20, 2), (27, -4), (30, -4), (45, 5), (50, -1), (75, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(8, -1), (12, 1), (18, 2), (20, 4), (30, -4), (45, -3), (50, -3), (75, 3)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(12, -1), (18, 2), (30, 3), (45, -5), (75, 2)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, 4)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(12, -4), (18, 8), (30, 12), (45, -20), (75, 8)] := by
  change add (mul [(1, 4)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -1)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(8, 1), (12, -5), (18, 6), (20, -4), (30, 16), (45, -17), (50, 3), (75, 5)] := by
  change add (mul [(1, -1)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 5)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(8, -4), (18, 26), (20, 6), (27, -20), (30, -4), (45, 8), (50, -2)] := by
  change add (mul [(1, 5)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, -4), (12, -4), (18, 26), (20, 6), (27, -20), (30, 12), (45, 4), (50, -2)] := by
  change add (mul [(1, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 4)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, -8), (12, -4), (18, 26), (20, 26), (27, -20), (30, 8), (45, 12), (50, -18)] := by
  change add (mul [(1, 4)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -8), (12, -5), (18, 24), (20, 26), (27, -20), (30, 13), (45, 11), (50, -18)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -8), (12, -3), (18, 24), (20, 26), (27, -20), (30, 3), (45, 13), (50, -16)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -8), (18, 30), (20, 20), (27, -20), (45, 10), (50, -10)] := by
  change add (mul [(1, 3)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 3, word := 0x11481440, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x11481440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern055

#print axioms Pattern055.checked
#print axioms Pattern055.target_value
#print axioms Pattern055.forced

namespace Pattern056

private abbrev tbl := table 5 3 0x12449440
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -2), (30, 6), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 2), (30, 4), (45, -2), (50, -2), (75, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (27, 2), (45, -2), (50, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -2), (30, 6), (45, 2), (50, -3), (75, -3), (125, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -2), (27, -2), (30, 6), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(45, -2), (50, 1), (75, 3), (125, -1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, 2), (45, -2), (50, -3), (75, 2)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(20, -2), (30, 4), (45, -2), (50, 2), (75, -1)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, -1)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(20, 2), (30, -4), (45, 2), (50, -2), (75, 1)] := by
  change add (mul [(1, -1)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 3)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(20, 2), (30, 2), (45, -4), (50, -11), (75, 7)] := by
  change add (mul [(1, 3)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(20, 2), (30, 2), (50, -13), (75, 1), (125, 2)] := by
  change add (mul [(1, -2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(27, -2), (30, 8), (45, 4), (50, -13), (75, -1), (125, 2)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 4), (27, -2), (30, -4), (50, -7), (75, 5)] := by
  change add (mul [(1, -2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 5)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, -6), (27, 8), (30, -4), (45, -10), (50, -2), (75, 5)] := by
  change add (mul [(1, 5)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -5)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 10), (18, -16), (27, 8), (30, -24), (50, 8)] := by
  change add (mul [(1, -5)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 3, word := 0x12449440, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12449440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern056

#print axioms Pattern056.checked
#print axioms Pattern056.target_value
#print axioms Pattern056.forced

namespace Pattern057

private abbrev tbl := table 5 3 0x12289440
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 8), (27, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 4), (27, -1)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 4), (18, -8), (27, 2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 3, word := 0x12289440, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12289440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern057

#print axioms Pattern057.checked
#print axioms Pattern057.target_value
#print axioms Pattern057.forced

namespace Pattern058

private abbrev tbl := table 5 3 0x11489440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -2), (30, 6), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 6), (27, -1), (30, -4), (50, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (30, 10), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -2), (18, 5), (20, 2), (30, -6)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (18, 1), (20, 2), (30, 4), (50, -4)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -2), (20, -2), (30, 8)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -2), (18, 5), (20, 2), (27, -3), (30, -2), (45, 3), (50, -2)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 4), (18, -10), (20, -4), (27, 6), (30, 4), (45, -6), (50, 4)] := by
  change add (mul [(1, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 28)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 4), (18, -66), (20, -60), (27, 6), (30, 228), (45, -6), (50, 4)] := by
  change add (mul [(1, 28)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -68)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 140), (18, -134), (20, -196), (27, 6), (30, -44), (45, -6), (50, 276)] := by
  change add (mul [(1, -68)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 98)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -56), (18, 356), (27, 6), (30, -632), (45, -6), (50, 276)] := by
  change add (mul [(1, 98)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -3)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -50), (18, 356), (27, 6), (30, -662), (50, 282)] := by
  change add (mul [(1, -3)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -92)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 134), (18, -196), (27, 98), (30, -294), (50, 98)] := by
  change add (mul [(1, -92)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 49)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 36)] := by
  change add (mul [(1, 49)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 36, nonzeroFactors := [(0, 0), (0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((36 : Int) ≠ 0) && isZero (sub
    (mul (constant 36) (mul target (product primeKey [(0, 0), (0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x11489440, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x11489440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern058

#print axioms Pattern058.checked
#print axioms Pattern058.target_value
#print axioms Pattern058.forced

namespace Pattern059

private abbrev tbl := table 5 3 0xa489440
private def codes : List Nat := [0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, -1), (30, 5), (45, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (30, 8), (45, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -1), (18, -2), (20, 1), (30, 3), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (20, 1), (30, 5), (50, -4)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (30, 8), (50, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -1), (18, 1), (20, 1), (30, 3), (45, -1), (50, -3), (75, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -1), (20, 1), (30, 3), (45, -2), (50, -4), (75, 2)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, 1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, -1), (20, 1), (30, 3), (45, -2), (50, -4), (75, 2)] := by
  change add (mul [(1, 1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 1), (18, -2), (20, -1), (30, -3), (50, 2)] := by
  change add (mul [(1, -2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -1), (18, -2), (20, -1), (30, 5)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, -2), (20, -2), (50, 4)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -2), (18, -6), (30, 6)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -8), (18, -6), (30, 30), (45, -6)] := by
  change add (mul [(1, 3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -6)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 4)] := by
  change add (mul [(1, -6)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0xa489440, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0xa489440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern059

#print axioms Pattern059.checked
#print axioms Pattern059.target_value
#print axioms Pattern059.forced

namespace Pattern060

private abbrev tbl := table 5 3 0x12489440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -2), (30, 6), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 3), (27, -1), (30, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (30, 8), (45, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (18, 1), (20, 1), (30, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (18, -1), (20, 1), (30, 6), (50, -4)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -2), (20, -2), (30, 8)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -1), (18, 2), (20, 1), (27, -1), (45, 1), (50, -1)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, -4)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 4), (18, -8), (20, -4), (27, 4), (45, -4), (50, 4)] := by
  change add (mul [(1, -4)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 3)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 4), (18, -14), (20, -10), (27, 4), (30, 24), (45, -4), (50, 4)] := by
  change add (mul [(1, 3)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 6), (18, -12), (20, -12), (27, 4), (30, 12), (45, -4), (50, 12)] := by
  change add (mul [(1, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 12)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -6), (27, 4), (30, -12), (45, -4), (50, 12)] := by
  change add (mul [(1, 12)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -2), (27, 4), (30, -28), (50, 12)] := by
  change add (mul [(1, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -8)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 14), (18, -24), (27, 12), (30, -36), (50, 12)] := by
  change add (mul [(1, -8)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 6)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2)] := by
  change add (mul [(1, 6)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12489440, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12489440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern060

#print axioms Pattern060.checked
#print axioms Pattern060.target_value
#print axioms Pattern060.forced

namespace Pattern061

private abbrev tbl := table 5 3 0x12211440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x3214320, 0x4214320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -2), (30, 6), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, 3), (20, -2), (27, -1), (30, -2), (50, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -2), (20, 4), (30, 6), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, 1), (12, -2), (20, -3), (27, 1), (30, 3), (45, -3), (50, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(8, 1), (12, -3), (18, -1), (20, -2), (30, 6)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(8, 1), (12, -1), (18, 1), (20, -2), (30, -4), (50, 4)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, -2), (20, -2), (30, 8)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, 23)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(18, -46), (20, -46), (30, 184)] := by
  change add (mul [(1, 23)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 23)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, 23), (12, -23), (18, -23), (20, -92), (30, 92), (50, 92)] := by
  change add (mul [(1, 23)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -47)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, -24), (12, 118), (18, 24), (20, 2), (30, -190), (50, 92)] := by
  change add (mul [(1, -47)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 10)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -14), (12, 98), (18, 24), (20, -28), (27, 10), (30, -160), (45, -30), (50, 112)] := by
  change add (mul [(1, 10)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -15)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 16), (12, 98), (18, 24), (20, -88), (27, 10), (30, -250), (50, 142)] := by
  change add (mul [(1, -15)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -44)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 16), (12, 54), (18, -108), (27, 54), (30, -162), (50, 54)] := by
  change add (mul [(1, -44)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 27)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 16)] := by
  change add (mul [(1, 27)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 16, nonzeroFactors := [(0, 0), (0, 0), (0, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((16 : Int) ≠ 0) && isZero (sub
    (mul (constant 16) (mul target (product primeKey [(0, 0), (0, 0), (0, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x12211440, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12211440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern061

#print axioms Pattern061.checked
#print axioms Pattern061.target_value
#print axioms Pattern061.forced

namespace Pattern062

private abbrev tbl := table 5 3 0x2411440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -5), (18, 4), (27, -1), (30, 4), (45, -2), (75, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -2), (20, 4), (30, 6), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, 1), (12, -3), (18, 1), (20, -3), (27, 1), (30, 2), (45, -3), (50, 3), (75, 1), (125, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(8, 2), (12, -2), (20, -3), (30, 6), (45, 1), (75, -4), (125, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(8, -2), (12, 4), (18, -2), (50, 6), (75, 2), (125, -4)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(8, 1), (12, -1), (18, 3), (20, -3), (27, -1), (30, -2), (45, -1), (50, 3), (75, 3), (125, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(8, 3), (12, -2), (18, 1), (20, -6), (45, -2), (50, 3), (75, 2)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, -4)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(8, -12), (12, 8), (18, -4), (20, 24), (45, 8), (50, -12), (75, -8)] := by
  change add (mul [(1, -4)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 10)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(8, -2), (12, -2), (18, 26), (20, -6), (27, -10), (30, -20), (45, -2), (50, 18), (75, 22), (125, -10)] := by
  change add (mul [(1, 10)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -3)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, 4), (12, -14), (18, 32), (20, -6), (27, -10), (30, -20), (45, -2), (75, 16), (125, 2)] := by
  change add (mul [(1, -3)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, 8), (12, -18), (18, 32), (20, -12), (27, -10), (30, -8), (75, 8), (125, 4)] := by
  change add (mul [(1, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 4)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, 12), (12, -30), (18, 36), (20, -24), (27, -6), (45, -12), (50, 12), (75, 12)] := by
  change add (mul [(1, 4)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 6)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -30), (18, 36), (27, -6), (30, 36), (45, -24), (75, 12)] := by
  change add (mul [(1, 6)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -10)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 20), (18, -4), (27, 4), (30, -4), (45, -4), (75, 2)] := by
  change add (mul [(1, -10)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 3, word := 0x2411440, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x2411440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern062

#print axioms Pattern062.checked
#print axioms Pattern062.target_value
#print axioms Pattern062.forced

namespace Pattern063

private abbrev tbl := table 5 3 0x12411440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -4), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 3), (27, -1), (45, -1), (75, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -2), (20, 4), (30, 6), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, 1), (12, -2), (18, 2), (20, -3), (27, 1), (45, -4), (50, 3), (75, 2), (125, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (20, 1), (30, 5), (45, 1), (50, -2), (75, -3), (125, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -2), (20, -2), (30, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(8, 1), (12, -2), (18, 2), (20, -3), (27, -1), (50, 3), (75, 2), (125, -1)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, -3)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(8, -3), (12, 6), (18, -6), (20, 9), (27, 3), (50, -9), (75, -6), (125, 3)] := by
  change add (mul [(1, -3)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 5)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, -3), (12, 6), (18, -16), (20, -1), (27, 3), (30, 30), (50, 11), (75, -6), (125, -7)] := by
  change add (mul [(1, 5)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, -3), (12, 2), (18, -16), (20, 1), (27, 3), (30, 40), (45, 2), (50, 7), (75, -12), (125, -5)] := by
  change add (mul [(1, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -5)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -8), (12, 12), (18, -26), (20, 16), (27, -2), (30, 40), (45, 22), (50, -8), (75, -22)] := by
  change add (mul [(1, -5)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -4)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 12), (18, -26), (27, -2), (30, 16), (45, 30), (75, -22)] := by
  change add (mul [(1, -4)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 14)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -2), (18, 16), (27, -16), (30, 16), (45, 16), (75, -8)] := by
  change add (mul [(1, 14)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -4)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 6)] := by
  change add (mul [(1, -4)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12411440, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12411440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern063

#print axioms Pattern063.checked
#print axioms Pattern063.target_value
#print axioms Pattern063.forced

end Erdos132.FiveCatalogueGram
