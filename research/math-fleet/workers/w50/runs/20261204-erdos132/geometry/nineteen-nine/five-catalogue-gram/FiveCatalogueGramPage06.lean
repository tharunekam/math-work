import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern096

private abbrev tbl := table 5 4 0x1265b440
private def codes : List Nat := [0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (28, -2), (30, 4), (42, 2), (50, -2), (70, 6), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (30, 2), (42, -3), (45, -1), (63, 1), (70, 2), (245, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (18, -2), (20, -1), (27, -1), (30, 3), (42, -2), (45, 2), (50, -1), (63, 2), (70, 3), (75, -1), (105, -1), (175, 1), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, 2), (20, -2), (27, -4), (30, 2), (42, -2), (45, 4), (63, 2), (70, 4), (75, -2), (105, 2), (245, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -2), (30, 4), (42, -2), (45, -2), (70, 4), (105, 4), (245, -2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(20, -2), (30, 4), (42, -2), (45, -2), (70, 4), (105, 4), (245, -2)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, -2), (27, 4), (30, 2), (45, -6), (63, -2), (75, 2), (105, 2)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 2), (18, -6), (20, -2), (27, 2), (30, 8), (42, -4), (45, -2), (50, -2), (63, 2), (70, 6), (175, 2), (245, -4)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, -2), (30, 4), (42, 2), (50, -2), (70, 2), (175, 2), (245, -2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 4, word := 0x1265b440, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1265b440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern096

#print axioms Pattern096.checked
#print axioms Pattern096.target_value
#print axioms Pattern096.forced

namespace Pattern097

private abbrev tbl := table 5 3 0x12491408
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (20, -2), (30, 10), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, -2), (20, -1), (30, 3)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, 2), (30, -3), (50, -1), (75, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (20, 1), (30, 3), (50, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (18, 1), (20, 1), (30, 1), (45, -1), (50, -1), (75, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, 1), (20, 2), (30, -5), (45, -1), (50, -2), (75, 4)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, 1), (20, 2), (30, -5), (45, -1), (50, -2), (75, 4)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 1), (20, 1), (30, -6), (50, -1), (75, 3)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 3), (20, -1), (30, -12), (50, 3), (75, 3)] := by
  change add (mul [(1, -2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 3)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 3), (20, 5), (30, -21), (75, 6)] := by
  change add (mul [(1, 3)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 6), (20, 8), (30, -30), (75, 6)] := by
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
  { palette := 3, word := 0x12491408, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12491408 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern097

#print axioms Pattern097.checked
#print axioms Pattern097.target_value
#print axioms Pattern097.forced

namespace Pattern098

private abbrev tbl := table 5 4 0x1b691408
private def codes : List Nat := [0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, 1), (18, -2), (20, -1), (30, 3), (50, -1), (70, 3), (98, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (28, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, 2), (30, -1), (42, -2), (50, -3), (75, 1), (98, 2), (125, 1), (175, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (20, 1), (30, 1), (42, 2), (50, -1), (70, 1), (98, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -2), (50, 4), (70, 6), (98, -2), (125, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -1), (18, 1), (20, 1), (42, 1), (45, -1), (50, -1), (70, -2), (75, 1), (98, 2), (175, 1), (245, -1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, 1), (28, 2), (30, -2), (42, -3), (45, -1), (50, 1), (70, -3), (75, 2), (105, 2), (125, -1), (175, 2), (245, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(12, 1), (20, -1), (30, -2), (42, -3), (50, 2), (70, 2), (75, 1), (98, 2), (105, 1), (125, -1), (245, -1)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, 2), (20, -2), (30, -4), (42, -6), (50, 4), (70, 4), (75, 2), (98, 4), (105, 2), (125, -2), (245, -2)] := by
  change add (mul [(1, 2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 2), (18, -1), (20, -2), (28, -2), (30, -2), (42, -3), (45, 1), (50, 3), (70, 7), (98, 4), (125, -1), (175, -2), (245, -1)] := by
  change add (mul [(1, -1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 1), (20, -1), (28, -2), (30, -2), (42, -2), (50, 2), (70, 5), (75, 1), (98, 6), (125, -1), (175, -1), (245, -2)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 1), (20, 1), (28, -2), (30, -2), (42, -2), (50, -2), (70, -1), (75, 1), (98, 8), (125, 1), (175, -1), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -1), (20, 3), (28, -2), (42, 2), (50, -4), (70, 1), (75, 1), (98, 4), (125, 1), (175, -1), (245, -2)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -1), (20, 1), (28, -2), (30, 1), (42, 4), (50, -1), (70, 1), (98, 2), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -1), (18, 2), (20, 1), (30, -3), (50, 1), (70, -3), (98, 4), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(98, 2), (245, -2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(3, 0), (3, 0), (0, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(3, 0), (3, 0), (0, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b691408, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b691408 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern098

#print axioms Pattern098.checked
#print axioms Pattern098.target_value
#print axioms Pattern098.forced

namespace Pattern099

private abbrev tbl := table 5 4 0x136d1408
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (20, -2), (30, 6), (42, 4), (70, 2), (75, -2), (98, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, -2), (20, 1), (28, -2), (30, -4), (42, 7), (50, -1), (70, 2), (75, 2), (98, -1), (105, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (28, -2), (30, 2), (42, 6), (75, -2), (105, 4), (147, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, 2), (30, -5), (42, 2), (50, -3), (70, 4), (75, 2), (98, -2), (105, -1), (125, 1), (175, -2), (245, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -2), (50, 4), (70, 6), (98, -2), (125, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -1), (18, 1), (20, -1), (28, 2), (30, 5), (42, -4), (45, -2), (50, -1), (63, 1), (70, 1), (75, -1), (98, -1), (105, 4), (147, -2), (175, 1), (245, -2), (343, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, 1), (28, 2), (30, -2), (42, -3), (45, -2), (50, 1), (63, 1), (70, -3), (75, 1), (105, 5), (125, -1), (147, -2), (175, 3), (245, -3), (343, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(12, 1), (20, 1), (28, -2), (30, -6), (42, 1), (50, -1), (70, 8), (75, 2), (98, -1), (175, -2)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, 2), (20, 2), (28, -4), (30, -12), (42, 2), (50, -2), (70, 16), (75, 4), (98, -2), (175, -4)] := by
  change add (mul [(1, 2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 2), (18, 1), (20, 2), (28, -2), (30, -14), (42, -1), (45, -2), (50, -1), (63, 1), (70, 13), (75, 5), (98, -2), (105, 5), (125, -1), (147, -2), (175, -1), (245, -3), (343, 1)] := by
  change add (mul [(1, 1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 3), (20, 3), (28, -4), (30, -19), (42, 3), (70, 12), (75, 6), (98, -1), (105, 1), (125, -1), (175, -2), (245, -1)] := by
  change add (mul [(1, -1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 3), (20, 5), (28, -4), (30, -19), (42, 3), (50, -4), (70, 6), (75, 6), (98, 1), (105, 1), (125, 1), (175, -2), (245, -1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 3), (20, 3), (28, -4), (30, -14), (42, 1), (50, -1), (70, 2), (75, 4), (98, 3), (105, 2), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 3), (18, 2), (20, 3), (28, -2), (30, -16), (42, -5), (50, -1), (70, 2), (75, 6), (98, 3), (105, -2), (147, 2), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 2), (18, 4), (20, 2), (30, -12), (42, -12), (75, 4), (98, 4), (147, 2), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2), (20, -2), (42, -4), (70, 4), (147, 2), (245, -2)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 4), (0, 4), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 4), (0, 4), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x136d1408, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x136d1408 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern099

#print axioms Pattern099.checked
#print axioms Pattern099.target_value
#print axioms Pattern099.forced

namespace Pattern100

private abbrev tbl := table 5 3 0x12488048
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -2), (30, 6), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -3), (18, 4), (20, 2), (27, -1), (30, 1), (45, -1), (50, -2), (75, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -2), (20, 4), (30, 6), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, 1), (12, -4), (18, 3), (20, -1), (30, 1), (45, -2), (50, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (20, 1), (30, 8), (45, -1), (50, -5), (75, -1), (125, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -2), (20, -2), (30, 10), (75, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(20, -1), (30, 6), (45, -1), (50, -1), (75, -3), (125, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(8, 1), (12, -3), (18, 3), (27, -1), (45, 2), (50, -2), (75, -2), (125, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(8, 1), (12, -3), (18, 3), (20, -2), (27, -1), (30, -2), (45, 2), (50, 4), (125, -1)] := by decide +kernel
private theorem minor_9 : bank.getD 9 [] = [(20, -2), (30, 4), (45, -2), (50, 2), (75, 4), (125, -2)] := by decide +kernel

private def tail_10 : List (Nat × Poly) := []
private theorem value_10 : weighted bank tail_10 = [] := rfl
private def tail_9 : List (Nat × Poly) := (9, [(1, 1)]) :: tail_10
private theorem value_9 : weighted bank tail_9 = [(20, -2), (30, 4), (45, -2), (50, 2), (75, 4), (125, -2)] := by
  change add (mul [(1, 1)] (bank.getD 9 [])) (weighted bank tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List (Nat × Poly) := (8, [(1, -7)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(8, -7), (12, 21), (18, -21), (20, 12), (27, 7), (30, 18), (45, -16), (50, -26), (75, 4), (125, 5)] := by
  change add (mul [(1, -7)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, 6)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(8, -1), (12, 3), (18, -3), (20, 12), (27, 1), (30, 18), (45, -4), (50, -38), (75, -8), (125, 11)] := by
  change add (mul [(1, 6)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -3)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(8, -1), (12, 3), (18, -3), (20, 15), (27, 1), (45, -1), (50, -35), (75, 1), (125, 8)] := by
  change add (mul [(1, -3)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 8)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, -1), (12, 3), (18, -19), (20, -1), (27, 1), (30, 80), (45, -1), (50, -35), (75, -15), (125, 8)] := by
  change add (mul [(1, 8)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -8)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, -1), (12, 19), (18, -19), (20, -9), (27, 1), (30, 16), (45, 7), (50, 5), (75, -7)] := by
  change add (mul [(1, -8)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 15), (18, -16), (20, -10), (27, 1), (30, 17), (45, 5), (50, 6), (75, -7)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 2), (12, 15), (18, -16), (20, -14), (27, 1), (30, 11), (45, 7), (50, 8), (75, -7)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 7)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 2), (12, -6), (18, 12), (27, -6), (30, 18), (50, -6)] := by
  change add (mul [(1, 7)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -3)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(8, 2)] := by
  change add (mul [(1, -3)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12488048, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12488048 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern100

#print axioms Pattern100.checked
#print axioms Pattern100.target_value
#print axioms Pattern100.forced

namespace Pattern101

private abbrev tbl := table 5 3 0x12480248
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x4214310, 0x3214320, 0x4214320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(30, 8), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(30, 3), (45, -1), (50, -2), (75, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (30, 10), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -2), (20, 1), (30, 8), (45, -1), (50, -4), (75, -2), (125, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, 4), (50, -1), (75, -3), (125, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(30, 2), (50, -1), (75, -3), (125, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(75, 6), (125, -2)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, -1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(75, -6), (125, 2)] := by
  change add (mul [(1, -1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -5)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(30, -10), (50, 5), (75, 9), (125, -3)] := by
  change add (mul [(1, -5)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, -6), (50, 4), (75, 6), (125, -2)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -4), (20, 2), (30, 10), (45, -2), (50, -4), (75, 2)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 2), (30, -10), (45, 2), (75, 2)] := by
  change add (mul [(1, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 2), (30, -16), (45, 4), (50, 4)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 2)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12480248, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12480248 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern101

#print axioms Pattern101.checked
#print axioms Pattern101.target_value
#print axioms Pattern101.forced

namespace Pattern102

private abbrev tbl := table 5 3 0x9449248
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -1), (30, 2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 6)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 6), (20, 1), (30, -4)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 2), (18, -6), (20, -1), (30, 4)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, -1), (30, 4)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 1)] := by
  change add (mul [(1, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 1, nonzeroFactors := [(0, 0), (0, 0), (2, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((1 : Int) ≠ 0) && isZero (sub
    (mul (constant 1) (mul target (product primeKey [(0, 0), (0, 0), (2, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x9449248, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x9449248 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern102

#print axioms Pattern102.checked
#print axioms Pattern102.target_value
#print axioms Pattern102.forced

namespace Pattern103

private abbrev tbl := table 5 3 0xa449248
private def codes : List Nat := [0x3213210, 0x3214210, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 8), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, -4), (20, -2), (30, 8), (50, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 6)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 4), (18, -12)] := by
  change add (mul [(1, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 1), (20, 6), (30, -24), (50, 6)] := by
  change add (mul [(1, -3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 3)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 1)] := by
  change add (mul [(1, 3)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 1, nonzeroFactors := [(0, 0), (0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((1 : Int) ≠ 0) && isZero (sub
    (mul (constant 1) (mul target (product primeKey [(0, 0), (0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0xa449248, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0xa449248 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern103

#print axioms Pattern103.checked
#print axioms Pattern103.target_value
#print axioms Pattern103.forced

namespace Pattern104

private abbrev tbl := table 5 3 0x12449248
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 8), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (30, 4), (50, -2)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 2), (30, -8), (50, 4)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(50, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12449248, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12449248 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern104

#print axioms Pattern104.checked
#print axioms Pattern104.target_value
#print axioms Pattern104.forced

namespace Pattern105

private abbrev tbl := table 5 3 0x12491248
private def codes : List Nat := [0x3213210, 0x3214210, 0x4314310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (27, -2), (30, 6), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (27, -2), (30, 2), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (30, 4), (45, -2), (50, 2), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(45, 2), (50, 1), (75, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(45, -4), (50, 1), (75, 6), (125, -2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(45, -4), (50, 1), (75, 6), (125, -2)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(45, -2), (50, 2), (75, 4), (125, -2)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 2), (30, -4)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 3), (27, 2), (30, -6), (45, -4), (75, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 1)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 1, nonzeroFactors := [(0, 0), (0, 0), (2, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((1 : Int) ≠ 0) && isZero (sub
    (mul (constant 1) (mul target (product primeKey [(0, 0), (0, 0), (2, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x12491248, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12491248 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern105

#print axioms Pattern105.checked
#print axioms Pattern105.target_value
#print axioms Pattern105.forced

namespace Pattern106

private abbrev tbl := table 5 3 0x92248
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -4), (12, 4), (18, -2), (20, 4), (30, 4), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -3), (12, 2), (18, -1), (20, 2), (30, 2), (50, -1)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 6), (12, -4), (18, 2), (20, -4), (30, -4), (50, 2)] := by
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
  { palette := 3, word := 0x92248, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x92248 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern106

#print axioms Pattern106.checked
#print axioms Pattern106.target_value
#print axioms Pattern106.forced

namespace Pattern107

private abbrev tbl := table 5 3 0x12292248
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 2), (27, -2), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 2), (27, -1), (45, 2), (75, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (30, 4), (45, -2), (50, 2), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -2), (20, -2), (27, 1), (30, 2), (45, -4), (50, 2), (75, 5), (125, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -1), (27, -1), (30, 2), (45, 3), (75, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(30, -1), (45, -1), (75, 1)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(30, -2), (45, -2), (75, 2)] := by
  change add (mul [(1, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, -2), (27, -2), (30, 2), (45, 4), (75, -2)] := by
  change add (mul [(1, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -5)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -5), (18, 8), (20, 10), (27, -7), (30, -8), (45, 24), (50, -10), (75, -27), (125, 10)] := by
  change add (mul [(1, -5)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 5)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -5), (18, 8), (27, -7), (30, 12), (45, 14), (75, -7)] := by
  change add (mul [(1, 5)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -4), (18, 6), (27, -6), (30, 12), (45, 12), (75, -6)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -3)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2)] := by
  change add (mul [(1, -3)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12292248, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12292248 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern107

#print axioms Pattern107.checked
#print axioms Pattern107.target_value
#print axioms Pattern107.forced

namespace Pattern108

private abbrev tbl := table 5 4 0x11692248
private def codes : List Nat := [0x3214210, 0x4214210, 0x3214310, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -1), (18, 2), (20, 1), (27, -1), (28, -1), (45, 3), (50, -2), (63, -1), (70, 2), (75, -3), (105, 2), (125, 1), (175, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 2), (27, -2), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -1), (18, 2), (20, 1), (27, -1), (28, 1), (42, -2), (45, 3), (50, -2), (63, 1), (75, -3), (105, -2), (125, 1), (175, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (18, 2), (20, -1), (27, -1), (28, 1), (30, 2), (42, -2), (45, 1), (50, 2), (63, 1), (70, -2), (75, 1), (105, -2), (125, -1), (175, 1)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(5, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(60, -1), (90, 2), (100, -1), (135, -1), (140, 1), (150, 2), (210, -2), (225, 1), (250, 2), (315, 1), (350, -2), (375, 1), (525, -2), (625, -1), (875, 1)] := by
  change add (mul [(5, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(3, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(36, -1), (54, 2), (81, -1), (84, 1), (90, 2), (100, -1), (126, -2), (135, 2), (140, 1), (189, 1), (210, -2), (225, -2), (250, 2), (315, -1), (350, -2), (375, 2), (525, -1), (625, -1), (875, 1)] := by
  change add (mul [(3, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(5, -1), (7, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(36, -1), (54, 2), (60, 2), (81, -1), (84, -1), (100, -1), (135, 4), (140, 1), (150, -4), (189, -1), (210, 2), (225, -6), (250, 2), (315, 3), (350, -2), (375, 4), (525, -3), (625, -1), (875, 1)] := by
  change add (mul [(5, -1), (7, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(3, -1), (5, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(90, 2), (150, -2)] := by
  change add (mul [(3, -1), (5, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0), (2, 0), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0), (2, 0), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x11692248, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x11692248 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern108

#print axioms Pattern108.checked
#print axioms Pattern108.target_value
#print axioms Pattern108.forced

namespace Pattern109

private abbrev tbl := table 5 4 0x13692248
private def codes : List Nat := [0x3213210, 0x3214210, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (63, -2), (70, 4), (98, -2), (105, 4), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, 1), (28, -2), (30, -2), (42, 4), (45, 1), (50, -2), (63, -2), (70, 4), (75, -2), (98, -2), (105, 4), (125, 1), (175, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (30, 4), (45, -2), (50, 2), (75, 4), (125, -2)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 2), (30, -4), (45, 2), (50, -2), (75, -4), (125, 2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, 4), (42, -8), (50, 2), (63, 4), (70, -8), (98, 4), (105, -8), (175, 4)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(50, 2)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 4, word := 0x13692248, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x13692248 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern109

#print axioms Pattern109.checked
#print axioms Pattern109.target_value
#print axioms Pattern109.forced

namespace Pattern110

private abbrev tbl := table 5 4 0x1b692248
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (63, -2), (70, 4), (98, -2), (105, 4), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -1), (42, 2), (63, -1), (70, 2), (98, -2), (105, 2), (175, -1)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, 2), (42, -4), (63, 2), (70, -4), (98, 4), (105, -4), (175, 2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(98, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 4, word := 0x1b692248, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b692248 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern110

#print axioms Pattern110.checked
#print axioms Pattern110.target_value
#print axioms Pattern110.forced

namespace Pattern111

private abbrev tbl := table 5 4 0x1b4d2248
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -1), (30, 2), (45, -1), (50, 1), (70, -1), (75, 1), (105, 1), (175, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (42, 4), (63, -2), (70, 2), (75, -2), (105, 6), (245, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, 1), (28, -2), (30, -2), (42, 4), (45, 1), (63, -2), (75, -2), (105, 4), (245, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(50, -1), (70, 2), (75, 3), (105, -2), (175, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(70, -1), (75, 2), (105, -3), (245, 1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(70, 1), (75, -2), (105, 3), (245, -1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(50, -1), (70, 3), (75, 1), (105, 1), (175, -1), (245, -1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 1), (28, -2), (30, -2), (42, 4), (45, 1), (50, -1), (63, -2), (70, 3), (75, -1), (105, 5), (175, -1), (245, -2)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 1), (30, -2), (45, 1), (50, -1), (70, 1), (75, 1), (105, -1), (175, -1)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(75, 2), (175, -2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (2, 0), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (2, 0), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b4d2248, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b4d2248 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern111

#print axioms Pattern111.checked
#print axioms Pattern111.target_value
#print axioms Pattern111.forced

end Erdos132.FiveCatalogueGram
