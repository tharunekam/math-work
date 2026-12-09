import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern192

private abbrev tbl := table 5 4 0x1249a488
private def codes : List Nat := [0x3213210, 0x3214310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (42, 2), (50, 4), (63, -2), (105, 6), (125, -2), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, 1), (42, -1), (50, -2), (70, 1), (105, -1), (125, 1), (147, 1), (175, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(30, 1), (63, -1), (75, -1), (105, 2)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(30, 2), (63, -2), (75, -2), (105, 4)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, -2), (30, 2), (42, 2), (50, 4), (63, -2), (70, -2), (75, -2), (105, 6), (125, -2), (147, -2), (175, 2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2), (70, -2), (75, -2), (175, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 4, word := 0x1249a488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1249a488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern192

#print axioms Pattern192.checked
#print axioms Pattern192.target_value
#print axioms Pattern192.forced

namespace Pattern193

private abbrev tbl := table 5 4 0x1269a488
private def codes : List Nat := [0x3213210, 0x3214310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (30, -2), (42, 4), (50, 2), (63, -2), (70, 2), (75, 2), (105, 2), (125, -4), (175, 4), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, 1), (42, -1), (50, -1), (70, 1), (98, -1), (105, -1), (125, 1), (147, 1), (175, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(42, 1), (63, -1), (70, 1), (75, 1), (98, -1), (105, -1), (125, -1), (147, 1), (175, 1)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(42, 2), (63, -2), (70, 2), (75, 2), (98, -2), (105, -2), (125, -2), (147, 2), (175, 2)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, -2), (42, 4), (50, 2), (63, -2), (75, 2), (125, -4), (175, 4)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2), (70, -2), (105, -2), (245, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (0, 4), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (0, 4), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1269a488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1269a488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern193

#print axioms Pattern193.checked
#print axioms Pattern193.target_value
#print axioms Pattern193.forced

namespace Pattern194

private abbrev tbl := table 5 5 0x1289a488
private def codes : List Nat := [0x3213210, 0x3214310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(30, -2), (42, 2), (44, -2), (50, 2), (63, -2), (66, 2), (70, -2), (75, 2), (105, 4), (110, 4), (125, -4), (147, -2), (154, 2), (165, -2), (175, 2), (231, 2), (242, -2), (275, 2), (385, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(42, -1), (44, 1), (50, -1), (70, 2), (105, -1), (110, -1), (125, 1), (147, 1), (154, -1), (175, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(63, -1), (66, 1), (75, 1), (105, 1), (110, 1), (125, -1), (165, -2), (231, 1), (242, -1), (275, 1)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(63, -2), (66, 2), (75, 2), (105, 2), (110, 2), (125, -2), (165, -4), (231, 2), (242, -2), (275, 2)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(42, 2), (44, -2), (50, 2), (63, -2), (66, 2), (70, -4), (75, 2), (105, 4), (110, 4), (125, -4), (147, -2), (154, 2), (165, -4), (175, 2), (231, 2), (242, -2), (275, 2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2), (70, -2), (165, -2), (385, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (0, 5), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (0, 5), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x1289a488, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x1289a488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern194

#print axioms Pattern194.checked
#print axioms Pattern194.target_value
#print axioms Pattern194.forced

namespace Pattern195

private abbrev tbl := table 5 5 0x2489a488
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(30, -1), (42, 1), (44, -1), (45, -1), (50, 1), (63, -1), (70, -1), (75, 4), (99, 1), (110, 3), (125, -3), (154, 1), (165, -3), (175, 1), (231, 1), (242, -2), (275, 2), (385, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(44, -2), (45, -2), (66, 2), (75, 4), (110, 6), (125, -2), (242, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(30, 1), (42, -1), (44, -1), (50, -1), (66, 1), (70, 1), (75, -2), (105, 2), (110, 2), (125, 2), (154, 1), (175, -2), (242, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(45, 1), (63, -1), (66, -1), (75, -2), (99, 1), (105, 2), (110, 1), (125, 1), (165, -2), (175, -1), (231, 2), (242, -1), (275, -3), (363, -1), (385, 2), (605, 2), (847, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(66, -2), (110, 2), (165, 3), (231, 1), (242, 1), (275, -5), (363, -1), (385, 1), (605, 2), (847, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(66, 2), (110, -2), (165, -3), (231, -1), (242, -1), (275, 5), (363, 1), (385, -1), (605, -2), (847, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(45, 1), (63, -1), (66, 1), (75, -2), (99, 1), (105, 2), (110, -1), (125, 1), (165, -5), (175, -1), (231, 1), (242, -2), (275, 2), (385, 1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(30, -1), (42, 1), (44, 1), (45, 1), (50, 1), (63, -1), (70, -1), (99, 1), (110, -3), (125, -1), (154, -1), (165, -5), (175, 1), (231, 1), (275, 2), (385, 1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(30, -1), (42, 1), (44, -1), (45, -1), (50, 1), (63, -1), (66, 2), (70, -1), (75, 4), (99, 1), (110, 3), (125, -3), (154, -1), (165, -5), (175, 1), (231, 1), (242, -2), (275, 2), (385, 1)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(66, 2), (154, -2), (165, -2), (385, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 5, word := 0x2489a488, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x2489a488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern195

#print axioms Pattern195.checked
#print axioms Pattern195.target_value
#print axioms Pattern195.forced

namespace Pattern196

private abbrev tbl := table 5 4 0x1a2da488
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -1), (18, 1), (20, -1), (28, 1), (30, -1), (42, 1), (45, -1), (50, 4), (70, -3), (75, 2), (105, 2), (125, -3), (147, -2), (175, 2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (42, 2), (50, 4), (63, -2), (105, 6), (125, -2), (147, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (20, -1), (28, -1), (30, -2), (42, -1), (50, 2), (70, 2), (75, 1), (98, 1), (105, -3), (125, -1), (147, 2), (175, 3), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, 1), (30, -3), (42, -1), (45, -1), (50, 2), (75, 3), (105, -2), (125, -2), (147, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(42, -1), (70, 3), (98, -1), (105, 3), (175, -5), (245, 2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(42, 1), (70, -3), (98, 1), (105, -3), (175, 5), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 1), (30, -3), (45, -1), (50, 2), (70, -3), (75, 3), (98, 1), (105, -5), (125, -2), (147, 2), (175, 5), (245, -2)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -1), (18, 1), (20, 1), (28, 1), (30, -1), (42, 1), (45, -1), (70, -5), (75, 2), (105, -2), (125, -1), (175, 2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -1), (18, 1), (20, -1), (28, 1), (30, -1), (42, 3), (45, -1), (50, 4), (63, -2), (70, -5), (75, 2), (105, 4), (125, -3), (147, -2), (175, 2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(42, 2), (63, -2), (70, -2), (105, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 4, word := 0x1a2da488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a2da488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern196

#print axioms Pattern196.checked
#print axioms Pattern196.target_value
#print axioms Pattern196.forced

namespace Pattern197

private abbrev tbl := table 5 4 0x1a4da488
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x3214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (42, 2), (50, 4), (63, -2), (105, 6), (125, -2), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (28, 1), (50, 4), (63, -1), (70, -2), (105, 4), (125, -2), (147, -2), (175, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, 1), (42, -1), (98, -1), (105, 1), (147, -1), (175, -1), (245, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(42, 1), (63, -1), (105, 3), (147, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(42, -2), (70, 4), (98, -1), (105, 2), (147, 1), (175, -4), (245, 1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(42, 2), (70, -4), (98, 1), (105, -2), (147, -1), (175, 4), (245, -1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(42, 1), (63, 1), (70, -4), (98, 1), (105, -5), (147, 1), (175, 4), (245, -1)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(28, 1), (63, 1), (70, -4), (105, -4), (175, 3)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 2), (50, -4), (63, 2), (70, -2), (105, -8), (125, 2), (147, 2), (175, 2)] := by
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
  { palette := 4, word := 0x1a4da488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a4da488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern197

#print axioms Pattern197.checked
#print axioms Pattern197.target_value
#print axioms Pattern197.forced

namespace Pattern198

private abbrev tbl := table 5 4 0x116c3488
private def codes : List Nat := [0x3214310, 0x4314310, 0x4214320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, 2), (30, 3), (50, -2), (70, -5), (105, -1), (175, 1), (245, 1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (50, 4), (70, 4), (125, -2), (175, 2), (245, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(30, 3), (45, 2), (70, -1), (75, -2), (105, -5), (175, 1), (245, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(45, -2), (75, 4), (105, 4), (125, -2), (175, 2), (245, -2)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(45, 2), (75, -4), (105, -4), (125, 2), (175, -2), (245, 2)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(30, -3), (70, 1), (75, -2), (105, 1), (125, 2), (175, -3), (245, 1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, -2), (30, -3), (50, 4), (70, 5), (75, -2), (105, 1), (175, -1), (245, -1)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 4, word := 0x116c3488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x116c3488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern198

#print axioms Pattern198.checked
#print axioms Pattern198.target_value
#print axioms Pattern198.forced

namespace Pattern199

private abbrev tbl := table 5 4 0x13293488
private def codes : List Nat := [0x3214310, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, 1), (20, 1), (28, -1), (30, -3), (50, -2), (70, 3)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (20, -1), (28, -1), (30, -3), (50, 2), (70, 3)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (50, 6)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, -4), (50, 12)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -3), (20, -1), (28, 3), (30, 9), (50, 6), (70, -9)] := by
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
  { palette := 4, word := 0x13293488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x13293488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern199

#print axioms Pattern199.checked
#print axioms Pattern199.target_value
#print axioms Pattern199.forced

namespace Pattern200

private abbrev tbl := table 5 4 0x1b293488
private def codes : List Nat := [0x3213210, 0x4214210, 0x3214310, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 6), (45, -2), (50, -2), (70, 2), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (30, 2), (45, -2), (50, -2), (70, 6), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (30, -4), (42, 1), (70, 2), (98, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (28, -2), (30, -4), (42, 1), (70, 6), (98, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(28, -2), (70, 8), (98, -2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(28, -2), (70, 8), (98, -2)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -3)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -3), (28, 4), (30, 12), (42, -3), (70, -10), (98, 1)] := by
  change add (mul [(1, -3)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -2), (28, 4), (30, 8), (42, -2), (70, -8)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -2), (30, 12), (42, -2), (45, -4), (50, -4), (70, 4), (105, 8), (245, -4)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2), (42, -2)] := by
  change add (mul [(1, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0), (0, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0), (0, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b293488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b293488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern200

#print axioms Pattern200.checked
#print axioms Pattern200.target_value
#print axioms Pattern200.forced

namespace Pattern201

private abbrev tbl := table 5 4 0x12493488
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
  { palette := 4, word := 0x12493488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x12493488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern201

#print axioms Pattern201.checked
#print axioms Pattern201.target_value
#print axioms Pattern201.forced

namespace Pattern202

private abbrev tbl := table 5 4 0x1a493488
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (42, -2), (45, -2), (70, 4), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (28, 1), (30, 4), (42, -4), (45, -2), (63, 1), (70, 4), (98, -2), (105, 4), (147, -2), (245, -2), (343, 1)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(5, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(100, 4), (140, -2), (150, -8), (210, 8), (225, 4), (315, -2), (350, -8), (490, 4), (525, -8), (735, 4), (1225, 4), (1715, -2)] := by
  change add (mul [(5, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(5, 2), (7, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(294, 2)] := by
  change add (mul [(5, 2), (7, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0), (3, 0), (3, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0), (3, 0), (3, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1a493488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a493488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern202

#print axioms Pattern202.checked
#print axioms Pattern202.target_value
#print axioms Pattern202.forced

namespace Pattern203

private abbrev tbl := table 5 5 0x22493488
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (42, -2), (45, -2), (70, 4), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (30, 4), (42, -2), (44, 1), (45, -2), (66, -2), (70, 4), (99, 1), (105, 4), (154, -2), (231, -2), (245, -2), (539, 1)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(5, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(100, 4), (150, -8), (210, 4), (220, -2), (225, 4), (330, 4), (350, -8), (495, -2), (525, -8), (770, 4), (1155, 4), (1225, 4), (2695, -2)] := by
  change add (mul [(5, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(5, 2), (11, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(462, 2)] := by
  change add (mul [(5, 2), (11, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0), (3, 0), (4, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0), (3, 0), (4, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x22493488, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x22493488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern203

#print axioms Pattern203.checked
#print axioms Pattern203.target_value
#print axioms Pattern203.forced

namespace Pattern204

private abbrev tbl := table 5 4 0x132d3488
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 6), (45, -2), (50, -2), (70, 2), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 1), (20, 1), (28, -1), (45, -1), (50, -1), (70, 1), (75, 1), (98, 1), (105, 1), (175, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (20, 1), (28, -1), (30, -3), (50, -1), (70, 2), (75, 2), (105, -2), (175, -2), (245, 2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, 1), (45, -2), (50, -1), (70, 1), (75, 3), (125, -1), (175, 2), (245, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, 1), (30, -2), (42, -2), (45, -1), (50, 1), (75, 2), (98, 1), (105, 1), (125, -1), (175, 1), (245, -2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, -1), (30, 2), (42, 2), (45, 1), (50, -1), (75, -2), (98, -1), (105, -1), (125, 1), (175, -1), (245, 2)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, -1), (30, 3), (42, 2), (45, -1), (50, -2), (70, 1), (75, 1), (98, -1), (105, -1), (175, 1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -1), (18, -1), (20, -1), (28, 1), (30, 6), (42, 2), (45, -1), (50, -1), (70, -1), (75, -1), (98, -1), (105, 1), (175, 3), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -2), (30, 6), (42, 2), (45, -2), (50, -2), (105, 2), (175, 2), (245, -2)] := by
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
  { palette := 4, word := 0x132d3488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x132d3488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern204

#print axioms Pattern204.checked
#print axioms Pattern204.target_value
#print axioms Pattern204.forced

namespace Pattern205

private abbrev tbl := table 5 4 0x1b2d3488
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 6), (45, -2), (50, -2), (70, 2), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 1), (30, 2), (42, -2), (45, -2), (50, -1), (63, 1), (70, 3), (75, 1), (98, -1), (105, 3), (147, -2), (175, -1), (245, -1), (343, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (30, -4), (42, 1), (50, 1), (70, 1), (75, 2), (98, -1), (105, -2), (175, -2), (245, 2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, -1), (42, 2), (45, -2), (75, 4), (105, -1), (125, -1), (175, 1), (245, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, 1), (30, -1), (42, -3), (45, -2), (63, 1), (70, 2), (75, 3), (125, -1), (175, 2), (245, -4), (343, 1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, -1), (30, 1), (42, 3), (45, 2), (63, -1), (70, -2), (75, -3), (125, 1), (175, -2), (245, 4), (343, -1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, -1), (42, 5), (63, -1), (70, -2), (75, 1), (105, -1), (175, -1), (245, 3), (343, -1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -1), (18, -1), (30, 4), (42, 4), (50, -1), (63, -1), (70, -3), (75, -1), (98, 1), (105, 1), (175, 1), (245, 1), (343, -1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -2), (30, 6), (42, 2), (45, -2), (50, -2), (105, 4), (147, -2)] := by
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
  { palette := 4, word := 0x1b2d3488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b2d3488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern205

#print axioms Pattern205.checked
#print axioms Pattern205.target_value
#print axioms Pattern205.forced

namespace Pattern206

private abbrev tbl := table 5 4 0x1b4d3488
private def codes : List Nat := [0x4214210, 0x3214310, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 2), (63, -2), (70, 2), (98, 2), (105, 2), (147, 2), (175, -2), (245, 2), (343, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, 1), (30, -1), (50, -2), (70, 2), (75, 2), (98, -1), (105, -2), (175, -2), (245, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, 1), (28, -2), (30, -1), (42, 2), (50, -1), (70, 1), (75, 1), (98, 1), (105, -1), (175, -2), (245, 3), (343, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, 1), (45, -1), (50, -2), (70, 2), (75, 2), (105, -2), (147, 1), (175, 2), (245, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, 1), (42, -2), (45, -1), (50, -1), (63, 2), (70, 1), (75, 1), (105, -1), (147, -1), (175, 2), (245, -3), (343, 1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, -1), (42, 2), (45, 1), (50, 1), (63, -2), (70, -1), (75, -1), (105, 1), (147, 1), (175, -2), (245, 3), (343, -1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(42, 2), (50, -1), (63, -2), (70, 1), (75, 1), (105, -1), (147, 2), (245, 1), (343, -1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 1), (28, -2), (30, -1), (42, 4), (50, -2), (63, -2), (70, 2), (75, 2), (98, 1), (105, -2), (147, 2), (175, -2), (245, 4), (343, -2)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, -2), (42, 4), (63, -2), (98, 2), (147, 2), (245, 2), (343, -2)] := by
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
  { palette := 4, word := 0x1b4d3488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b4d3488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern206

#print axioms Pattern206.checked
#print axioms Pattern206.target_value
#print axioms Pattern206.forced

namespace Pattern207

private abbrev tbl := table 5 4 0x1a6d3488
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (30, 2), (45, -2), (50, -2), (70, 6), (105, 4), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (30, 2), (42, -2), (45, -1), (50, 1), (70, 1), (75, 1), (105, 1), (175, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (30, 2), (63, -2), (70, 4), (75, -2), (105, 6), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, -1), (28, 2), (30, -1), (50, 5), (70, -6), (75, 2), (105, -2), (175, -2), (245, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -1), (30, -1), (42, 2), (50, 4), (70, -3), (75, 1), (105, -1), (125, -1), (175, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(28, -2), (70, 6), (125, -2), (175, 4), (245, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, -1), (42, 2), (45, -1), (50, 1), (70, -1), (75, 4), (105, -3), (125, -1), (175, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(30, -1), (45, -1), (50, 2), (63, 2), (70, -2), (75, 5), (105, -6), (175, -2), (245, 2)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(42, -2), (70, 3), (105, 3), (125, 2), (175, -5)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, 1)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(42, -2), (70, 3), (105, 3), (125, 2), (175, -5)] := by
  change add (mul [(1, 1)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(30, 2), (42, -2), (45, 2), (50, -4), (63, -4), (70, 7), (75, -10), (105, 15), (125, 2), (175, -1), (245, -4)] := by
  change add (mul [(1, -2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(30, 1), (45, 1), (50, -3), (63, -4), (70, 6), (75, -6), (105, 12), (125, 1), (245, -4)] := by
  change add (mul [(1, 1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(28, -2), (30, 1), (45, 1), (50, -3), (63, -4), (70, 12), (75, -6), (105, 12), (125, -1), (175, 4), (245, -6)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(20, 1), (28, -2), (30, 2), (42, -2), (45, 1), (50, -7), (63, -4), (70, 15), (75, -7), (105, 13), (175, 3), (245, -6)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, -1), (28, 2), (42, -2), (45, 1), (50, 3), (63, -4), (70, 3), (75, -3), (105, 9), (175, -1), (245, -2)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 3), (28, 2), (30, -4), (42, -2), (45, 1), (50, 3), (70, -5), (75, 1), (105, -3), (175, -1), (245, 2)] := by
  change add (mul [(1, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 4), (28, 2), (30, -6), (45, 2), (50, 2), (70, -6), (105, -4), (245, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 4), (30, -4)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(0, 0), (2, 0), (0, 2)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(0, 0), (2, 0), (0, 2)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1a6d3488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a6d3488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern207

#print axioms Pattern207.checked
#print axioms Pattern207.target_value
#print axioms Pattern207.forced

end Erdos132.FiveCatalogueGram
