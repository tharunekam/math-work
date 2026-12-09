import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern240

private abbrev tbl := table 5 4 0x1b2da688
private def codes : List Nat := [0x3213210, 0x3214310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 2), (42, 4), (45, -2), (50, 2), (70, -2), (75, 4), (105, 2), (125, -4), (147, -2), (175, 2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (30, -1), (42, -2), (50, -1), (70, 2), (105, -1), (125, 1), (147, 1), (175, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(30, 1), (45, -2), (75, 2), (105, 1), (125, -1)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(30, 2), (45, -4), (75, 4), (105, 2), (125, -2)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -2), (30, 4), (42, 4), (45, -4), (50, 2), (70, -4), (75, 4), (105, 4), (125, -4), (147, -2), (175, 2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2), (45, -2), (70, -2), (105, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (0, 2), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (0, 2), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b2da688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b2da688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern240

#print axioms Pattern240.checked
#print axioms Pattern240.target_value
#print axioms Pattern240.forced

namespace Pattern241

private abbrev tbl := table 5 4 0x1b6da688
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
  { palette := 4, word := 0x1b6da688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b6da688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern241

#print axioms Pattern241.checked
#print axioms Pattern241.target_value
#print axioms Pattern241.forced

namespace Pattern242

private abbrev tbl := table 5 5 0x248da688
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(30, -2), (42, 2), (44, -1), (50, 1), (63, -2), (75, 1), (98, -1), (99, 1), (105, 4), (110, 1), (125, -1), (147, -1), (154, 3), (165, -3), (175, -2), (231, 1), (242, -2), (245, 1), (275, 2), (385, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(30, -2), (42, 2), (44, -2), (63, -2), (66, 2), (70, 2), (98, -2), (105, 4), (110, 2), (154, 4), (175, -2), (242, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(44, -1), (50, -1), (66, 1), (70, 2), (98, -1), (105, -2), (110, 2), (147, 2), (154, 1), (175, 2), (242, -2), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(66, -1), (75, 1), (99, 1), (105, -2), (110, 2), (147, 1), (154, -1), (165, -2), (175, -1), (231, 2), (242, -1), (245, 2), (275, -1), (343, -1), (363, -1), (385, -2), (539, 2), (605, 2), (847, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(66, -2), (110, 1), (125, 1), (154, 1), (165, 1), (175, -3), (231, 3), (242, 1), (245, 3), (275, -3), (343, -1), (363, -1), (385, -1), (605, 2), (847, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(66, 2), (110, -1), (125, -1), (154, -1), (165, -1), (175, 3), (231, -3), (242, -1), (245, -3), (275, 3), (343, 1), (363, 1), (385, 1), (605, -2), (847, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(66, 1), (75, 1), (99, 1), (105, -2), (110, 1), (125, -1), (147, 1), (154, -2), (165, -3), (175, 2), (231, -1), (242, -2), (245, -1), (275, 2), (385, -1), (539, 2)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(44, 1), (50, 1), (70, -2), (75, 1), (98, 1), (99, 1), (110, -1), (125, -1), (147, -1), (154, -3), (165, -3), (231, -1), (245, 1), (275, 2), (385, -1), (539, 2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(30, -2), (42, 2), (44, -1), (50, 1), (63, -2), (66, 2), (75, 1), (98, -1), (99, 1), (105, 4), (110, 1), (125, -1), (147, -1), (154, 1), (165, -3), (175, -2), (231, -1), (242, -2), (245, 1), (275, 2), (385, -1), (539, 2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(66, 2), (154, -2), (231, -2), (539, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(4, 0), (0, 4), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(4, 0), (0, 4), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x248da688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x248da688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern242

#print axioms Pattern242.checked
#print axioms Pattern242.target_value
#print axioms Pattern242.forced

namespace Pattern243

private abbrev tbl := table 5 5 0xe2688
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -3), (18, 1), (20, 1), (28, 2), (30, -5), (42, 1), (44, 1), (50, 3), (63, -1), (66, 2), (75, 1), (99, -1), (105, 3), (110, -1), (125, -1), (154, -1), (165, 1), (175, -2), (231, -1), (385, 1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -4), (12, 2), (20, 2), (28, 4), (30, -2), (42, 2), (63, -2), (70, 2), (98, -2), (105, 4), (175, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -3), (12, 1), (20, 2), (42, 1), (44, 1), (50, -1), (66, -1), (70, 2), (98, -2), (105, -2), (154, 1), (175, 2), (231, 2), (385, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, -1), (12, -2), (18, 1), (20, 4), (28, -1), (30, -2), (44, -1), (50, -1), (63, 1), (66, 2), (70, -2), (75, 1), (99, -1), (105, -2), (147, -1), (154, 2), (175, -1), (231, 2), (245, 2), (539, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(8, 1), (12, -3), (20, 3), (28, 1), (30, 1), (42, 2), (44, -1), (50, -3), (66, 1), (70, -2), (105, 1), (110, 1), (125, 1), (147, -1), (165, -1), (175, -3), (231, 1), (245, 2), (385, 1), (539, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, -1), (12, 3), (20, -3), (28, -1), (30, -1), (42, -2), (44, 1), (50, 3), (66, -1), (70, 2), (105, -1), (110, -1), (125, -1), (147, 1), (165, 1), (175, 3), (231, -1), (245, -2), (385, -1), (539, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -2), (12, 1), (18, 1), (20, 1), (28, -2), (30, -3), (42, -2), (50, 2), (63, 1), (66, 1), (75, 1), (99, -1), (105, -3), (110, -1), (125, -1), (154, 2), (165, 1), (175, 2), (231, 1), (385, -1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 1), (18, 1), (20, -1), (28, -2), (30, -3), (42, -3), (44, -1), (50, 3), (63, 1), (66, 2), (70, -2), (75, 1), (98, 2), (99, -1), (105, -1), (110, -1), (125, -1), (154, 1), (165, 1), (231, -1), (385, 1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -3), (12, 2), (18, 1), (20, 1), (28, 2), (30, -5), (42, -1), (44, -1), (50, 3), (63, -1), (66, 2), (75, 1), (99, -1), (105, 3), (110, -1), (125, -1), (154, 1), (165, 1), (175, -2), (231, -1), (385, 1)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2), (42, -2), (44, -2), (154, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (0, 4), (1, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (0, 4), (1, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0xe2688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0xe2688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern243

#print axioms Pattern243.checked
#print axioms Pattern243.target_value
#print axioms Pattern243.forced

namespace Pattern244

private abbrev tbl := table 5 5 0x120e2688
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -1), (12, 1), (20, -1), (28, 2), (30, -3), (42, 1), (45, 1), (50, 1), (63, -1), (66, 1), (75, -2), (99, -1), (105, 3), (110, 1), (125, 1), (154, -1), (165, 2), (175, -2), (231, -1), (275, -1), (385, 1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (42, 2), (63, -2), (70, 6), (98, -2), (105, 4), (175, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, 1), (20, -2), (28, -4), (30, 1), (42, 1), (50, -1), (66, -1), (70, 6), (98, -2), (105, -2), (110, 1), (154, 1), (175, 2), (231, 2), (385, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (20, -1), (28, -1), (30, -2), (42, -2), (45, 1), (50, 2), (63, 1), (70, 2), (75, -2), (99, -1), (125, 1), (147, -1), (165, 2), (175, -5), (231, 2), (245, 2), (275, -1), (385, 2), (539, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(28, 1), (30, -2), (50, 2), (70, 2), (105, 3), (147, -1), (154, -2), (175, -7), (231, 1), (245, 2), (385, 3), (539, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(28, -1), (30, 2), (50, -2), (70, -2), (105, -3), (147, 1), (154, 2), (175, 7), (231, -1), (245, -2), (385, -3), (539, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 1), (20, -1), (28, -2), (42, -2), (45, 1), (63, 1), (75, -2), (99, -1), (105, -3), (125, 1), (154, 2), (165, 2), (175, 2), (231, 1), (275, -1), (385, -1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -1), (12, 1), (20, 1), (28, 2), (30, -1), (42, -3), (45, 1), (50, 1), (63, 1), (66, 1), (70, -6), (75, -2), (98, 2), (99, -1), (105, -1), (110, -1), (125, 1), (154, 1), (165, 2), (231, -1), (275, -1), (385, 1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -1), (12, 1), (20, -1), (28, 2), (30, -1), (42, -1), (45, 1), (50, 1), (63, -1), (66, 1), (75, -2), (99, -1), (105, 3), (110, -1), (125, 1), (154, 1), (165, 2), (175, -2), (231, -1), (275, -1), (385, 1)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2), (42, -2), (110, -2), (154, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 5), (2, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 5), (2, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x120e2688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x120e2688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern244

#print axioms Pattern244.checked
#print axioms Pattern244.target_value
#print axioms Pattern244.forced

namespace Pattern245

private abbrev tbl := table 5 5 0x124e2688
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -1), (30, -2), (42, 1), (45, 1), (63, -1), (66, 1), (70, 2), (75, -2), (99, -1), (105, 3), (110, 1), (125, 1), (154, -1), (165, 2), (175, -2), (231, -1), (275, -1), (385, 1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (42, 2), (63, -2), (70, 6), (98, -2), (105, 4), (175, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -1), (30, 1), (42, 1), (50, -1), (66, -1), (70, 2), (98, -2), (105, -2), (110, 1), (154, 1), (175, 2), (231, 2), (385, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, -1), (45, 1), (50, 1), (63, 1), (70, -1), (75, -2), (99, -1), (105, -2), (125, 1), (147, -1), (165, 2), (175, -3), (231, 2), (245, 2), (275, -1), (385, 2), (539, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, -2), (50, 2), (70, 1), (105, 3), (147, -1), (175, -5), (231, 1), (245, 2), (385, 1), (539, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, 2), (50, -2), (70, -1), (105, -3), (147, 1), (175, 5), (231, -1), (245, -2), (385, -1), (539, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(30, 1), (45, 1), (50, -1), (63, 1), (70, -2), (75, -2), (99, -1), (105, -5), (125, 1), (165, 2), (175, 2), (231, 1), (275, -1), (385, 1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 1), (42, -1), (45, 1), (63, 1), (66, 1), (70, -4), (75, -2), (98, 2), (99, -1), (105, -3), (110, -1), (125, 1), (154, -1), (165, 2), (231, -1), (275, -1), (385, 3)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, -1), (42, 1), (45, 1), (63, -1), (66, 1), (70, 2), (75, -2), (99, -1), (105, 1), (110, -1), (125, 1), (154, -1), (165, 2), (175, -2), (231, -1), (275, -1), (385, 3)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2), (105, -2), (110, -2), (385, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (0, 4), (1, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (0, 4), (1, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x124e2688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x124e2688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern245

#print axioms Pattern245.checked
#print axioms Pattern245.target_value
#print axioms Pattern245.forced

namespace Pattern246

private abbrev tbl := table 5 5 0x1b4e2688
private def codes : List Nat := [0x3213210, 0x3214310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (50, 4), (66, 2), (99, -2), (125, -2), (165, 6), (363, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, 1), (50, -2), (66, -1), (110, 1), (125, 1), (165, -1), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(30, 1), (75, -1), (99, -1), (165, 2)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(30, 2), (75, -2), (99, -2), (165, 4)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, -2), (30, 2), (50, 4), (66, 2), (75, -2), (99, -2), (110, -2), (125, -2), (165, 6), (275, 2), (363, -2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2), (75, -2), (110, -2), (275, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (0, 3), (1, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (0, 3), (1, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x1b4e2688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x1b4e2688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern246

#print axioms Pattern246.checked
#print axioms Pattern246.target_value
#print axioms Pattern246.forced

namespace Pattern247

private abbrev tbl := table 5 5 0x1b6e2688
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -1), (30, -2), (42, 1), (50, 1), (66, 1), (70, 1), (75, 1), (99, -1), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (30, -2), (42, 4), (63, -2), (70, 4), (105, 4), (175, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -1), (42, 2), (50, -1), (66, -1), (70, 4), (98, -4), (105, -2), (154, 2), (175, 2), (231, 2), (385, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(42, -1), (63, 2), (70, 2), (75, 1), (98, -2), (99, -1), (105, -4), (147, -2), (175, -2), (231, 4), (245, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(42, -2), (70, 1), (98, 2), (105, 2), (125, 1), (165, -1), (175, -6), (231, 2), (245, 2), (385, 2), (539, -2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(42, 2), (70, -1), (98, -2), (105, -2), (125, -1), (165, 1), (175, 6), (231, -2), (245, -2), (385, -2), (539, 2)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(42, 1), (63, 2), (70, 1), (75, 1), (98, -4), (99, -1), (105, -6), (125, -1), (147, -2), (165, 1), (175, 4), (231, 2), (385, -2), (539, 2)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(28, 1), (42, -1), (50, 1), (63, 2), (66, 1), (70, -3), (75, 1), (99, -1), (105, -4), (125, -1), (147, -2), (154, -2), (165, 1), (175, 2), (539, 2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, -1), (30, -2), (42, 3), (50, 1), (66, 1), (70, 1), (75, 1), (99, -1), (125, -1), (147, -2), (154, -2), (165, 1), (539, 2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(42, 2), (147, -2), (154, -2), (539, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(3, 0), (0, 4), (1, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(3, 0), (0, 4), (1, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x1b6e2688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x1b6e2688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern247

#print axioms Pattern247.checked
#print axioms Pattern247.target_value
#print axioms Pattern247.forced

namespace Pattern248

private abbrev tbl := table 5 5 0x1b8e2688
private def codes : List Nat := [0x3213210, 0x3214310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(30, -2), (44, -2), (50, 2), (66, 4), (75, 2), (99, -2), (110, 2), (125, -4), (165, 2), (275, 4), (605, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(44, 1), (50, -1), (66, -1), (110, 1), (125, 1), (165, -1), (242, -1), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(66, 1), (75, 1), (99, -1), (110, 1), (125, -1), (165, -1), (242, -1), (275, 1), (363, 1)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(66, 2), (75, 2), (99, -2), (110, 2), (125, -2), (165, -2), (242, -2), (275, 2), (363, 2)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(44, -2), (50, 2), (66, 4), (75, 2), (99, -2), (125, -4), (275, 4)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2), (110, -2), (165, -2), (605, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (0, 5), (1, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (0, 5), (1, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x1b8e2688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x1b8e2688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern248

#print axioms Pattern248.checked
#print axioms Pattern248.target_value
#print axioms Pattern248.forced

namespace Pattern249

private abbrev tbl := table 5 6 0x1bae2688
private def codes : List Nat := [0x3213210, 0x3214310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(30, -2), (50, 2), (52, -2), (66, 2), (75, 2), (78, 2), (99, -2), (110, -2), (125, -4), (130, 4), (165, 4), (195, -2), (275, 2), (286, 2), (325, 2), (338, -2), (363, -2), (429, 2), (715, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(50, -1), (52, 1), (66, -1), (110, 2), (125, 1), (130, -1), (165, -1), (275, -1), (286, -1), (363, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(75, 1), (78, 1), (99, -1), (125, -1), (130, 1), (165, 1), (195, -2), (325, 1), (338, -1), (429, 1)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(75, 2), (78, 2), (99, -2), (125, -2), (130, 2), (165, 2), (195, -4), (325, 2), (338, -2), (429, 2)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(50, 2), (52, -2), (66, 2), (75, 2), (78, 2), (99, -2), (110, -4), (125, -4), (130, 4), (165, 4), (195, -4), (275, 2), (286, 2), (325, 2), (338, -2), (363, -2), (429, 2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2), (110, -2), (195, -2), (715, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (0, 6), (1, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (0, 6), (1, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 6, word := 0x1bae2688, codes := codes, equations := [equation] }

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
      x (colour (k := 6) 0x1bae2688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern249

#print axioms Pattern249.checked
#print axioms Pattern249.target_value
#print axioms Pattern249.forced

namespace Pattern250

private abbrev tbl := table 5 6 0x2dae2688
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(30, -2), (42, 1), (50, 1), (52, -1), (63, -1), (66, 1), (75, 1), (99, -1), (105, 3), (117, 1), (125, -1), (130, 1), (154, -1), (165, 1), (175, -2), (182, 2), (195, -3), (231, -1), (286, 1), (325, 2), (338, -2), (385, 1), (429, 1), (715, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(30, -2), (42, 2), (52, -2), (63, -2), (70, 2), (78, 2), (98, -2), (105, 4), (130, 2), (175, -2), (182, 4), (338, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(42, 1), (50, -1), (52, -1), (66, -1), (70, 2), (78, 1), (98, -2), (105, -2), (130, 2), (154, 1), (175, 2), (231, 2), (286, 1), (338, -2), (385, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(63, 1), (75, 1), (78, -1), (99, -1), (105, -2), (117, 1), (130, 2), (147, -1), (175, -1), (182, -1), (195, -2), (231, 2), (245, 2), (325, -1), (338, -1), (429, 2), (455, -2), (507, -1), (539, -1), (845, 2), (1001, 2), (1859, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(78, -2), (105, 1), (125, 1), (130, 1), (147, -1), (165, -1), (175, -3), (182, 1), (195, 1), (231, 1), (245, 2), (273, 2), (325, -3), (338, 1), (385, 1), (429, 1), (455, -2), (507, -1), (539, -1), (715, 1), (845, 2), (1859, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(78, 2), (105, -1), (125, -1), (130, -1), (147, 1), (165, 1), (175, 3), (182, -1), (195, -1), (231, -1), (245, -2), (273, -2), (325, 3), (338, -1), (385, -1), (429, -1), (455, 2), (507, 1), (539, 1), (715, -1), (845, -2), (1859, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(63, 1), (75, 1), (78, 1), (99, -1), (105, -3), (117, 1), (125, -1), (130, 1), (165, 1), (175, 2), (182, -2), (195, -3), (231, 1), (273, -2), (325, 2), (338, -2), (385, -1), (429, 1), (715, -1), (1001, 2)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(42, -1), (50, 1), (52, 1), (63, 1), (66, 1), (70, -2), (75, 1), (98, 2), (99, -1), (105, -1), (117, 1), (125, -1), (130, -1), (154, -1), (165, 1), (182, -2), (195, -3), (231, -1), (273, -2), (286, -1), (325, 2), (385, 1), (429, 1), (715, -1), (1001, 2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(30, -2), (42, 1), (50, 1), (52, -1), (63, -1), (66, 1), (75, 1), (78, 2), (99, -1), (105, 3), (117, 1), (125, -1), (130, 1), (154, -1), (165, 1), (175, -2), (182, 2), (195, -3), (231, -1), (273, -2), (286, -1), (325, 2), (338, -2), (385, 1), (429, 1), (715, -1), (1001, 2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(78, 2), (273, -2), (286, -2), (1001, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(5, 0), (0, 4), (1, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(5, 0), (0, 4), (1, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 6, word := 0x2dae2688, codes := codes, equations := [equation] }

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
      x (colour (k := 6) 0x2dae2688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern250

#print axioms Pattern250.checked
#print axioms Pattern250.target_value
#print axioms Pattern250.forced

namespace Pattern251

private abbrev tbl := table 5 5 0x23322688
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -1), (18, 1), (28, -1), (30, -1), (44, 1), (50, 1), (63, -1), (66, 1), (70, 3), (75, 1), (105, 1), (110, -3), (125, -1), (175, -2), (231, 2), (275, 2), (363, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (30, -2), (42, 2), (66, 2), (70, 4), (99, -2), (105, 2), (147, -2), (165, 2), (175, -2), (231, 4), (363, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (28, -1), (42, -2), (44, -1), (50, -1), (66, -1), (70, 2), (98, 1), (110, 2), (147, 1), (165, -2), (175, 1), (231, -1), (242, 1), (245, -2), (275, 1), (363, 2), (385, 2), (605, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, 1), (42, -3), (63, -1), (66, -1), (70, 2), (75, 1), (147, 2), (165, -2), (175, -2), (363, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, -1), (42, 1), (66, -1), (70, 1), (98, -1), (105, 1), (110, 1), (125, 1), (147, -1), (154, 2), (165, 2), (175, -3), (231, 1), (242, -1), (245, 2), (275, -3), (385, -2), (605, 2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, 1), (42, -1), (66, 1), (70, -1), (98, 1), (105, -1), (110, -1), (125, -1), (147, 1), (154, -2), (165, -2), (175, 3), (231, -1), (242, 1), (245, -2), (275, 3), (385, 2), (605, -2)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 1), (30, 1), (42, -4), (63, -1), (70, 1), (75, 1), (98, 1), (105, -1), (110, -1), (125, -1), (147, 3), (154, -2), (165, -4), (175, 1), (231, -1), (242, 1), (245, -2), (275, 3), (363, 2), (385, 2), (605, -2)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -1), (18, 1), (28, 1), (30, 1), (42, -2), (44, 1), (50, 1), (63, -1), (66, 1), (70, -1), (75, 1), (105, -1), (110, -3), (125, -1), (147, 2), (154, -2), (165, -2), (275, 2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -1), (18, 1), (28, -1), (30, -1), (44, 1), (50, 1), (63, -1), (66, 3), (70, 3), (75, 1), (99, -2), (105, 1), (110, -3), (125, -1), (154, -2), (175, -2), (231, 4), (275, 2), (363, -2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(66, 2), (99, -2), (154, -2), (231, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(4, 0), (0, 2), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(4, 0), (0, 2), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x23322688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x23322688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern251

#print axioms Pattern251.checked
#print axioms Pattern251.target_value
#print axioms Pattern251.forced

namespace Pattern252

private abbrev tbl := table 5 4 0x944b688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, 2), (20, -2), (27, -4), (30, 2), (42, -2), (45, 4), (63, 2), (70, 4), (75, -2), (105, 2), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, 2), (20, -1), (27, -2), (42, -4), (45, 1), (70, 3), (98, 1), (105, 1), (147, 3), (245, -2), (343, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (18, 4), (27, -2), (98, 2), (147, 6), (343, -4)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, 1), (27, -2), (30, 2), (42, -2), (45, 1), (50, -1), (63, 4), (70, -2), (75, -1), (98, 1), (105, -2), (147, -1), (175, 2), (245, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (18, 2), (20, 1), (42, 2), (45, -1), (63, 2), (70, -3), (98, 1), (105, -1), (147, -1), (245, 2), (343, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (18, 2), (27, -2), (30, 2), (42, 2), (45, 2), (63, 2), (75, -2), (105, 2), (147, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(27, -2), (30, 3), (45, 1), (63, 2), (70, -2), (75, -2), (147, -1), (245, 2)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, -2), (27, 2), (30, 2), (45, -2), (63, 4), (70, -1), (105, -3), (147, -4), (245, 2), (343, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(18, -2), (30, 3), (45, 1), (50, -1), (63, 4), (70, 1), (75, -1), (105, -1), (147, -3), (175, 2), (245, -3), (343, 1)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, 3)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(18, -6), (30, 9), (45, 3), (50, -3), (63, 12), (70, 3), (75, -3), (105, -3), (147, -9), (175, 6), (245, -9), (343, 3)] := by
  change add (mul [(1, 3)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(18, -2), (27, -4), (30, 5), (45, 7), (50, -3), (63, 4), (70, 5), (75, -3), (105, 3), (147, -1), (175, 6), (245, -13), (343, 1)] := by
  change add (mul [(1, -2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 3)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(18, -2), (27, -10), (30, 14), (45, 10), (50, -3), (63, 10), (70, -1), (75, -9), (105, 3), (147, -4), (175, 6), (245, -7), (343, 1)] := by
  change add (mul [(1, 3)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -4)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 8), (18, -10), (27, -2), (30, 6), (42, -8), (45, 2), (50, -3), (63, 2), (70, -1), (75, -1), (105, -5), (147, 4), (175, 6), (245, -7), (343, 1)] := by
  change add (mul [(1, -4)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 4)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, -2), (20, 4), (27, -2), (30, 6), (45, -2), (50, -3), (63, 10), (70, -13), (75, -1), (98, 4), (105, -9), (175, 6), (245, 1), (343, -3)] := by
  change add (mul [(1, 4)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -3)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, -2), (20, 1), (27, 4), (42, 6), (45, -5), (63, -2), (70, -7), (75, 2), (98, 1), (105, -3), (147, 3), (245, 4), (343, -3)] := by
  change add (mul [(1, -3)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 2), (18, -6), (20, 1), (27, 6), (42, 6), (45, -5), (63, -2), (70, -7), (75, 2), (98, -1), (105, -3), (147, -3), (245, 4), (343, 1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 2), (18, -4), (27, 4), (42, 2), (45, -4), (63, -2), (70, -4), (75, 2), (105, -2), (245, 2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2), (18, -2), (20, -2), (30, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (0, 2), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (0, 2), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x944b688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x944b688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern252

#print axioms Pattern252.checked
#print axioms Pattern252.target_value
#print axioms Pattern252.forced

namespace Pattern253

private abbrev tbl := table 5 4 0x908b688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -4), (12, 4), (18, 4), (20, 2), (27, -4), (28, 2), (30, -4), (42, -4), (45, 2), (63, 2), (70, 4), (105, 4), (175, -2), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -1), (12, -1), (18, 1), (20, 1), (27, 1), (28, 2), (30, 3), (42, -5), (45, -4), (50, -1), (63, -1), (75, 1), (98, 2), (105, 3), (147, 3), (175, 1), (245, -3), (343, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (30, 4), (42, 2), (63, -2), (70, -2), (75, -2), (98, 2), (105, 2), (147, 4), (245, 2), (343, -4)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, 1), (12, 1), (18, -1), (20, -2), (27, -1), (28, -1), (30, 5), (42, -3), (45, 1), (50, -2), (63, 4), (75, -3), (98, 1), (105, -3), (125, 1), (147, -1), (175, 3), (245, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(8, 1), (12, -2), (18, -1), (20, -2), (28, -2), (30, 4), (42, 4), (45, 1), (50, 2), (63, 1), (70, -5), (75, -2), (98, 2), (125, -1), (147, -2), (175, 2), (245, 2), (343, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (30, 2), (42, 4), (45, -2), (50, 2), (70, -2), (75, 4), (105, 2), (125, -4), (147, -2), (175, 2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(8, -1), (12, 3), (18, 1), (20, 2), (27, -3), (28, -3), (30, -3), (42, 1), (45, 5), (50, -2), (63, 2), (70, 2), (75, -3), (98, 1), (105, -1), (125, 1), (147, -1), (175, -1), (245, 1)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(3, -350)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(24, 350), (36, -1050), (54, -350), (60, -700), (81, 1050), (84, 1050), (90, 1050), (126, -350), (135, -1750), (150, 700), (189, -700), (210, -700), (225, 1050), (294, -350), (315, 350), (375, -350), (441, 350), (525, 350), (735, -350)] := by
  change add (mul [(3, -350)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(2, -225), (3, 495), (5, 105)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(24, 800), (36, -2040), (54, -350), (60, -1360), (81, 1050), (84, 150), (90, 2490), (100, -450), (126, 1630), (135, -2740), (140, 450), (150, 1000), (189, -700), (210, -1720), (225, 2820), (250, 1110), (294, 100), (315, 1340), (350, -660), (375, -1910), (441, -640), (525, 1550), (625, -420), (735, -560), (875, 210)] := by
  change add (mul [(2, -225), (3, 495), (5, 105)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, 495), (3, -297), (5, -693)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(16, 495), (24, -487), (36, -1941), (40, -1683), (54, -53), (56, -990), (60, 2600), (81, 1050), (84, 2724), (90, 2490), (100, 1926), (126, 937), (135, -3037), (140, -639), (150, -3356), (189, -997), (196, 990), (210, -3007), (225, 2721), (250, -771), (294, -1484), (315, 647), (350, 3795), (375, -227), (441, -46), (490, -396), (525, 956), (625, 273), (686, -495), (735, 232), (875, -1176), (1029, 297), (1225, -1386), (1715, 693)] := by
  change add (mul [(2, 495), (3, -297), (5, -693)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, 675), (3, -52), (5, -273), (7, -45)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(16, 1170), (24, 136), (36, -2668), (40, -3306), (54, -676), (56, -1710), (60, 5806), (81, 1102), (84, 706), (90, 3178), (100, 1122), (126, 3838), (135, -2816), (140, -276), (150, -6642), (189, -1160), (196, 1710), (210, -4438), (225, 2604), (250, 450), (294, -2076), (315, -334), (350, 5910), (375, 540), (441, -174), (490, -1344), (525, 1754), (686, -540), (735, 692), (875, -2040), (1029, 342), (1225, -1248), (1715, 738)] := by
  change add (mul [(2, 675), (3, -52), (5, -273), (7, -45)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, -270), (3, -198), (5, 495), (7, 93)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(16, 1170), (24, 676), (36, -2272), (40, -3306), (54, -676), (56, -1710), (60, 3736), (81, 1102), (84, -20), (90, 2386), (100, 1122), (126, 3982), (135, -2816), (140, 264), (150, -4122), (189, -764), (196, 1170), (210, -3220), (225, 3000), (250, 450), (294, -3366), (315, -1720), (350, 4920), (375, -450), (441, -1152), (490, -1080), (525, 2558), (686, 726), (735, 2462), (875, -2040), (1029, 1506), (1225, -258), (1715, -1056), (2401, -372)] := by
  change add (mul [(2, -270), (3, -198), (5, 495), (7, 93)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, -18), (3, 390), (5, 450), (7, -372)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(16, 1188), (24, 304), (36, -2680), (40, -3774), (54, -304), (56, -1374), (60, 3622), (81, 1492), (84, 1222), (90, 4078), (100, 1590), (126, 1678), (135, -3926), (140, 792), (150, -3180), (189, -1526), (196, 390), (210, -6640), (225, 1590), (294, -780), (315, 488), (350, 5274), (441, 390), (490, -126), (525, 3926), (735, 1526), (875, -1590), (1225, -1980), (1715, -390)] := by
  change add (mul [(2, -18), (3, 390), (5, 450), (7, -372)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, 297), (3, 373), (5, -795), (7, -195)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(350, 1500), (490, -1500)] := by
  change add (mul [(2, 297), (3, 373), (5, -795), (7, -195)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 1500, nonzeroFactors := [(0, 0), (2, 0), (3, 0), (2, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((1500 : Int) ≠ 0) && isZero (sub
    (mul (constant 1500) (mul target (product primeKey [(0, 0), (2, 0), (3, 0), (2, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x908b688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x908b688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern253

#print axioms Pattern253.checked
#print axioms Pattern253.target_value
#print axioms Pattern253.forced

namespace Pattern254

private abbrev tbl := table 5 4 0x1208b688
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -4), (12, 4), (18, 4), (20, 2), (27, -4), (28, 2), (30, -4), (42, -4), (45, 2), (63, 2), (70, 4), (105, 4), (175, -2), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -1), (12, 1), (18, 1), (20, -1), (27, -1), (28, 2), (30, 2), (42, -4), (45, -1), (63, 2), (70, -1), (98, 2), (105, -1), (147, 2), (175, 2), (245, -2), (343, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, 1), (12, -1), (18, -1), (27, 1), (28, -1), (30, 4), (42, -2), (45, -4), (50, -1), (63, 3), (70, -1), (75, 1), (98, 1), (105, -1), (147, -1), (175, 2), (245, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, 1), (18, -1), (20, -4), (28, -2), (30, 3), (42, 1), (45, 1), (50, 3), (63, 1), (70, -2), (75, -3), (98, 2), (105, 2), (147, -3), (245, 3), (343, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -2), (42, 2), (50, 4), (63, -2), (105, 6), (125, -2), (147, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(8, -1), (12, 1), (18, 1), (20, 4), (27, -1), (28, -3), (30, -4), (42, 2), (50, -1), (63, 1), (70, 1), (75, 1), (98, 1), (105, 1), (147, -1), (175, -2), (245, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, 1), (20, -1), (27, -1), (28, -1), (30, -3), (42, -1), (45, 4), (50, 3), (63, 2), (70, -2), (75, -3), (98, 3), (105, 2), (147, -2), (245, -3), (343, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(28, 1), (30, -2), (42, -2), (50, 2), (63, 1), (70, 3), (75, 2), (98, -1), (105, 3), (125, -2), (147, -1), (245, -4), (343, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(28, -2), (42, 2), (45, -2), (70, 6), (75, 4), (98, -2), (125, -2)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, 2)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(28, -4), (42, 4), (45, -4), (70, 12), (75, 8), (98, -4), (125, -4)] := by
  change add (mul [(1, 2)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -4)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(28, -8), (30, 8), (42, 12), (45, -4), (50, -8), (63, -4), (105, -12), (125, 4), (147, 4), (245, 16), (343, -4)] := by
  change add (mul [(1, -4)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 4)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 4), (20, -4), (27, -4), (28, -12), (30, -4), (42, 8), (45, 12), (50, 4), (63, 4), (70, -8), (75, -12), (98, 12), (105, -4), (125, 4), (147, -4), (245, 4)] := by
  change add (mul [(1, 4)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -3)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, 3), (12, 1), (18, -3), (20, -16), (27, -1), (28, -3), (30, 8), (42, 2), (45, 12), (50, 7), (63, 1), (70, -11), (75, -15), (98, 9), (105, -7), (125, 4), (147, -1), (175, 6), (245, 1)] := by
  change add (mul [(1, -3)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, 3), (12, 1), (18, -3), (20, -20), (27, -1), (28, -3), (30, 8), (42, 6), (45, 12), (50, 15), (63, -3), (70, -11), (75, -15), (98, 9), (105, 5), (147, -5), (175, 6), (245, 1)] := by
  change add (mul [(1, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -4)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -1), (12, 1), (18, 1), (20, -4), (27, -1), (28, 5), (30, -4), (42, 2), (45, 8), (50, 3), (63, -7), (70, -3), (75, -3), (98, 1), (105, -3), (147, 7), (175, 6), (245, -11), (343, 4)] := by
  change add (mul [(1, -4)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 3)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, 2), (12, -2), (18, -2), (20, -4), (27, 2), (28, 2), (30, 8), (42, -4), (45, -4), (63, 2), (70, -6), (98, 4), (105, -6), (147, 4), (175, 12), (245, -14), (343, 4)] := by
  change add (mul [(1, 3)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, 4), (12, -4), (18, -4), (20, -2), (27, 4), (28, -2), (30, 4), (42, 4), (45, -2), (63, -2), (70, -4), (105, -4), (175, 8), (245, -10), (343, 6)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(175, 6), (245, -12), (343, 6)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 6, nonzeroFactors := [(3, 0), (2, 4), (2, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((6 : Int) ≠ 0) && isZero (sub
    (mul (constant 6) (mul target (product primeKey [(3, 0), (2, 4), (2, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1208b688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1208b688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern254

#print axioms Pattern254.checked
#print axioms Pattern254.target_value
#print axioms Pattern254.forced

namespace Pattern255

private abbrev tbl := table 5 4 0x1328b688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -2), (70, 2), (105, 6), (175, -2), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 2), (20, 1), (27, -1), (28, -1), (42, -1), (45, -1), (50, -1), (63, 2), (75, 1), (98, 2), (105, -2), (147, 2), (175, 1), (245, -1), (343, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (30, 2), (45, -2), (75, -2), (98, 4), (105, 6), (343, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -2), (20, 1), (27, 1), (28, -1), (30, 1), (45, -2), (50, -2), (63, 1), (75, -2), (98, 1), (105, 2), (125, 1), (147, -1), (175, 1), (245, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 1), (18, -1), (20, -1), (28, -1), (45, 1), (50, 2), (63, 1), (70, -1), (75, -1), (98, 2), (105, -2), (125, -1), (147, -1), (175, 2), (245, 2), (343, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (42, 2), (50, 4), (63, -2), (105, 6), (125, -2), (147, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, 3), (42, -2), (45, -3), (50, -1), (63, 2), (70, 1), (75, -3), (105, 5), (125, 1), (175, -1), (245, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, 1), (27, -1), (30, -1), (42, -3), (45, 1), (63, 3), (70, 2), (75, 1), (105, -5), (147, 3), (245, -2)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(30, -2), (42, 1), (63, -1), (70, 3), (75, 2), (98, -1), (105, 5), (147, -1), (175, -3), (245, -3), (343, 1)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, -2)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(30, 4), (42, -2), (63, 2), (70, -6), (75, -4), (98, 2), (105, -10), (147, 2), (175, 6), (245, 6), (343, -2)] := by
  change add (mul [(1, -2)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, 2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(18, 2), (27, -2), (30, 2), (42, -8), (45, 2), (63, 8), (70, -2), (75, -2), (98, 2), (105, -20), (147, 8), (175, 6), (245, 2), (343, -2)] := by
  change add (mul [(1, 2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(18, 2), (27, -2), (30, -4), (42, -4), (45, 8), (50, 2), (63, 4), (70, -4), (75, 4), (98, 2), (105, -30), (125, -2), (147, 8), (175, 8), (245, 4), (343, -2)] := by
  change add (mul [(1, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, 2), (20, -2), (27, -2), (30, -4), (42, -2), (45, 8), (50, 6), (63, 2), (70, -4), (75, 4), (98, 2), (105, -24), (125, -4), (147, 6), (175, 8), (245, 4), (343, -2)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -2), (18, 4), (27, -2), (28, 2), (30, -4), (42, -2), (45, 6), (50, 2), (70, -2), (75, 6), (98, -2), (105, -20), (125, -2), (147, 8), (175, 4)] := by
  change add (mul [(1, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, 2), (30, -2), (42, -2), (45, 2), (50, -2), (63, 2), (70, -2), (75, 2), (105, -16), (147, 6), (175, 6), (245, -2)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 2), (28, -2), (42, -2), (50, -2), (63, 2), (70, -2), (98, 4), (105, -10), (147, 6), (175, 6), (245, -2), (343, -2)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 2), (18, -4), (27, 2), (45, 2), (63, -2), (70, -2), (75, -2), (105, -6), (147, 2), (175, 4)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(45, 2), (63, -2), (75, -2), (147, 2), (175, 2), (245, -2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 3), (1, 4), (2, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 3), (1, 4), (2, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1328b688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1328b688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern255

#print axioms Pattern255.checked
#print axioms Pattern255.target_value
#print axioms Pattern255.forced

end Erdos132.FiveCatalogueGram
