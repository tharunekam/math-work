import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern224

private abbrev tbl := table 5 4 0xa6d1688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (28, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, -6), (20, -1), (28, -1), (30, 4), (42, 4), (50, 2), (70, -4), (98, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (20, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -2), (20, -1), (28, 1), (30, -4), (42, 4), (50, 6), (70, -4), (98, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (18, 2), (20, -1), (28, 1), (30, -4), (42, 4), (50, 2), (70, 4), (98, -6)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 2), (18, -4), (20, 2), (28, -2), (30, 8), (42, -8), (50, -4), (70, -8), (98, 12)] := by
  change add (mul [(1, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 4), (18, -8), (50, 8), (70, -16), (98, 8)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 4), (18, -10), (20, -2), (30, 4), (42, 4), (50, 6), (70, -12), (98, 6)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 2), (18, 2), (28, 2), (30, -4), (42, -4), (50, 2), (70, -4), (98, 2)] := by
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
  { palette := 4, word := 0xa6d1688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0xa6d1688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern224

#print axioms Pattern224.checked
#print axioms Pattern224.target_value
#print axioms Pattern224.forced

namespace Pattern225

private abbrev tbl := table 5 4 0x1a6d1688
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (28, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (20, -1), (30, 4), (50, 2), (70, -4), (98, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -1), (28, 2), (30, -2), (50, 6), (70, -6)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, -1), (30, -2), (42, 4), (50, 2), (70, 2), (98, -4)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(20, 1), (30, 2), (42, -4), (50, -2), (70, -2), (98, 4)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(28, 2), (42, -4), (50, 4), (70, -8), (98, 4)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 2), (20, 1), (28, 2), (30, -4), (42, -4), (50, 2), (70, -4), (98, 2)] := by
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
  { palette := 4, word := 0x1a6d1688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a6d1688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern225

#print axioms Pattern225.checked
#print axioms Pattern225.target_value
#print axioms Pattern225.forced

namespace Pattern226

private abbrev tbl := table 5 4 0x1b6d1688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (28, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (28, -1), (30, 2), (42, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (28, -2), (42, 8)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(28, 1), (30, -2), (50, 2), (70, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(28, -1), (30, -2), (42, 4), (70, 4), (98, -4)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(28, 1), (30, 2), (42, -4), (70, -4), (98, 4)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(28, 3), (30, -2), (42, -4), (50, 4), (70, -8), (98, 4)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, -2), (28, 1), (30, -2), (42, 4), (50, 4), (70, -8), (98, 4)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 4), (28, 4), (30, -8), (42, -2), (50, 4), (70, -8), (98, 4)] := by
  change add (mul [(1, -3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(42, 6)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 6, nonzeroFactors := [(0, 0), (1, 0), (3, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((6 : Int) ≠ 0) && isZero (sub
    (mul (constant 6) (mul target (product primeKey [(0, 0), (1, 0), (3, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b6d1688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b6d1688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern226

#print axioms Pattern226.checked
#print axioms Pattern226.target_value
#print axioms Pattern226.forced

namespace Pattern227

private abbrev tbl := table 5 5 0x118d1688
private def codes : List Nat := [0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -1), (20, 1), (42, 2), (44, -1), (70, -2), (154, 2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (42, 8), (98, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -1), (20, 1), (42, 2), (44, 1), (70, -2), (154, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (20, -1), (42, 4), (44, 1), (70, 4), (98, -2), (154, -4)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, -2), (70, 8), (98, -2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(20, -2), (70, 8), (98, -2)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 2), (42, -8), (44, -2), (98, 2), (154, 8)] := by
  change add (mul [(1, -2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 2), (42, -4), (70, -4), (98, 2), (154, 4)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -2), (20, 2), (42, 4), (70, -4), (154, 4)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(44, 2)] := by
  change add (mul [(1, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (0, 0), (4, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (0, 0), (4, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x118d1688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x118d1688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern227

#print axioms Pattern227.checked
#print axioms Pattern227.target_value
#print axioms Pattern227.forced

namespace Pattern228

private abbrev tbl := table 5 5 0xa8d1688
private def codes : List Nat := [0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, 1), (18, -6), (20, -1), (30, 4), (42, 2), (44, -1), (50, 2), (66, 2), (70, -2), (110, -2), (154, 2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (20, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (18, -2), (20, -1), (30, -4), (42, 2), (44, 1), (50, 6), (66, 2), (70, -2), (110, -2), (154, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (18, 2), (20, -1), (30, -4), (42, 4), (44, 1), (50, 2), (70, 4), (98, -2), (154, -4)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (18, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -2), (18, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, -6), (20, 2), (30, 12), (42, -4), (44, -2), (50, -6), (70, -4), (98, 2), (154, 8)] := by
  change add (mul [(1, -2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 2), (18, -10), (30, 4), (50, 6), (66, 4), (70, -8), (98, 2), (110, -4), (154, 4)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 2), (18, -12), (20, -2), (30, 8), (42, 4), (50, 4), (66, 4), (70, -4), (110, -4), (154, 4)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(44, 2)] := by
  change add (mul [(1, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (0, 0), (4, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (0, 0), (4, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0xa8d1688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0xa8d1688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern228

#print axioms Pattern228.checked
#print axioms Pattern228.target_value
#print axioms Pattern228.forced

namespace Pattern229

private abbrev tbl := table 5 5 0x248d1688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (30, 4), (44, -2), (50, -2), (66, 4), (110, 4), (242, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (30, 2), (42, 2), (44, -1), (70, -2), (110, 2), (154, 2), (242, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (42, 4), (44, -2), (66, 4), (98, -2), (154, 4), (242, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, -2), (42, 2), (44, 1), (50, 2), (66, -2), (70, -2), (154, -2), (242, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, -2), (42, 2), (44, -1), (66, 2), (70, 2), (98, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(44, -2), (50, -2), (70, 4), (98, -2), (110, 4), (154, 4), (242, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(44, -2), (50, -2), (70, 4), (98, -2), (110, 4), (154, 4), (242, -2)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, 4), (42, -4), (50, -2), (66, -4), (98, 2), (154, 4), (242, 2)] := by
  change add (mul [(1, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(44, 2), (50, 2), (66, -8), (70, -4), (98, 2), (242, 6)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, -2), (42, 4), (50, 2), (66, -4), (70, -4), (154, 4), (242, 4)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 2), (30, -4), (44, 2), (50, 2), (66, -4), (110, -4), (242, 8)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(242, 6)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 6, nonzeroFactors := [(0, 0), (4, 0), (4, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((6 : Int) ≠ 0) && isZero (sub
    (mul (constant 6) (mul target (product primeKey [(0, 0), (4, 0), (4, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x248d1688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x248d1688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern229

#print axioms Pattern229.checked
#print axioms Pattern229.target_value
#print axioms Pattern229.forced

namespace Pattern230

private abbrev tbl := table 5 4 0x1a2d9688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 4), (42, 4), (70, -2), (75, -2), (105, 4), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (20, -1), (28, 1), (30, 1), (42, 1), (50, 1), (98, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (20, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (20, -1), (28, 1), (30, -2), (42, -2), (50, 2), (70, 2), (75, 1), (98, -2), (105, -2), (125, -1), (147, 1), (175, 3), (245, -3), (343, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 1), (20, -1), (28, -1), (30, -1), (42, -1), (50, 1), (70, 2), (98, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(28, -2), (70, 2), (98, 4), (175, -2), (245, 4), (343, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(2, 4)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(56, -8), (140, 8), (196, 16), (350, -8), (490, 16), (686, -8)] := by
  change add (mul [(2, 4)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, -3), (5, 8)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(24, -3), (40, 3), (56, -5), (60, 11), (84, 3), (100, -11), (140, -6), (150, -8), (196, 13), (210, -8), (250, 8), (350, 8), (490, 24), (686, -8)] := by
  change add (mul [(2, -3), (5, 8)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, 8)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(24, 5), (40, -5), (56, 3), (60, -5), (84, -13), (100, 5), (140, 10), (196, -3), (210, -24), (294, 8), (350, 32)] := by
  change add (mul [(2, 8)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, -1), (5, 1), (7, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(24, 5), (36, 2), (40, -3), (56, 3), (60, -9), (84, -17), (90, -2), (100, 5), (126, -2), (140, 4), (150, 4), (196, -1), (210, -16), (250, -2), (294, 12), (350, 34), (490, 2), (686, -2)] := by
  change add (mul [(2, -1), (5, 1), (7, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, -3), (3, 2), (5, 2), (7, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(24, 8), (60, -16), (84, -16), (140, 8), (150, 8), (210, -16), (294, 8), (350, 32)] := by
  change add (mul [(2, -3), (3, 2), (5, 2), (7, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, 4)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(350, 32)] := by
  change add (mul [(2, 4)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 32, nonzeroFactors := [(0, 0), (2, 0), (2, 0), (3, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((32 : Int) ≠ 0) && isZero (sub
    (mul (constant 32) (mul target (product primeKey [(0, 0), (2, 0), (2, 0), (3, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1a2d9688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a2d9688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern230

#print axioms Pattern230.checked
#print axioms Pattern230.target_value
#print axioms Pattern230.forced

namespace Pattern231

private abbrev tbl := table 5 4 0xb64a688
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, 1), (27, -3), (28, -2), (30, -5), (42, 3), (45, 1), (50, 1), (63, 3), (70, 4), (75, 3), (98, -1), (105, -1), (125, -1), (147, -1), (175, -2), (245, 1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, 2), (27, -4), (28, -2), (30, -2), (42, 2), (45, 2), (63, 4), (70, 4), (105, 2), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -1), (18, 2), (27, 1), (30, 2), (42, -2), (45, -4), (50, -1), (63, 2), (70, 2), (75, 1), (98, -1), (105, 2), (147, -2), (175, 1), (245, -2), (343, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -1), (27, 3), (45, -2), (63, -1), (70, 2), (75, 1), (98, -2), (105, -2), (147, 1), (175, -2), (245, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -3), (27, 1), (30, 1), (42, 3), (45, 3), (75, -3), (105, -1), (125, 1), (175, -3), (245, 3), (343, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, 3), (27, -1), (30, -1), (42, -3), (45, -3), (75, 3), (105, 1), (125, -1), (175, 3), (245, -3), (343, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 2), (27, 2), (30, -1), (42, -3), (45, -5), (63, -1), (70, 2), (75, 4), (98, -2), (105, -1), (125, -1), (147, 1), (175, 1), (245, -1), (343, 1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 1), (27, 1), (30, -3), (42, -1), (45, -1), (50, 1), (63, -3), (75, 3), (98, -1), (105, -3), (125, -1), (147, 3), (245, 1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 1), (18, 2), (27, -3), (28, -2), (30, -5), (42, 1), (45, 1), (50, 1), (63, 1), (70, 4), (75, 3), (98, -1), (105, -1), (125, -1), (147, 1), (175, -2), (245, 1)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(18, 2), (42, -2), (63, -2), (147, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 0), (0, 4), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 0), (0, 4), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0xb64a688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0xb64a688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern231

#print axioms Pattern231.checked
#print axioms Pattern231.target_value
#print axioms Pattern231.forced

namespace Pattern232

private abbrev tbl := table 5 4 0x1368a688
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, 1), (20, 1), (27, -1), (28, -2), (30, -3), (42, 2), (45, -1), (50, -2), (63, 2), (70, 5), (75, 1), (98, -1), (105, 1), (125, 1), (147, -1), (175, -3), (245, 1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (42, 2), (45, -2), (70, 4), (105, 6), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -1), (20, -1), (30, 2), (42, 2), (45, 1), (50, 2), (63, 1), (70, -2), (75, -2), (98, -1), (105, -2), (125, -1), (175, 6), (245, -4), (343, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(27, -1), (30, -1), (45, 2), (63, 4), (70, 2), (75, 1), (98, -2), (105, -7), (147, 1), (175, -2), (245, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, -2), (63, 1), (70, 3), (75, 2), (105, 2), (147, -2), (175, -7), (245, 5), (343, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, 2), (63, -1), (70, -3), (75, -2), (105, -2), (147, 2), (175, 7), (245, -5), (343, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(27, -1), (30, 1), (45, 2), (63, 3), (70, -1), (75, -1), (98, -2), (105, -9), (147, 3), (175, 5), (245, -3), (343, 1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, 1), (20, 1), (27, -1), (30, -1), (42, -2), (45, 1), (50, -2), (63, 2), (70, 1), (75, 1), (98, -1), (105, -7), (125, 1), (147, 3), (175, -1), (245, 1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 1), (20, 1), (27, -1), (28, -2), (30, -1), (45, -1), (50, -2), (63, 2), (70, 5), (75, 1), (98, -1), (105, -1), (125, 1), (147, 1), (175, -3), (245, 1)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2), (42, -2), (105, -2), (147, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 0), (0, 4), (2, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 0), (0, 4), (2, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1368a688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1368a688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern232

#print axioms Pattern232.checked
#print axioms Pattern232.target_value
#print axioms Pattern232.forced

namespace Pattern233

private abbrev tbl := table 5 5 0x2390a688
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, 1), (27, -1), (28, -1), (30, -2), (42, 1), (45, 1), (50, 1), (63, 2), (70, 3), (75, 1), (99, -2), (110, -2), (125, -1), (154, -1), (175, -2), (231, -1), (242, 1), (275, 2), (363, 1), (385, 1), (605, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (30, -2), (42, 2), (66, 2), (70, 4), (99, -2), (105, 2), (147, -2), (165, 2), (175, -2), (231, 4), (363, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -1), (28, -1), (42, 2), (50, -1), (63, 1), (66, 2), (70, 2), (98, 1), (99, 1), (105, -2), (110, 2), (154, -4), (165, -2), (175, 1), (242, -1), (245, -2), (275, 1), (385, 4), (539, 1), (605, -2), (847, -2), (1331, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(27, -1), (42, -1), (63, 4), (70, 2), (75, 1), (99, 2), (105, -2), (147, 2), (154, -2), (165, -2), (175, -2), (231, -5), (363, 1), (385, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(45, -1), (63, 1), (66, -2), (70, 1), (98, -1), (99, 1), (105, 2), (125, 1), (154, 3), (165, 2), (175, -3), (231, -2), (245, 2), (275, -3), (385, -3), (539, -1), (605, 3), (847, 2), (1331, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(45, -1), (63, 1), (66, -2), (70, 1), (98, -1), (99, 1), (105, 2), (125, 1), (154, 3), (165, 2), (175, -3), (231, -2), (245, 2), (275, -3), (385, -3), (539, -1), (605, 3), (847, 2), (1331, -1)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(27, 1), (42, 1), (45, -1), (63, -3), (66, -2), (70, -1), (75, -1), (98, -1), (99, -1), (105, 4), (125, 1), (147, -2), (154, 5), (165, 4), (175, -1), (231, 3), (245, 2), (275, -3), (363, -1), (385, -5), (539, -1), (605, 3), (847, 2), (1331, -1)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, -1), (27, 1), (28, -1), (42, 3), (45, -1), (50, -1), (63, -2), (70, 1), (75, -1), (105, 2), (110, 2), (125, 1), (147, -2), (154, 1), (165, 2), (231, 3), (242, -1), (275, -2), (363, -1), (385, -1), (605, 1)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, -1), (27, 1), (28, 1), (30, 2), (42, 1), (45, -1), (50, -1), (63, -2), (66, -2), (70, -3), (75, -1), (99, 2), (110, 2), (125, 1), (154, 1), (175, 2), (231, -1), (242, -1), (275, -2), (363, 1), (385, -1), (605, 1)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(42, 2), (66, -2), (231, -2), (363, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 0), (0, 5), (3, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 0), (0, 5), (3, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x2390a688, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x2390a688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern233

#print axioms Pattern233.checked
#print axioms Pattern233.target_value
#print axioms Pattern233.forced

namespace Pattern234

private abbrev tbl := table 5 6 0x23b0a688
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, 1), (27, -1), (28, -1), (30, -2), (42, 1), (44, 1), (45, 1), (50, 1), (52, -1), (63, 2), (66, -1), (70, 3), (75, 1), (78, 1), (99, -2), (110, -3), (125, -1), (130, 1), (175, -2), (182, -1), (273, -1), (275, 2), (286, 1), (429, 1), (455, 1), (715, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (30, -2), (42, 2), (66, 2), (70, 4), (99, -2), (105, 2), (147, -2), (165, 2), (175, -2), (231, 4), (363, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -1), (28, -1), (42, 2), (44, -1), (50, -1), (52, 1), (63, 1), (66, 2), (70, 2), (98, 1), (99, 1), (105, -2), (110, 2), (154, -2), (165, -2), (175, 1), (182, -2), (242, 1), (245, -2), (275, 1), (286, -2), (385, 4), (605, -2), (637, 1), (1001, -2), (1573, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(27, -1), (42, -1), (63, 4), (66, -1), (70, 2), (75, 1), (78, 1), (99, 2), (105, -2), (147, 2), (165, -2), (175, -2), (182, -2), (231, -4), (273, -1), (363, 2), (429, -1), (455, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(45, -1), (63, 1), (66, -2), (70, 1), (98, -1), (99, 1), (105, 2), (110, 1), (125, 1), (130, -1), (154, 2), (165, 2), (175, -3), (182, 1), (242, -1), (245, 2), (273, -2), (275, -3), (286, 1), (385, -4), (455, 1), (605, 2), (637, -1), (715, 1), (1001, 2), (1573, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(45, -1), (63, 1), (66, -2), (70, 1), (98, -1), (99, 1), (105, 2), (110, 1), (125, 1), (130, -1), (154, 2), (165, 2), (175, -3), (182, 1), (242, -1), (245, 2), (273, -2), (275, -3), (286, 1), (385, -4), (455, 1), (605, 2), (637, -1), (715, 1), (1001, 2), (1573, -1)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(27, 1), (42, 1), (45, -1), (63, -3), (66, -1), (70, -1), (75, -1), (78, -1), (98, -1), (99, -1), (105, 4), (110, 1), (125, 1), (130, -1), (147, -2), (154, 2), (165, 4), (175, -1), (182, 3), (231, 4), (242, -1), (245, 2), (273, -1), (275, -3), (286, 1), (363, -2), (385, -4), (429, 1), (455, -1), (605, 2), (637, -1), (715, 1), (1001, 2), (1573, -1)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, -1), (27, 1), (28, -1), (42, 3), (44, -1), (45, -1), (50, -1), (52, 1), (63, -2), (66, 1), (70, 1), (75, -1), (78, -1), (105, 2), (110, 3), (125, 1), (130, -1), (147, -2), (165, 2), (182, 1), (231, 4), (273, -1), (275, -2), (286, -1), (363, -2), (429, 1), (455, -1), (715, 1)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, -1), (27, 1), (28, 1), (30, 2), (42, 1), (44, -1), (45, -1), (50, -1), (52, 1), (63, -2), (66, -1), (70, -3), (75, -1), (78, -1), (99, 2), (110, 3), (125, 1), (130, -1), (175, 2), (182, 1), (273, -1), (275, -2), (286, -1), (429, 1), (455, -1), (715, 1)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(42, 2), (66, -2), (273, -2), (429, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 0), (0, 6), (3, 5)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 0), (0, 6), (3, 5)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 6, word := 0x23b0a688, codes := codes, equations := [equation] }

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
      x (colour (k := 6) 0x23b0a688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern234

#print axioms Pattern234.checked
#print axioms Pattern234.target_value
#print axioms Pattern234.forced

namespace Pattern235

private abbrev tbl := table 5 4 0x1b2d2688
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 6), (45, -2), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 1), (45, -1), (50, 1), (75, 2), (125, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (30, -3), (50, 1)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 2), (30, -6), (50, 2)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 4), (18, -2), (30, -6), (45, 2), (75, -4), (125, 2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2), (18, -2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0), (0, 2)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0), (0, 2)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b2d2688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b2d2688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern235

#print axioms Pattern235.checked
#print axioms Pattern235.target_value
#print axioms Pattern235.forced

namespace Pattern236

private abbrev tbl := table 5 4 0x1b4d2688
private def codes : List Nat := [0x3213210, 0x3214210]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 2), (45, -2), (50, 4), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (45, -1), (50, 2), (75, 2), (125, -1)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 2), (45, 2), (50, -4), (75, -4), (125, 2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(30, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 4, word := 0x1b4d2688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b4d2688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern236

#print axioms Pattern236.checked
#print axioms Pattern236.target_value
#print axioms Pattern236.forced

namespace Pattern237

private abbrev tbl := table 5 4 0x1b6d2688
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 2), (45, -2), (70, 6), (75, 4), (98, -2), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -1), (30, -1), (42, 1), (45, -1), (50, 1), (70, 1), (75, 2), (125, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, 1), (30, -1), (50, 1), (70, -2)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(28, 2), (30, -2), (50, 2), (70, -4)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, 4), (42, -2), (45, 2), (70, -6), (75, -4), (125, 2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 4, word := 0x1b6d2688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b6d2688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern237

#print axioms Pattern237.checked
#print axioms Pattern237.target_value
#print axioms Pattern237.forced

namespace Pattern238

private abbrev tbl := table 5 4 0x1a29a688
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -1), (18, 1), (20, -1), (28, 1), (50, 2), (63, -1), (75, 1), (98, -1), (125, 1), (147, 1), (175, -3), (245, 1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (30, 2), (45, -2), (50, 2), (70, 2), (75, 2), (105, 2), (125, -2), (175, 2), (245, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (20, -1), (28, -1), (30, -1), (42, -2), (50, 2), (70, 1), (75, -2), (98, 2), (105, 1), (125, 1), (147, 1), (343, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, 1), (45, -2), (50, 1), (70, -1), (105, 3), (125, -3), (175, 3), (245, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, 1), (30, -2), (42, -2), (50, 3), (63, -1), (70, -2), (75, -1), (98, 1), (105, 2), (125, -1), (147, 2), (175, -2), (245, 2), (343, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, 1), (30, -2), (42, -2), (50, 3), (63, -1), (70, -2), (75, -1), (98, 1), (105, 2), (125, -1), (147, 2), (175, -2), (245, 2), (343, -1)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 1), (30, -3), (42, -2), (45, 2), (50, 2), (63, -1), (70, -1), (75, -1), (98, 1), (105, -1), (125, 2), (147, 2), (175, -5), (245, 3), (343, -1)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -1), (18, 1), (20, 1), (28, 1), (30, -2), (45, 2), (63, -1), (70, -2), (75, 1), (98, -1), (105, -2), (125, 1), (147, 1), (175, -5), (245, 3)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -1), (18, 1), (20, -1), (28, 1), (50, 2), (63, -1), (75, 3), (98, -1), (125, -1), (147, 1), (175, -3), (245, 1)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(75, 2), (125, -2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (2, 0), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (2, 0), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1a29a688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a29a688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern238

#print axioms Pattern238.checked
#print axioms Pattern238.target_value
#print axioms Pattern238.forced

namespace Pattern239

private abbrev tbl := table 5 4 0x122da688
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 2), (42, 4), (45, -2), (50, 2), (70, -2), (75, 4), (105, 2), (125, -4), (147, -2), (175, 2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 1), (30, -4), (42, 4), (45, 1), (50, 1), (63, -2), (70, 1), (75, -2), (98, -1), (105, 5), (125, 1), (147, -1), (175, -3), (245, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (42, 2), (63, -2), (70, 6), (98, -2), (105, 4), (175, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (42, -3), (50, -1), (70, 3), (75, 1), (98, -1), (105, -3), (125, -1), (147, 2), (175, 4), (245, -4), (343, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 1), (20, -2), (30, 1), (42, -4), (50, -1), (70, 7), (98, -1), (105, -2), (147, 2), (175, 2), (245, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(20, -2), (70, 6), (175, -2), (245, 4), (343, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(30, 3), (42, -2), (45, -2), (75, 5), (105, -4), (125, -3), (147, 2), (175, 3), (245, -1)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(3, -4)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(90, -12), (126, 8), (135, 8), (225, -20), (315, 16), (375, 12), (441, -8), (525, -12), (735, 4)] := by
  change add (mul [(3, -4)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(2, -2), (3, 2), (5, 4)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(40, 4), (60, -4), (90, -12), (100, -8), (126, 8), (135, 8), (140, -12), (210, 12), (225, -20), (315, 16), (350, 28), (375, 12), (441, -8), (490, -8), (525, -16), (686, 4), (735, 12), (875, -8), (1029, -4), (1225, 16), (1715, -8)] := by
  change add (mul [(2, -2), (3, 2), (5, 4)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, 5), (3, -3), (5, -13)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(24, 5), (36, -3), (40, -6), (60, -6), (84, -20), (90, -15), (100, 13), (126, 20), (135, 8), (140, 23), (150, -10), (196, -5), (210, 33), (225, -20), (250, 13), (294, 13), (315, 22), (350, -53), (375, 12), (441, -14), (490, -5), (525, 4), (686, 4), (735, -8), (875, -34), (1029, -4), (1225, 42), (1715, -8)] := by
  change add (mul [(2, 5), (3, -3), (5, -13)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, -5), (3, 9), (5, 11)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(36, 6), (40, -6), (60, 5), (84, -5), (90, -15), (100, 18), (126, -7), (135, 8), (140, 8), (150, -24), (210, 42), (225, -11), (250, 7), (294, -6), (315, -5), (350, -40), (375, 14), (441, 4), (490, 4), (525, 7), (625, -11), (686, -1), (735, -22), (875, 10), (1029, 5), (1225, -2), (1715, 3)] := by
  change add (mul [(2, -5), (3, 9), (5, 11)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, -3), (5, 9), (7, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(36, 6), (60, 5), (84, -11), (90, -15), (126, -1), (135, 8), (140, -12), (150, -24), (196, 6), (210, 48), (225, -11), (250, 7), (294, -4), (315, -23), (350, 20), (375, 14), (441, 2), (490, -8), (525, 43), (625, -11), (686, -3), (735, -18), (875, -8), (1029, 5), (1225, -4), (1715, 3)] := by
  change add (mul [(2, -3), (5, 9), (7, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, 6), (5, -13), (7, -3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(24, -6), (36, 12), (60, -6), (84, 16), (90, -22), (100, 6), (126, -16), (135, 8), (140, -6), (150, 16), (210, 38), (225, -24), (294, -22), (350, -14), (375, 40), (441, 8), (490, 8), (525, -16), (625, -24), (735, -20), (875, 28), (1029, 8), (1225, -8)] := by
  change add (mul [(2, 6), (5, -13), (7, -3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, -3), (3, 4), (5, -6), (7, 4)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(36, 4), (84, -4), (90, -8), (210, 8), (225, 4), (525, -4)] := by
  change add (mul [(2, -3), (3, 4), (5, -6), (7, 4)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(1, 0), (0, 3), (0, 3), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(1, 0), (0, 3), (0, 3), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x122da688, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x122da688 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern239

#print axioms Pattern239.checked
#print axioms Pattern239.target_value
#print axioms Pattern239.forced

end Erdos132.FiveCatalogueGram
