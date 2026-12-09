import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern080

private abbrev tbl := table 5 3 0x1148a440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (20, -2), (30, 10), (75, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, 2), (20, -2), (50, 2), (75, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (20, -2), (30, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -2), (18, 6), (20, 2), (30, -7)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (18, 2), (20, 2), (30, 1), (50, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -2), (20, -2), (30, 8)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -2), (18, 4), (20, 2), (30, -1), (45, -3), (50, -2), (75, 3)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(12, -2), (18, 4), (20, 2), (30, -1), (45, -1), (50, -4), (75, -1), (125, 2)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, -3)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, 6), (18, -12), (20, -6), (30, 3), (45, 3), (50, 12), (75, 3), (125, -6)] := by
  change add (mul [(1, -3)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 4), (18, -8), (20, -4), (30, 2), (50, 10), (75, 6), (125, -6)] := by
  change add (mul [(1, 1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 3)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 4), (18, -14), (20, -10), (30, 26), (50, 10), (75, 6), (125, -6)] := by
  change add (mul [(1, 3)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -11)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 26), (18, -36), (20, -32), (30, 15), (50, 32), (75, 6), (125, -6)] := by
  change add (mul [(1, -11)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 11)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 4), (18, 30), (20, -10), (30, -62), (50, 32), (75, 6), (125, -6)] := by
  change add (mul [(1, 11)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -3)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 4), (18, 36), (20, -4), (30, -80), (50, 20), (75, 6)] := by
  change add (mul [(1, -3)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -10)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 4), (18, 16), (20, 16), (30, -80), (75, 16)] := by
  change add (mul [(1, -10)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 8)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 4)] := by
  change add (mul [(1, 8)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x1148a440, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x1148a440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern080

#print axioms Pattern080.checked
#print axioms Pattern080.target_value
#print axioms Pattern080.forced

namespace Pattern081

private abbrev tbl := table 5 3 0xa48a440
private def codes : List Nat := [0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, -1), (50, 5), (125, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (50, 8), (125, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -1), (20, 1), (50, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (20, 1), (30, 4), (50, -3)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (30, 8), (50, -2)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -2), (30, 8), (50, -2)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -4)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 2), (20, -4), (30, -8), (50, 10)] := by
  change add (mul [(1, -4)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, -2), (30, -8), (50, 8)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 4)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, -10), (30, -8), (50, 40), (125, -8)] := by
  change add (mul [(1, 4)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -8)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 6)] := by
  change add (mul [(1, -8)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 6, nonzeroFactors := [(0, 0), (0, 0), (2, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((6 : Int) ≠ 0) && isZero (sub
    (mul (constant 6) (mul target (product primeKey [(0, 0), (0, 0), (2, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0xa48a440, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0xa48a440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern081

#print axioms Pattern081.checked
#print axioms Pattern081.target_value
#print axioms Pattern081.forced

namespace Pattern082

private abbrev tbl := table 5 4 0x1b6ca440
private def codes : List Nat := [0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 3), (50, 2), (70, -1), (75, -2), (105, 1), (125, -1), (175, 2), (245, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (50, 4), (70, 4), (125, -4), (175, 4), (245, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -1), (18, 2), (28, 1), (42, -3), (50, 1), (70, -2), (75, -2), (98, 1), (105, 2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (28, 1), (30, 1), (42, 2), (50, 1), (70, -1), (75, -2), (98, -2), (105, 3), (125, -1), (147, -1), (175, 3), (245, -3), (343, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -2), (28, -2), (30, 2), (42, 6), (75, -2), (105, 4), (147, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -1), (18, 1), (28, 1), (30, 2), (42, -1), (45, -2), (50, -1), (63, 1), (75, 1), (105, 2), (147, -2), (175, 1), (245, -2), (343, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -1), (28, 1), (30, 3), (42, 2), (50, -1), (70, -3), (75, -2), (98, -2), (105, 1), (125, 1), (147, -1), (175, 1), (245, -1), (343, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, -1), (28, -2), (30, 1), (42, 4), (45, 2), (63, -1), (70, 1), (75, -3), (98, 1), (105, -1), (125, 1), (175, -3), (245, 3), (343, -1)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 1)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(18, -1), (28, -2), (30, 1), (42, 4), (45, 2), (63, -1), (70, 1), (75, -3), (98, 1), (105, -1), (125, 1), (175, -3), (245, 3), (343, -1)] := by
  change add (mul [(1, 1)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 2), (18, -1), (28, -4), (30, -5), (45, 2), (50, 2), (63, -1), (70, 7), (75, 1), (98, 5), (105, -3), (125, -1), (147, 2), (175, -5), (245, 5), (343, -3)] := by
  change add (mul [(1, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 1), (28, -3), (30, -3), (42, -1), (50, 1), (70, 7), (75, 2), (98, 5), (105, -1), (125, -1), (175, -4), (245, 3), (343, -2)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 1), (18, 2), (28, -1), (30, -5), (42, -7), (50, 1), (70, 7), (75, 4), (98, 5), (105, -5), (125, -1), (147, 2), (175, -4), (245, 3), (343, -2)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -1), (18, 2), (28, 1), (30, -3), (42, -3), (50, 3), (70, 5), (98, 1), (105, 1), (125, -3), (175, 2), (245, -3)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(30, -3), (50, 2), (70, 7), (75, 2), (105, -1), (125, -3), (175, 2), (245, -3)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, 2), (30, -3), (50, -2), (70, 3), (75, 2), (105, -1), (125, 1), (175, -2), (245, -1)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(70, 2), (245, -2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (3, 0), (0, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (3, 0), (0, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b6ca440, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b6ca440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern082

#print axioms Pattern082.checked
#print axioms Pattern082.target_value
#print axioms Pattern082.forced

namespace Pattern083

private abbrev tbl := table 5 3 0x12452440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, -2), (30, 4), (45, -2), (50, 4), (75, 2), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (30, 3), (45, 1), (50, 1), (75, -3), (125, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (20, -2), (30, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (30, -1), (50, 2), (125, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 1), (18, -2), (20, -1), (27, -1), (30, 1), (45, 4), (50, 2), (75, -2), (125, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, 2), (20, -2), (27, -4), (45, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (30, 1), (45, -4), (50, 2), (75, 4), (125, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(12, 1), (18, -1), (20, -1), (30, 1), (50, -1), (75, -2), (125, 2)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, -4)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, -4), (18, 4), (20, 4), (30, -4), (50, 4), (75, 8), (125, -8)] := by
  change add (mul [(1, -4)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 3)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, -1), (18, -2), (20, 1), (27, 3), (30, -1), (45, -12), (50, 10), (75, 20), (125, -11)] := by
  change add (mul [(1, 3)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -5)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, -1), (18, -12), (20, 11), (27, 23), (30, -1), (45, -42), (50, -10), (75, 20), (125, -1)] := by
  change add (mul [(1, -5)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 15)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 14), (18, -42), (20, -4), (27, 8), (30, 14), (45, 18), (50, 20), (75, -10), (125, -16)] := by
  change add (mul [(1, 15)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -8)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 6), (18, -26), (20, 4), (30, 22), (45, 18), (50, 4), (75, -10), (125, -8)] := by
  change add (mul [(1, -8)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -13)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 6), (20, 30), (30, -56), (45, 18), (50, -48), (75, -10), (125, 18)] := by
  change add (mul [(1, -13)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 4)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 6), (20, 22), (30, -44), (45, 22), (50, -44), (75, -22), (125, 22)] := by
  change add (mul [(1, 4)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 11)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 6)] := by
  change add (mul [(1, 11)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12452440, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12452440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern083

#print axioms Pattern083.checked
#print axioms Pattern083.target_value
#print axioms Pattern083.forced

namespace Pattern084

private abbrev tbl := table 5 4 0x83440
private def codes : List Nat := [0x3213210, 0x3214310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(42, 8), (63, -2), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 4), (18, -1), (30, -4), (42, -3), (45, 1), (63, 1), (105, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 4), (18, -1), (30, -4), (42, 1), (45, 1), (63, -1), (105, 1)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -8), (18, 2), (30, 8), (42, -2), (45, -2), (63, 2), (105, -2)] := by
  change add (mul [(1, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(42, -8), (63, 4)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(63, 2), (147, -2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 0), (3, 0), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 0), (3, 0), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x83440, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x83440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern084

#print axioms Pattern084.checked
#print axioms Pattern084.target_value
#print axioms Pattern084.forced

namespace Pattern085

private abbrev tbl := table 5 4 0x483440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (20, 4), (42, 6), (50, -2), (63, -2), (105, 2), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, 2), (20, -4), (28, -5), (42, 3), (50, 2), (70, 5), (98, 1), (105, -1), (147, -1), (245, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -2), (20, 4), (50, -2), (70, 6), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, -2), (12, 5), (18, -1), (20, 4), (30, -5), (42, -3), (45, 1), (50, -2), (63, 1), (105, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(8, -3), (12, 1), (20, 9), (28, 1), (30, -1), (42, -1), (50, -6), (70, -1), (105, 2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(8, -3), (12, 4), (18, -1), (20, 6), (28, 1), (30, -3), (45, 1), (50, -3), (63, -1), (70, -2), (75, -1), (105, 2), (175, 1)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(5, -2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(40, 6), (60, -8), (90, 2), (100, -12), (140, -2), (150, 6), (225, -2), (250, 6), (315, 2), (350, 4), (375, 2), (525, -4), (875, -2)] := by
  change add (mul [(5, -2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, -2), (3, 1), (5, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(16, 6), (24, -5), (36, 1), (40, -18), (56, -2), (60, 5), (84, 3), (90, 1), (100, 18), (126, -1), (140, 2), (150, -2), (210, -7), (225, -2), (250, -6), (315, 4), (350, 2), (375, 2), (875, -2)] := by
  change add (mul [(2, -2), (3, 1), (5, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, 1), (7, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(16, 4), (40, -14), (84, -5), (90, 2), (100, 16), (126, 1), (140, -2), (150, -2), (210, -1), (225, -2), (250, -6), (294, 3), (315, 3), (350, 4), (375, 2), (441, -1), (735, -1), (875, -2)] := by
  change add (mul [(2, 1), (7, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, 2), (3, -1), (5, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(24, 2), (40, -2), (60, -4), (84, -5), (90, 2), (100, 4), (126, 1), (140, 10), (210, -7), (225, -2), (250, -2), (294, 3), (315, 3), (350, -8), (375, 2), (441, -1), (490, -4), (735, 1), (875, -2), (1225, 4)] := by
  change add (mul [(2, 2), (3, -1), (5, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(3, -1), (5, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(40, 2), (90, 2), (100, -4), (126, -2), (150, -2), (210, -6), (225, -2), (250, 2), (294, 2), (315, 4), (350, 2), (375, 2), (490, -2), (525, -2), (875, -2), (1225, 2)] := by
  change add (mul [(3, -1), (5, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(5, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(90, 2), (126, -2), (150, -2), (225, -2), (294, 2), (315, 2), (350, 2), (375, 2), (490, -2), (735, -2), (875, -2), (1225, 2)] := by
  change add (mul [(5, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 3), (1, 3), (1, 4), (2, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 3), (1, 3), (1, 4), (2, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x483440, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x483440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern085

#print axioms Pattern085.checked
#print axioms Pattern085.target_value
#print axioms Pattern085.forced

namespace Pattern086

private abbrev tbl := table 5 4 0x12483440
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(8, -2), (20, 4), (42, 6), (50, -2), (63, -2), (105, 2), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -1), (42, 2), (70, 1), (147, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, -1), (12, 1), (20, 2), (30, -1), (42, 1), (50, -1), (63, -1), (105, 1)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -2), (12, 2), (20, 4), (30, -2), (42, 2), (50, -2), (63, -2), (105, 2)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(8, -2), (12, 2), (20, 4), (28, -2), (30, -2), (42, 6), (50, -2), (63, -2), (70, 2), (105, 2), (147, -2)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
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
  { palette := 4, word := 0x12483440, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x12483440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern086

#print axioms Pattern086.checked
#print axioms Pattern086.target_value
#print axioms Pattern086.forced

namespace Pattern087

private abbrev tbl := table 5 5 0x24883440
private def codes : List Nat := [0x3214310, 0x4214310, 0x4314310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, 1), (20, 2), (30, -4), (42, -2), (44, -2), (45, 1), (63, 1), (66, 3), (99, -1), (105, 1), (110, -2), (231, -1), (242, 2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(8, -1), (20, 4), (30, -1), (42, -1), (44, 1), (50, -2), (66, 1), (70, -1), (105, 2), (154, 1), (242, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -2), (30, 6), (45, -2), (50, -2), (66, 2), (110, 4), (242, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(8, -1), (20, 3), (30, -1), (42, 1), (44, 2), (50, -2), (66, 1), (70, -1), (75, 1), (105, -1), (110, 1), (154, -1), (165, -2), (175, 1), (231, -1), (242, -3), (363, 1), (847, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (20, 1), (30, 2), (44, -1), (45, -1), (50, -2), (63, 1), (66, 3), (75, 1), (99, -1), (105, -2), (110, 3), (175, 1), (231, -2), (242, -1), (363, 1), (385, -2), (847, 1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 1), (20, -1), (30, -2), (44, 1), (45, 1), (50, 2), (63, -1), (66, -3), (75, -1), (99, 1), (105, 2), (110, -3), (175, -1), (231, 2), (242, 1), (363, -1), (385, 2), (847, -1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -1), (12, 1), (20, 2), (30, -3), (42, 1), (44, 3), (45, 1), (63, -1), (66, -2), (70, -1), (99, 1), (105, 1), (110, -2), (154, -1), (165, -2), (231, 1), (242, -2), (385, 2)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(8, -1), (12, -1), (20, 2), (30, 3), (42, 1), (44, 3), (45, -1), (50, -2), (63, -1), (70, -1), (99, 1), (105, 1), (110, 2), (154, -1), (165, -2), (231, 1), (242, -4), (385, 2)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -1), (20, -2), (30, 4), (42, 2), (44, 2), (45, -1), (63, -1), (66, -1), (99, 1), (105, -1), (110, 2), (154, -2), (165, -2), (231, 1), (242, -2), (385, 2)] := by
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
  { palette := 5, word := 0x24883440, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x24883440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern087

#print axioms Pattern087.checked
#print axioms Pattern087.target_value
#print axioms Pattern087.forced

namespace Pattern088

private abbrev tbl := table 5 4 0x1a28b440
private def codes : List Nat := [0x3214310, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(42, -1), (70, 1), (98, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(42, -1), (70, 1), (98, 1)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(42, -1), (70, 1), (98, 1)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(98, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 4, word := 0x1a28b440, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a28b440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern088

#print axioms Pattern088.checked
#print axioms Pattern088.target_value
#print axioms Pattern088.forced

namespace Pattern089

private abbrev tbl := table 5 4 0x1a6cb440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x3214320, 0x4214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (28, -2), (42, 10), (147, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (30, 2), (42, 1), (70, 1), (105, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (50, -2), (70, 10), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (18, 2), (20, -1), (28, 2), (30, 5), (42, -8), (105, -2), (147, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (20, -1), (28, 2), (30, 4), (42, -1), (50, 1), (70, -3), (75, -1), (105, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -1), (18, 1), (20, -1), (28, 2), (30, 4), (42, -3), (45, -1), (70, -1), (105, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -1), (20, -1), (28, 2), (30, 5), (50, 2), (70, -8), (105, -2), (245, 2)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, -1), (28, -2), (30, 2), (42, 3), (45, 1), (50, -1), (70, 3), (75, 1), (105, -5)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(28, -2), (30, 2), (45, -2), (50, -2), (70, 6), (105, 4), (245, -2)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, -1)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(28, 2), (30, -2), (45, 2), (50, 2), (70, -6), (105, -4), (245, 2)] := by
  change add (mul [(1, -1)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -1)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(18, 1), (28, 4), (30, -4), (42, -3), (45, 1), (50, 3), (70, -9), (75, -1), (105, 1), (245, 2)] := by
  change add (mul [(1, -1)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 2), (18, 1), (20, 2), (30, -14), (42, -3), (45, 1), (50, -1), (70, 7), (75, -1), (105, 5), (245, -2)] := by
  change add (mul [(1, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 1), (18, 2), (20, 1), (28, 2), (30, -10), (42, -6), (50, -1), (70, 6), (75, -1), (105, 6), (245, -2)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 2), (18, 2), (20, 2), (30, -14), (42, -5), (50, -2), (70, 9), (105, 5), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 6), (28, 4), (30, -4), (42, -21), (50, -2), (70, 9), (105, 1), (147, 4), (245, -2)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, 6), (28, 6), (30, -4), (42, -21), (70, -1), (105, 1), (147, 4)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 6), (28, 4), (30, -2), (42, -20), (147, 4)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(18, 2), (30, -2)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 4, word := 0x1a6cb440, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a6cb440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern089

#print axioms Pattern089.checked
#print axioms Pattern089.target_value
#print axioms Pattern089.forced

namespace Pattern090

private abbrev tbl := table 5 4 0x12413440
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310, 0x3214320, 0x4214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (63, -2), (70, 4), (105, 4), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -1), (42, 3), (105, -1), (147, -1), (175, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(8, 1), (12, -2), (18, 1), (20, -3), (42, 1), (45, -1), (50, 3), (63, 1), (75, 2), (105, -3), (125, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -2), (20, 1), (30, 3), (50, -2), (70, 2), (75, -1), (105, 1), (125, 1), (175, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(8, 1), (12, -2), (18, 1), (20, -3), (42, 1), (45, -1), (50, 3), (63, -1), (75, 2), (105, 1), (125, -1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(8, 1), (12, -1), (20, -2), (30, 1), (42, 1), (50, 1), (70, -2), (105, -2), (175, 2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, 1), (18, -1), (20, -2), (30, 2), (45, -1), (50, 4), (63, 1), (75, 3), (105, -4), (125, -2)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(20, -2), (30, 2), (45, -2), (50, 4), (75, 4), (125, -2)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 1)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(20, -2), (30, 2), (45, -2), (50, 4), (75, 4), (125, -2)] := by
  change add (mul [(1, 1)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, -1), (18, 1), (45, -1), (63, -1), (75, 1), (105, 4)] := by
  change add (mul [(1, -1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(8, 1), (12, -2), (18, 1), (20, -2), (30, 1), (42, 1), (45, -1), (50, 1), (63, -1), (70, -2), (75, 1), (105, 2), (175, 2)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(8, -1), (12, 2), (18, -1), (20, 4), (30, 1), (42, -1), (45, 1), (50, -5), (63, 1), (70, -2), (75, -3), (125, 2), (175, 2)] := by
  change add (mul [(1, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(8, -1), (12, 4), (18, -1), (20, 3), (30, -2), (42, -1), (45, 1), (50, -3), (63, 1), (70, -4), (75, -2), (105, -1), (125, 1), (175, 4)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 2), (30, -2), (63, 2), (70, -4), (105, -4), (175, 4)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 2), (28, 2), (30, -2), (42, -6), (63, 2), (70, -4), (105, -2), (147, 2), (175, 2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2), (30, -2), (42, -2), (105, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 0), (0, 3), (0, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 0), (0, 3), (0, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x12413440, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x12413440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern090

#print axioms Pattern090.checked
#print axioms Pattern090.target_value
#print axioms Pattern090.forced

namespace Pattern091

private abbrev tbl := table 5 4 0x19453440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (63, -2), (70, 4), (105, 4), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (42, 4), (63, 2), (70, 4), (98, -4), (105, -4), (147, -1), (175, 2), (245, -1), (343, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (42, 4), (63, -2), (70, 4), (105, 4), (175, -2), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(42, -1), (63, 3), (70, 1), (98, -1), (105, -2), (147, -1), (175, -1), (245, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(42, -1), (63, 1), (70, 1), (98, 1), (105, 2), (147, -1), (175, -3), (245, 1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 4)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(42, -4), (63, 4), (70, 4), (98, 4), (105, 8), (147, -4), (175, -12), (245, 4)] := by
  change add (mul [(1, 4)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -4)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(63, -8), (98, 8), (105, 16), (175, -8)] := by
  change add (mul [(1, -4)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(28, 2), (42, -4), (63, -6), (70, -4), (98, 8), (105, 12), (175, -6), (245, 2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, -2), (42, 4), (63, -2), (70, 4), (105, 4), (147, -2), (175, -2), (343, 2)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(343, 2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(3, 0), (3, 0), (3, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(3, 0), (3, 0), (3, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x19453440, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x19453440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern091

#print axioms Pattern091.checked
#print axioms Pattern091.target_value
#print axioms Pattern091.forced

namespace Pattern092

private abbrev tbl := table 5 4 0x1a453440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (63, -2), (70, 4), (105, 4), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (42, 3), (63, 1), (70, 5), (98, -4), (105, -2), (147, -1), (175, 1), (245, -1), (343, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (28, -2), (30, 4), (42, 2), (50, -2), (70, 6), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (42, -1), (45, -3), (50, 2), (63, 3), (70, 1), (75, 3), (98, -1), (105, -2), (125, -1), (147, -1), (175, -1), (245, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 1), (18, -2), (20, -1), (27, -1), (42, 1), (45, 3), (50, 2), (63, 1), (70, -1), (75, -3), (98, 1), (105, 2), (125, 1), (147, -1), (175, -3), (245, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, 2), (27, -4), (28, -2), (30, -4), (42, 4), (45, 4), (50, 2), (63, 2), (70, 4), (75, 4), (98, -2), (105, -4), (125, -4), (175, 2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(2, -9)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(36, -18), (54, 36), (56, 18), (60, 36), (84, -36), (90, -36), (100, -18), (126, -18), (140, -36), (150, -36), (196, 18), (210, 36), (250, 36), (350, -18)] := by
  change add (mul [(2, -9)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, 2), (3, 11), (5, -11)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(24, 2), (36, -11), (40, -2), (54, 12), (56, 18), (60, 14), (81, -11), (84, -34), (90, -8), (100, -3), (126, -5), (135, 44), (140, -38), (150, -20), (189, 11), (196, 20), (210, 18), (225, -66), (250, 16), (294, 9), (315, 11), (350, -13), (375, 44), (441, -11), (490, -9), (525, -55), (625, -11), (735, 22), (875, 33), (1225, -11)] := by
  change add (mul [(2, 2), (3, 11), (5, -11)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, -2), (3, 11), (5, -11), (7, 10)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(36, 4), (54, -12), (56, 18), (60, -8), (84, -22), (90, 20), (100, 4), (126, -42), (140, -50), (150, -4), (189, 54), (196, 22), (210, 44), (250, -4), (294, -10), (315, -74), (350, -2), (441, 8), (490, 10), (525, -14), (686, -10), (735, 24), (875, 34), (1029, -10), (1225, -32), (1715, 10)] := by
  change add (mul [(2, -2), (3, 11), (5, -11), (7, 10)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, 2), (3, -6), (5, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(56, 14), (84, -6), (126, -54), (140, -34), (189, 54), (196, 22), (210, 4), (294, -10), (315, -74), (350, -14), (441, 8), (490, 6), (525, -14), (686, -10), (735, 36), (875, 34), (1029, -10), (1225, -28), (1715, 10)] := by
  change add (mul [(2, 2), (3, -6), (5, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, 10), (3, -14), (5, -10)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(56, -6), (84, 52), (126, -86), (140, 36), (189, 40), (196, -18), (210, -116), (294, 36), (315, -56), (350, -54), (441, 22), (490, 36), (525, -8), (735, 60), (875, 24), (1029, -24), (1225, -18)] := by
  change add (mul [(2, 10), (3, -14), (5, -10)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, -3), (3, 20), (5, 12), (7, -9)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(294, 6), (1029, -6)] := by
  change add (mul [(2, -3), (3, 20), (5, 12), (7, -9)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 6, nonzeroFactors := [(1, 0), (3, 0), (3, 0), (0, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((6 : Int) ≠ 0) && isZero (sub
    (mul (constant 6) (mul target (product primeKey [(1, 0), (3, 0), (3, 0), (0, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1a453440, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1a453440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern092

#print axioms Pattern092.checked
#print axioms Pattern092.target_value
#print axioms Pattern092.forced

namespace Pattern093

private abbrev tbl := table 5 4 0x12493440
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (63, -2), (70, 4), (105, 4), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (42, 2), (70, 2), (147, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(42, -1), (63, 1), (105, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(42, -1), (70, 2), (105, 2), (175, -2)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(42, 1), (70, -2), (105, -2), (175, 2)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(42, -1), (63, 2), (70, -2), (105, -4), (175, 2)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, 2), (42, -3), (63, 2), (70, -4), (105, -4), (147, 1), (175, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(42, 1), (147, -1)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 1, nonzeroFactors := [(1, 0), (3, 0), (0, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((1 : Int) ≠ 0) && isZero (sub
    (mul (constant 1) (mul target (product primeKey [(1, 0), (3, 0), (0, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x12493440, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x12493440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern093

#print axioms Pattern093.checked
#print axioms Pattern093.target_value
#print axioms Pattern093.forced

namespace Pattern094

private abbrev tbl := table 5 5 0x24893440
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (50, -2), (63, -2), (70, 2), (105, 2), (110, 4), (147, -2), (154, 2), (231, 2), (242, -2), (385, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -2), (42, 2), (50, -2), (70, 4), (105, -1), (110, 4), (147, -1), (154, -2), (175, 1), (231, 1), (242, -2), (245, -1), (385, -1), (539, 1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (50, -2), (70, 6), (110, 4), (154, 2), (242, -2), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(30, -1), (42, -1), (45, 1), (50, 1), (63, 1), (66, 1), (70, 1), (75, -2), (99, -1), (110, -3), (125, 1), (154, -1), (165, 2), (175, -1), (231, -1), (242, 2), (275, -1), (385, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(30, -1), (42, -1), (50, 1), (66, 1), (70, 1), (105, 2), (110, 1), (154, 1), (175, -2), (242, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(44, -2), (45, -2), (66, 2), (75, 4), (110, 6), (125, -2), (242, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(7, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(308, -4), (315, -4), (462, 4), (525, 8), (770, 12), (875, -4), (1694, -4)] := by
  change add (mul [(7, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(7, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(210, 1), (294, 1), (308, -4), (315, -4), (350, -1), (462, 3), (490, -1), (525, 8), (735, -2), (770, 11), (875, -4), (1078, -1), (1225, 2), (1694, -2)] := by
  change add (mul [(7, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(7, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(308, -4), (315, -3), (441, 1), (462, 4), (525, 6), (693, -1), (735, -2), (770, 8), (875, -3), (1078, -2), (1155, 2), (1225, 1), (1617, -1), (1925, -1), (2695, 1)] := by
  change add (mul [(7, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, 1), (3, -1), (5, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(56, -2), (84, 2), (100, -2), (140, 8), (150, 2), (210, -6), (220, 4), (250, 2), (308, -2), (315, -3), (330, -4), (350, -6), (441, 1), (462, 2), (484, -2), (490, -2), (525, 6), (550, -4), (693, -1), (726, 2), (770, 6), (875, -3), (1078, -2), (1155, 2), (1210, 2), (1225, 3), (1617, -1), (1925, -1), (2695, 1)] := by
  change add (mul [(2, 1), (3, -1), (5, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, -2), (3, 1), (5, 3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(56, 2), (84, -4), (100, 2), (126, 2), (140, -6), (210, 6), (220, -4), (250, -4), (294, 2), (308, 2), (315, -4), (350, 4), (462, -2), (484, 2), (525, 4), (550, 8), (735, -4), (770, 2), (1078, -4), (1155, 4), (1210, -4), (1925, -4), (2695, 4)] := by
  change add (mul [(2, -2), (3, 1), (5, 3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, 1), (5, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(308, 4), (770, -4), (1078, -4), (2695, 4)] := by
  change add (mul [(2, 1), (5, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(3, 0), (4, 0), (0, 3), (0, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(3, 0), (4, 0), (0, 3), (0, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x24893440, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x24893440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern094

#print axioms Pattern094.checked
#print axioms Pattern094.target_value
#print axioms Pattern094.forced

namespace Pattern095

private abbrev tbl := table 5 4 0x1b45b440
private def codes : List Nat := [0x3213210, 0x4214210, 0x4214310, 0x4314310, 0x3214320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (50, -2), (63, -2), (70, 6), (105, 2), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (28, -2), (42, 6), (70, 4), (105, 2), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (18, -2), (20, 1), (27, -1), (28, -2), (30, -3), (42, 4), (45, 2), (50, -2), (63, 2), (70, 4), (75, -2), (105, 2), (125, 1), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, 2), (27, -4), (28, -2), (30, -2), (42, 2), (45, 2), (63, 4), (70, 4), (105, 2), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 1), (18, -2), (20, 1), (27, 1), (28, -2), (30, -3), (42, 4), (45, -2), (50, -2), (63, -2), (70, 4), (75, 2), (105, 2), (125, -1), (175, 2), (245, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(28, -2), (30, -2), (42, 4), (50, 2), (63, -2), (70, 2), (75, 2), (105, 2), (125, -4), (175, 4), (245, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(28, -2), (30, -2), (42, 4), (50, 2), (63, -2), (70, 2), (75, 2), (105, 2), (125, -4), (175, 4), (245, -2)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -2), (18, 4), (20, -2), (27, -2), (28, 2), (30, 4), (42, -4), (45, 4), (50, 6), (63, 2), (70, -6), (75, -2), (105, -2), (125, -2), (245, 2)] := by
  change add (mul [(1, -2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -2), (18, 2), (20, -2), (27, 2), (28, 4), (30, 6), (42, -6), (45, 2), (50, 6), (63, -2), (70, -10), (75, -2), (105, -4), (125, -2), (147, 2), (175, 2), (245, 2)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, -2), (42, 2), (45, 6), (50, 2), (63, 2), (70, -2), (75, -6), (147, -2), (175, -2), (245, 2)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, 2), (42, -4), (45, 6), (50, 2), (63, 2), (70, -6), (75, -6), (105, -2), (245, 2)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(45, 6), (75, -6)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 6, nonzeroFactors := [(1, 0), (2, 0), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((6 : Int) ≠ 0) && isZero (sub
    (mul (constant 6) (mul target (product primeKey [(1, 0), (2, 0), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b45b440, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b45b440 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern095

#print axioms Pattern095.checked
#print axioms Pattern095.target_value
#print axioms Pattern095.forced

end Erdos132.FiveCatalogueGram
