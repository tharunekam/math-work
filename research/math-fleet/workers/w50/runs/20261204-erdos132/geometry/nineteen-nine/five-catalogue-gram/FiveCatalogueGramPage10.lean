import SpectrumGeometry

namespace Erdos132.FiveCatalogueGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pattern160

private abbrev tbl := table 5 3 0xa44a288
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, 2), (20, -2), (27, -4), (45, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, -1), (20, -2), (27, -2), (30, 1), (45, 4), (50, 2), (75, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (18, -3), (27, 2), (30, 1), (45, -4), (75, 2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (18, 2), (27, 2), (45, -4), (75, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -2), (18, 4), (27, -2), (30, 2), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, 1), (27, -2), (30, -2), (45, 2), (50, 2), (75, 2), (125, -2)] := by decide +kernel

private def tail_6 : List (Nat × Poly) := []
private theorem value_6 : weighted bank tail_6 = [] := rfl
private def tail_5 : List (Nat × Poly) := (5, [(1, -16)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, -16), (27, 32), (30, 32), (45, -32), (50, -32), (75, -32), (125, 32)] := by
  change add (mul [(1, -16)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -7)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 14), (18, -44), (27, 46), (30, 18), (45, -60), (50, -32), (75, -18), (125, 32)] := by
  change add (mul [(1, -7)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -5)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 19), (18, -54), (27, 36), (30, 18), (45, -40), (50, -32), (75, -28), (125, 32)] := by
  change add (mul [(1, -5)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 17), (18, -48), (27, 32), (30, 16), (45, -32), (50, -32), (75, -32), (125, 32)] := by
  change add (mul [(1, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -16)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 1), (18, -32), (20, 32), (27, 64), (45, -96), (50, -64), (125, 32)] := by
  change add (mul [(1, -16)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 16)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 1)] := by
  change add (mul [(1, 16)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0xa44a288, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0xa44a288 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern160

#print axioms Pattern160.checked
#print axioms Pattern160.target_value
#print axioms Pattern160.forced

namespace Pattern161

private abbrev tbl := table 5 3 0x1228a288
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -2), (50, 2), (75, 6), (125, -4)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (18, 2), (27, -1), (45, 4), (75, -5), (125, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (30, 4), (45, -2), (50, 2), (75, 4), (125, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (18, -4), (27, 3), (30, 4), (45, -4), (50, -2), (75, -1), (125, 2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, 1), (18, -2), (20, -2), (27, 1), (30, 2), (45, -2), (50, 2), (75, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, 2), (20, -2), (27, -4), (45, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, -2), (27, 2), (30, 3), (45, -3), (75, 3), (125, -2)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(30, -3), (45, 5), (50, 2), (75, -5)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 24)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(30, -72), (45, 120), (50, 48), (75, -120)] := by
  change add (mul [(1, 24)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -40)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(18, 80), (27, -80), (30, -192), (45, 240), (50, 48), (75, -240), (125, 80)] := by
  change add (mul [(1, -40)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -3)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, 74), (20, 6), (27, -68), (30, -192), (45, 222), (50, 36), (75, -240), (125, 86)] := by
  change add (mul [(1, -3)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -28)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -28), (18, 130), (20, 62), (27, -96), (30, -248), (45, 278), (50, -20), (75, -268), (125, 86)] := by
  change add (mul [(1, -28)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 31)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 3), (18, 6), (20, 62), (27, -3), (30, -124), (45, 154), (50, -82), (75, -299), (125, 148)] := by
  change add (mul [(1, 31)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 31)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 3), (18, 6), (27, -3), (45, 92), (50, -20), (75, -175), (125, 86)] := by
  change add (mul [(1, 31)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -23)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 26), (18, -40), (27, 20), (50, -20), (75, -60), (125, 40)] := by
  change add (mul [(1, -23)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 10)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 6)] := by
  change add (mul [(1, 10)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x1228a288, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x1228a288 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern161

#print axioms Pattern161.checked
#print axioms Pattern161.target_value
#print axioms Pattern161.forced

namespace Pattern162

private abbrev tbl := table 5 4 0x1168a288
private def codes : List Nat := [0x3214210, 0x4214210, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -1), (18, 2), (20, 1), (27, 1), (28, -1), (45, -1), (50, -2), (63, -1), (70, 2), (75, -1), (105, 2), (125, 1), (175, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 2), (27, -2), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -1), (18, 2), (20, -1), (27, 1), (28, 1), (30, 2), (42, -2), (45, -3), (50, 2), (63, 1), (70, -2), (75, 3), (105, -2), (125, -1), (175, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -1), (27, 5), (30, 1), (42, -1), (45, -4), (63, -1), (75, -1), (105, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -1), (27, 1), (30, 1), (42, 1), (45, 4), (63, -3), (75, -5), (105, 3)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, 1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, -1), (27, 1), (30, 1), (42, 1), (45, 4), (63, -3), (75, -5), (105, 3)] := by
  change add (mul [(1, 1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(27, -4), (42, 2), (45, 8), (63, -2), (75, -4), (105, 2)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -1), (18, 2), (20, -1), (27, -3), (28, 1), (30, 2), (45, 5), (50, 2), (63, -1), (70, -2), (75, -1), (125, -1), (175, 1)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 1), (20, -1), (27, -1), (28, 1), (30, -2), (45, 1), (50, 2), (63, -1), (70, -2), (75, 1), (125, -1), (175, 1)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(18, 2), (30, -2), (63, -2), (105, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 0), (0, 4), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 0), (0, 4), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1168a288, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1168a288 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern162

#print axioms Pattern162.checked
#print axioms Pattern162.target_value
#print axioms Pattern162.forced

namespace Pattern163

private abbrev tbl := table 5 4 0x1b4ca288
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, 2), (20, -2), (27, -4), (45, 6), (50, 4), (125, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -1), (30, 1), (42, 1), (45, 2), (50, 2), (63, -1), (70, -2), (75, -1), (105, -1), (125, -1), (175, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (42, 4), (63, -2), (70, 2), (75, -2), (105, 6), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -2), (20, 1), (27, 4), (30, 1), (42, 1), (45, -4), (50, -2), (63, -3), (75, -1), (105, 3), (125, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(20, 1), (28, -2), (30, -1), (42, 3), (45, -2), (50, -1), (63, 3), (70, 1), (75, 1), (105, -2), (147, -1), (175, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(30, -1), (45, 2), (63, -1), (70, 2), (75, 1), (175, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(42, -2), (63, 6), (70, 1), (75, 2), (105, -8), (147, -1), (175, -1), (245, 2)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(30, 1), (42, -2), (45, -2), (50, -1), (63, 3), (70, 3), (75, -1), (105, 3), (125, 1), (147, -1), (175, -3)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(1, 2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(30, 2), (42, -4), (45, -4), (50, -2), (63, 6), (70, 6), (75, -2), (105, 6), (125, 2), (147, -2), (175, -6)] := by
  change add (mul [(1, 2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(30, 2), (45, -4), (50, -2), (63, -6), (70, 4), (75, -6), (105, 22), (125, 2), (175, -4), (245, -4)] := by
  change add (mul [(1, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(50, -2), (63, -8), (70, 8), (75, -4), (105, 22), (125, 2), (175, -8), (245, -4)] := by
  change add (mul [(1, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(20, 2), (28, -4), (30, -2), (42, 6), (45, -4), (50, -4), (63, -2), (70, 10), (75, -2), (105, 18), (125, 2), (147, -2), (175, -6), (245, -4)] := by
  change add (mul [(1, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 2), (20, 1), (27, -4), (28, -4), (30, -3), (42, 5), (50, -2), (63, 1), (70, 10), (75, -1), (105, 15), (125, 1), (147, -2), (175, -6), (245, -4)] := by
  change add (mul [(1, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, 2), (20, 1), (27, -4), (30, -3), (42, -3), (50, -2), (63, 5), (70, 6), (75, 3), (105, 3), (125, 1), (147, -2), (175, -6)] := by
  change add (mul [(1, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 3)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 2), (20, -2), (27, -4), (45, 6), (50, 4), (63, 2), (125, -2), (147, -2)] := by
  change add (mul [(1, 3)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(63, 2), (147, -2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 4, word := 0x1b4ca288, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b4ca288 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern163

#print axioms Pattern163.checked
#print axioms Pattern163.target_value
#print axioms Pattern163.forced

namespace Pattern164

private abbrev tbl := table 5 4 0x1b6ca288
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, 2), (27, -4), (28, -2), (30, -4), (42, 4), (45, 4), (50, 2), (63, 2), (70, 4), (75, 4), (98, -2), (105, -4), (125, -4), (175, 2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(28, -1), (30, -1), (42, 3), (45, 3), (50, 1), (63, -2), (75, -2), (98, -1), (105, -1), (125, -1), (147, 1), (175, 3), (245, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(28, -2), (42, 4), (63, -2), (70, 2), (75, -2), (105, 6), (245, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -2), (27, 4), (28, 1), (30, 3), (42, -1), (45, -3), (50, -1), (63, -4), (70, -2), (75, -2), (98, 1), (105, 3), (125, 1), (147, 1), (175, 1), (245, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(28, -1), (30, 1), (42, 1), (45, -3), (50, -1), (63, 4), (70, 3), (75, 1), (98, -2), (147, -3), (175, 1), (245, -1), (343, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, 2), (27, -4), (28, -2), (30, -2), (42, 2), (45, 2), (63, 4), (70, 4), (105, 2), (147, -2), (175, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(42, -1), (45, -1), (63, 2), (70, 1), (75, 2), (98, 1), (105, 2), (125, -1), (147, -3), (245, -2), (343, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(42, -2), (63, 6), (70, 2), (98, -1), (105, -3), (147, -4), (175, -1), (245, 1), (343, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(42, -1), (45, 1), (70, 1), (75, -2), (98, 1), (105, 2), (125, 1), (147, 1), (175, -4), (245, 2), (343, -1)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, 2)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(42, -2), (45, 2), (70, 2), (75, -4), (98, 2), (105, 4), (125, 2), (147, 2), (175, -8), (245, 4), (343, -2)] := by
  change add (mul [(1, 2)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(42, 2), (45, 2), (63, -12), (70, -2), (75, -4), (98, 4), (105, 10), (125, 2), (147, 10), (175, -6), (245, 2), (343, -4)] := by
  change add (mul [(1, -2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(63, -8), (98, 6), (105, 14), (147, 4), (175, -6), (245, -2), (343, -2)] := by
  change add (mul [(1, 2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, -2), (27, 4), (28, 2), (30, 2), (42, -2), (45, -2), (63, -12), (70, -4), (98, 6), (105, 12), (147, 6), (175, -4), (245, -2), (343, -2)] := by
  change add (mul [(1, -1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, -2), (27, 4), (30, 4), (45, -8), (50, -2), (63, -4), (70, 2), (75, 2), (98, 2), (105, 12), (175, -2), (245, -4)] := by
  change add (mul [(1, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, 2), (27, -4), (28, -2), (30, -2), (42, 2), (45, -2), (63, 4), (70, 6), (75, 6), (105, 6), (125, -2), (147, -2), (175, -4), (245, -2)] := by
  change add (mul [(1, -2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, 2), (27, -4), (30, -2), (42, -2), (45, -2), (63, 6), (70, 4), (75, 8), (125, -2), (147, -2), (175, -4)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 2), (27, -4), (28, -2), (30, -4), (42, 4), (45, 4), (50, 2), (63, 2), (70, 4), (75, 4), (98, -2), (105, -2), (125, -4), (175, 2), (245, -2)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(105, 2), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (3, 0), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (3, 0), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b6ca288, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b6ca288 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern164

#print axioms Pattern164.checked
#print axioms Pattern164.target_value
#print axioms Pattern164.forced

namespace Pattern165

private abbrev tbl := table 5 4 0x1b65a288
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (30, -2), (42, 4), (50, 2), (63, -2), (70, 2), (75, 2), (105, 2), (125, -4), (175, 4), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, 1), (27, -1), (28, -1), (30, -2), (42, 2), (45, 3), (50, 1), (63, -1), (70, 1), (75, -1), (98, -1), (105, -1), (125, -1), (147, 1), (175, 2), (245, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(27, -2), (28, -2), (42, 6), (45, 4), (70, 2), (75, -2), (98, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, 1), (28, 1), (42, -5), (45, -1), (50, -1), (63, 1), (70, 1), (75, 2), (98, 2), (105, -3), (125, 1), (147, 1), (175, -3), (245, 3), (343, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -1), (28, -1), (30, 2), (42, 1), (45, -2), (50, -1), (63, 2), (70, 2), (75, 2), (98, -1), (105, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -2), (28, -2), (30, 2), (42, 6), (75, -2), (105, 4), (147, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(27, 1), (42, -1), (45, -3), (63, -2), (70, 1), (75, 3), (98, 1), (105, 1), (125, -1), (147, 2), (175, -1), (245, 1), (343, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(42, -2), (63, 1), (70, 2), (98, -1), (105, -4), (147, 3), (175, -1), (245, 2), (343, -1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(27, -1), (42, -1), (45, 3), (63, 2), (70, 1), (75, -3), (98, 1), (105, -1), (125, 1), (175, -3), (245, 3), (343, -1)] := by decide +kernel

private def tail_9 : List (Nat × Poly) := []
private theorem value_9 : weighted bank tail_9 = [] := rfl
private def tail_8 : List (Nat × Poly) := (8, [(1, 2)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(27, -2), (42, -2), (45, 6), (63, 4), (70, 2), (75, -6), (98, 2), (105, -2), (125, 2), (175, -6), (245, 6), (343, -2)] := by
  change add (mul [(1, 2)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(27, -2), (42, 2), (45, 6), (63, 2), (70, -2), (75, -6), (98, 4), (105, 6), (125, 2), (147, -6), (175, -4), (245, 2)] := by
  change add (mul [(1, -2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(63, -2), (98, 6), (105, 8), (147, -2), (175, -6), (245, 4), (343, -2)] := by
  change add (mul [(1, 2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(18, 2), (28, 2), (30, -2), (42, -6), (63, -2), (75, 2), (98, 6), (105, 4), (175, -6), (245, 4), (343, -2)] := by
  change add (mul [(1, -1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(30, 2), (42, -4), (45, -4), (50, -2), (63, 2), (70, 4), (75, 6), (98, 4), (175, -6), (245, 4), (343, -2)] := by
  change add (mul [(1, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, -2), (28, -2), (30, 2), (42, 6), (45, -2), (70, 2), (75, 2), (105, 6), (125, -2), (147, -2), (245, -2)] := by
  change add (mul [(1, -2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(18, -2), (27, 2), (30, 2), (45, -6), (75, 4), (98, 2), (105, 6), (125, -2), (147, -2), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, -2), (30, -2), (42, 4), (50, 2), (63, -2), (70, 2), (75, 2), (105, 4), (125, -4), (175, 4), (245, -4)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(105, 2), (245, -2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (3, 0), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (3, 0), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b65a288, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b65a288 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern165

#print axioms Pattern165.checked
#print axioms Pattern165.target_value
#print axioms Pattern165.forced

namespace Pattern166

private abbrev tbl := table 5 4 0x1b2da288
private def codes : List Nat := [0x4214210, 0x3214310, 0x4214310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 4), (63, -2), (70, 2), (75, -2), (105, 6), (245, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, -1), (42, -2), (45, 1), (50, -1), (63, 1), (70, 1), (75, -1), (98, 1), (105, -4), (125, 1), (147, 1), (245, 2), (343, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (18, -2), (27, 1), (28, -2), (30, 1), (45, -1), (50, -1), (63, -2), (70, 3), (75, 1), (98, 1), (105, -2), (147, 4), (175, 1), (245, -1), (343, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(42, -3), (45, 2), (63, -1), (70, 2), (105, -5), (147, 5), (175, -1), (245, 1), (343, -1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, 1), (27, -1), (30, -1), (42, -1), (45, 2), (70, 2), (75, -2), (105, 1), (125, 1), (147, 2), (175, -4), (245, 2), (343, -1)] := by decide +kernel

private def tail_5 : List (Nat × Poly) := []
private theorem value_5 : weighted bank tail_5 = [] := rfl
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, -1), (27, 1), (30, 1), (42, 1), (45, -2), (70, -2), (75, 2), (105, -1), (125, -1), (147, -2), (175, 4), (245, -2), (343, 1)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, -1), (27, 1), (30, 1), (42, -2), (63, -1), (75, 2), (105, -6), (125, -1), (147, 3), (175, 3), (245, -1)] := by
  change add (mul [(1, 1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -1), (18, 1), (28, 2), (42, -2), (45, 1), (50, 1), (63, 1), (70, -3), (75, 1), (98, -1), (105, -4), (125, -1), (147, -1), (175, 2), (343, 1)] := by
  change add (mul [(1, -1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(28, 2), (42, -4), (45, 2), (63, 2), (70, -2), (105, -8), (175, 2), (245, 2)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(45, 2), (75, -2), (105, -2), (175, 2)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(2, 0), (1, 3), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(2, 0), (1, 3), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x1b2da288, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x1b2da288 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern166

#print axioms Pattern166.checked
#print axioms Pattern166.target_value
#print axioms Pattern166.forced

namespace Pattern167

private abbrev tbl := table 5 4 0xa65b288
private def codes : List Nat := [0x3213210, 0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x3214320, 0x4214320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(28, -2), (42, 2), (63, -2), (70, 2), (98, 2), (105, 2), (147, 2), (175, -2), (245, 2), (343, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, -1), (20, -1), (28, -1), (45, 1), (50, 1), (63, -2), (70, 1), (75, -1), (98, 1), (105, 1), (147, 2), (175, 1), (245, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, -2), (27, -2), (30, 6), (50, -2), (63, 4), (70, 2), (147, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, 1), (20, -1), (28, 1), (30, -2), (42, -3), (50, 2), (70, 2), (75, 1), (98, -1), (105, -3), (125, -1), (147, 2), (175, 3), (245, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(12, -1), (18, 2), (20, -1), (28, 1), (30, 1), (42, -2), (45, -2), (50, 1), (63, 2), (105, 2), (147, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(12, -2), (30, 4), (42, 4), (70, -2), (75, -2), (105, 4), (147, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, 1), (30, -2), (45, -1), (50, 1), (63, -2), (70, 2), (75, 2), (98, -1), (105, 1), (125, -1), (147, 2), (175, -1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(27, 2), (30, -3), (50, 3), (63, -4), (70, -1), (75, -3), (105, 4), (125, 1), (147, 2), (175, -2)] := by decide +kernel

private def tail_8 : List (Nat × Poly) := []
private theorem value_8 : weighted bank tail_8 = [] := rfl
private def tail_7 : List (Nat × Poly) := (7, [(3, -2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(81, -4), (90, 6), (150, -6), (189, 8), (210, 2), (225, 6), (315, -8), (375, -2), (441, -4), (525, 4)] := by
  change add (mul [(3, -2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(3, 2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(54, 2), (81, -4), (90, 2), (135, -2), (150, -4), (189, 4), (210, 6), (225, 10), (294, -2), (315, -6), (375, -4), (525, 2)] := by
  change add (mul [(3, 2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(2, 2), (3, -6), (5, 4)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(24, -4), (36, 12), (54, 2), (81, -4), (84, 8), (90, -22), (126, -24), (135, -2), (140, -4), (150, 8), (189, 4), (210, 42), (225, 22), (294, -6), (315, -30), (350, -8), (375, -12), (441, 12), (525, 18), (735, -8)] := by
  change add (mul [(2, 2), (3, -6), (5, 4)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(2, 2), (3, -12), (5, 12)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(24, -6), (36, 28), (40, -2), (54, -22), (56, 2), (60, 2), (81, -4), (84, -8), (90, -14), (100, -10), (126, 4), (135, 22), (140, 8), (150, 8), (189, -20), (210, 22), (225, -2), (250, 12), (294, -10), (315, -30), (350, -8), (375, -12), (441, 36), (525, 42), (735, -32)] := by
  change add (mul [(2, 2), (3, -12), (5, 12)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, 3), (3, -11), (7, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(24, -3), (36, 17), (40, -5), (54, -22), (56, 5), (60, 7), (81, -4), (84, -29), (90, 8), (100, -4), (126, 37), (135, 22), (140, 15), (150, -11), (189, -20), (196, -4), (210, -7), (225, -13), (250, 9), (294, 10), (315, 3), (350, -1), (375, -1), (441, 14), (490, -8), (525, 8), (686, 1), (735, -7), (875, 1), (1029, -2), (1225, -3), (1715, 2)] := by
  change add (mul [(2, 3), (3, -11), (7, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, -4), (3, -2), (5, 4), (7, 6)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(24, -3), (36, 17), (40, 3), (54, -14), (56, 5), (60, -13), (84, -29), (90, -4), (100, -4), (126, 21), (135, 14), (140, -5), (150, 17), (189, -40), (196, -4), (210, 25), (225, -13), (250, 1), (294, 18), (315, 19), (350, -5), (375, -1), (441, 42), (490, 4), (525, 8), (686, 1), (735, -15), (875, 1), (1029, -14), (1225, -3), (1715, 2)] := by
  change add (mul [(2, -4), (3, -2), (5, 4), (7, 6)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, 3), (3, -14), (5, -1), (7, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(56, 2), (84, -14), (126, 14), (140, -2), (189, -12), (196, -2), (210, 14), (294, 10), (315, 8), (350, -2), (441, 12), (490, -2), (525, -8), (686, 2), (735, 12), (1029, -12)] := by
  change add (mul [(2, 3), (3, -14), (5, -1), (7, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, 1), (3, -6)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(210, 4), (315, -4), (350, -4), (525, 4)] := by
  change add (mul [(2, 1), (3, -6)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(2, 0), (3, 0), (0, 2), (1, 3)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(2, 0), (3, 0), (0, 2), (1, 3)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0xa65b288, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0xa65b288 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern167

#print axioms Pattern167.checked
#print axioms Pattern167.target_value
#print axioms Pattern167.forced

namespace Pattern168

private abbrev tbl := table 5 5 0x21923288
private def codes : List Nat := [0x3214210, 0x4214210, 0x3214310, 0x4214310, 0x4314310, 0x4214320, 0x4314320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -1), (18, 1), (30, 1), (45, -1), (63, 1), (70, 1), (110, -1), (147, -1), (154, -1), (165, 1), (231, 1), (242, 1), (245, -1), (363, -1), (385, 1), (539, 1), (847, -1)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (18, 2), (27, -2), (42, 2), (63, 2), (66, 2), (99, 2), (147, -2), (231, 2), (363, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, -1), (30, 2), (42, 1), (44, 2), (66, -1), (70, -1), (75, -1), (99, 2), (105, -1), (110, -1), (154, -1), (165, 1), (175, 1), (231, -1), (242, -1), (275, 1), (363, -2), (605, -2), (847, 1), (1331, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -1), (18, 1), (30, 1), (42, 1), (45, -1), (63, -1), (66, -1), (70, -1), (99, 2), (105, 1), (110, 1), (154, 1), (242, -1), (363, -1), (385, 1), (605, -1), (847, -1), (1331, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(44, -2), (66, 2), (99, -2), (110, 2), (165, 2), (242, 2), (275, -2), (363, 2), (605, 2), (1331, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -1), (27, 2), (30, 2), (45, -1), (63, -1), (66, -2), (105, -1), (165, -1), (231, 1), (363, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, -1), (30, 1), (45, 1), (63, 1), (66, 1), (75, -1), (105, -2), (165, 2), (175, 1), (231, -2), (275, -1), (363, 1), (385, -2), (605, 2), (847, 1), (1331, -1)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(3, -2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(54, 2), (90, -2), (135, -2), (189, -2), (198, -2), (225, 2), (315, 4), (495, -4), (525, -2), (693, 4), (825, 2), (1089, -2), (1155, 4), (1815, -4), (2541, -2), (3993, 2)] := by
  change add (mul [(3, -2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(3, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(81, 4), (90, 2), (135, -4), (189, -4), (198, -6), (225, 2), (315, 2), (495, -6), (525, -2), (693, 6), (825, 2), (1155, 4), (1815, -4), (2541, -2), (3993, 2)] := by
  change add (mul [(3, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(3, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(81, 4), (90, 2), (132, -4), (135, -4), (189, -4), (198, -2), (225, 2), (297, -4), (315, 2), (330, 4), (495, -2), (525, -2), (693, 6), (726, 4), (825, -2), (1089, 4), (1155, 4), (2541, -2), (3993, -2)] := by
  change add (mul [(3, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(2, 1), (3, -3), (7, -1)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(24, -1), (36, 4), (54, -3), (60, 1), (81, 4), (84, 2), (90, -2), (126, -5), (132, -5), (135, -1), (140, -1), (189, -1), (198, 3), (210, 3), (220, 1), (225, 2), (294, -1), (297, -10), (308, 1), (330, 1), (441, 1), (462, -2), (484, -1), (490, 1), (495, -2), (525, -2), (693, 4), (726, 6), (735, -1), (825, -2), (1078, -1), (1089, 7), (1155, 1), (1210, -1), (1815, 3), (2541, 2), (2662, 1), (2695, -1), (3993, -5), (4235, 1), (5929, 1), (9317, -1)] := by
  change add (mul [(2, 1), (3, -3), (7, -1)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(3, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(24, -1), (36, 2), (54, -3), (60, 1), (81, 4), (84, 2), (90, 2), (126, -3), (132, -1), (135, -1), (140, -1), (189, -1), (198, 1), (210, 1), (220, 1), (294, -1), (297, -6), (308, 1), (315, -2), (330, -1), (441, 1), (462, -4), (484, -1), (490, 1), (693, 2), (726, 4), (735, -1), (1078, -1), (1089, 3), (1155, 1), (1210, -1), (1815, -1), (2541, 4), (2662, 1), (2695, -1), (3993, -3), (4235, 1), (5929, 1), (9317, -1)] := by
  change add (mul [(3, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, -1), (3, 2), (5, 1), (11, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(24, 1), (36, -4), (54, 3), (60, -1), (90, 4), (126, -1), (132, -1), (135, -3), (140, -1), (189, 3), (198, 1), (210, 3), (220, 1), (294, 1), (308, 1), (330, 1), (441, -3), (462, -8), (484, -1), (490, 1), (495, 2), (693, 4), (726, 4), (735, -3), (1078, -1), (1089, -3), (1155, 3), (1210, -1), (1617, 2), (1815, -3), (2541, 2), (2662, 1), (2695, -1), (3993, -1), (4235, 1), (5929, 1), (9317, -1)] := by
  change add (mul [(2, -1), (3, 2), (5, 1), (11, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, 1), (3, -3), (11, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(330, 4), (462, -4), (1815, -4), (2541, 4)] := by
  change add (mul [(2, 1), (3, -3), (11, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 4, nonzeroFactors := [(1, 0), (4, 0), (0, 5), (2, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((4 : Int) ≠ 0) && isZero (sub
    (mul (constant 4) (mul target (product primeKey [(1, 0), (4, 0), (0, 5), (2, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 5, word := 0x21923288, codes := codes, equations := [equation] }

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
      x (colour (k := 5) 0x21923288 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern168

#print axioms Pattern168.checked
#print axioms Pattern168.target_value
#print axioms Pattern168.forced

namespace Pattern169

private abbrev tbl := table 5 3 0x9248488
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4314310, 0x3214320, 0x4314320, 0x4324320]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (18, 4), (27, -2), (30, 6), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -2), (27, -1), (30, 6), (50, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, 1), (27, -1), (30, -2), (45, 1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(12, -2), (18, 2), (27, -2), (30, 4), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, 2), (27, -2), (45, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(27, -1), (30, -2), (45, 6), (75, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(27, -2), (45, 8), (75, -2)] := by decide +kernel

private def tail_7 : List (Nat × Poly) := []
private theorem value_7 : weighted bank tail_7 = [] := rfl
private def tail_6 : List (Nat × Poly) := (6, [(1, -5)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(27, 10), (45, -40), (75, 10)] := by
  change add (mul [(1, -5)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 16)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(27, -6), (30, -32), (45, 56), (75, -22)] := by
  change add (mul [(1, 16)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 26)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(18, 52), (27, -58), (30, -32), (45, 82), (75, -22)] := by
  change add (mul [(1, 26)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -11)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 22), (18, 30), (27, -36), (30, -76), (45, 38)] := by
  change add (mul [(1, -11)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -38)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 22), (18, -8), (27, 2)] := by
  change add (mul [(1, -38)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 26), (18, -8), (27, 4), (30, -12), (50, 4)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 22)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 22, nonzeroFactors := [(0, 0), (0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((22 : Int) ≠ 0) && isZero (sub
    (mul (constant 22) (mul target (product primeKey [(0, 0), (0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 3, word := 0x9248488, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x9248488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern169

#print axioms Pattern169.checked
#print axioms Pattern169.target_value
#print axioms Pattern169.forced

namespace Pattern170

private abbrev tbl := table 5 4 0x13649488
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(27, -2), (28, -2), (42, 6), (45, 4), (70, 2), (75, -2), (98, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, 1), (27, -2), (28, -2), (30, -4), (42, 6), (45, 4), (70, 2), (75, -2), (98, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, 1), (30, -3), (50, -1), (70, 2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(20, -2), (30, 4), (45, -2), (50, 2), (75, 4), (125, -2)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(2, -2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(40, 4), (60, -8), (90, 4), (100, -4), (150, -8), (250, 4)] := by
  change add (mul [(2, -2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(2, -5), (5, 4), (7, 8)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(40, -1), (60, 7), (90, 4), (100, 5), (140, -2), (150, -20), (210, -24), (490, 16)] := by
  change add (mul [(2, -5), (5, 4), (7, 8)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(2, 1), (3, -3), (5, -5), (7, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(54, -2), (56, -2), (81, 6), (84, 12), (90, 20), (126, -18), (135, -2), (140, 12), (150, -2), (189, -4), (196, -6), (210, -68), (225, -14), (294, 18), (315, 8), (350, -10), (375, 10), (490, 30), (525, -4), (686, -4)] := by
  change add (mul [(2, 1), (3, -3), (5, -5), (7, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(2, -1), (3, 3), (5, 5), (7, -2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(90, 16), (210, -32), (490, 16)] := by
  change add (mul [(2, -1), (3, 3), (5, 5), (7, -2)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 16, nonzeroFactors := [(0, 0), (2, 0), (1, 4), (1, 4)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((16 : Int) ≠ 0) && isZero (sub
    (mul (constant 16) (mul target (product primeKey [(0, 0), (2, 0), (1, 4), (1, 4)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 4, word := 0x13649488, codes := codes, equations := [equation] }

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
      x (colour (k := 4) 0x13649488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern170

#print axioms Pattern170.checked
#print axioms Pattern170.target_value
#print axioms Pattern170.forced

namespace Pattern171

private abbrev tbl := table 5 3 0x11291488
private def codes : List Nat := [0x3214310, 0x4314310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(20, 1), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (50, 6)] := by decide +kernel

private def tail_2 : List (Nat × Poly) := []
private theorem value_2 : weighted bank tail_2 = [] := rfl
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(20, -2), (50, 6)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 3)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(20, 1)] := by
  change add (mul [(1, 3)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x11291488, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x11291488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern171

#print axioms Pattern171.checked
#print axioms Pattern171.target_value
#print axioms Pattern171.forced

namespace Pattern172

private abbrev tbl := table 5 3 0xa291488
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310, 0x4214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 8), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -4), (20, -1), (30, 6)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 2), (20, -1), (30, -6), (50, 4)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, 2), (20, -1), (30, -4), (50, 4)] := by decide +kernel

private def tail_4 : List (Nat × Poly) := []
private theorem value_4 : weighted bank tail_4 = [] := rfl
private def tail_3 : List (Nat × Poly) := (3, [(1, -2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(18, -4), (20, 2), (30, 8), (50, -8)] := by
  change add (mul [(1, -2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 3)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 6), (18, -4), (20, -1), (30, -10), (50, 4)] := by
  change add (mul [(1, 3)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 6), (30, -16), (50, 4)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 2)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2)] := by
  change add (mul [(1, 2)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0xa291488, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0xa291488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern172

#print axioms Pattern172.checked
#print axioms Pattern172.target_value
#print axioms Pattern172.forced

namespace Pattern173

private abbrev tbl := table 5 3 0x12291488
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(12, -2), (30, 8), (50, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, -1), (30, 2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (30, -4), (50, 2)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 1), (30, -4), (50, 2)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 3), (30, -8), (50, 2)] := by
  change add (mul [(1, -2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 1)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0x12291488, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12291488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern173

#print axioms Pattern173.checked
#print axioms Pattern173.target_value
#print axioms Pattern173.forced

namespace Pattern174

private abbrev tbl := table 5 3 0xa491488
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (20, -2), (30, 8)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(12, 1), (18, -6), (20, -2), (30, 8)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(12, 1), (18, -2)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 2), (18, -4)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 1), (18, 2), (20, 2), (30, -8)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 1)] := by
  change add (mul [(1, 1)] (bank.getD 0 [])) (weighted bank tail_1) = _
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
  { palette := 3, word := 0xa491488, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0xa491488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern174

#print axioms Pattern174.checked
#print axioms Pattern174.target_value
#print axioms Pattern174.forced

namespace Pattern175

private abbrev tbl := table 5 3 0x12491488
private def codes : List Nat := [0x3213210, 0x3214210, 0x3214310]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (mul (constant (1)) (constant 1))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (20, -2), (30, 8)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (20, -1), (30, 4)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(20, 1), (30, -2)] := by decide +kernel

private def tail_3 : List (Nat × Poly) := []
private theorem value_3 : weighted bank tail_3 = [] := rfl
private def tail_2 : List (Nat × Poly) := (2, [(1, 2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(20, 2), (30, -4)] := by
  change add (mul [(1, 2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(18, 2), (20, 3), (30, -8)] := by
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
  { palette := 3, word := 0x12491488, codes := codes, equations := [equation] }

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
      x (colour (k := 3) 0x12491488 i j)) :
    ((1 : ℝ) * (1 : ℝ)) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 5)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Pattern175

#print axioms Pattern175.checked
#print axioms Pattern175.target_value
#print axioms Pattern175.forced

end Erdos132.FiveCatalogueGram
