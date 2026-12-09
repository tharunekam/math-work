import Std.Sat.CNF
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

/-! Constructive semantics of the standalone northwest-catalog cap-three
counter. Its local IDs differ from those of the full C3333 encoding.
The ordered list below is a literal transcription of the saved generator:
one seed at stage zero, then seed / three carries / two steps / overflow.
Equality to the saved DIMACS slice is a separate finite-data obligation. -/

open Std.Sat

namespace Packing35.CornerCounterReview

def prefixCount (H : Finset ℕ) (i : ℕ) : ℕ := (H.filter (fun a => a < i)).card

private theorem prefix_succ (H : Finset ℕ) (i : ℕ) :
    prefixCount H (i+1) = prefixCount H i + if i∈H then 1 else 0 := by
  by_cases hi : i∈H
  · have eq : H.filter (fun a => a < i+1) = insert i (H.filter (fun a => a < i)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨ha,hlt⟩
        by_cases he : a=i
        · exact Or.inl he
        · exact Or.inr ⟨ha,by omega⟩
      · rintro (rfl | ⟨ha,hlt⟩)
        · exact ⟨hi,by omega⟩
        · exact ⟨ha,by omega⟩
    have outside : i∉H.filter (fun a => a < i) := by simp
    simp only [prefixCount,eq,Finset.card_insert_of_notMem outside,if_pos hi]
  · have eq : H.filter (fun a => a < i+1) = H.filter (fun a => a < i) := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ha,hlt⟩
        have ne : a≠i := fun e => hi (e ▸ ha)
        exact ⟨ha,by omega⟩
      · rintro ⟨ha,hlt⟩
        exact ⟨ha,by omega⟩
    simp only [prefixCount,eq,if_neg hi,Nat.add_zero]

private theorem prefix_le_total (H : Finset ℕ) (i : ℕ) : prefixCount H i ≤ H.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private theorem prefix_mono_succ (H : Finset ℕ) (i : ℕ) :
    prefixCount H i ≤ prefixCount H (i+1) := by
  rw [prefix_succ]
  omega

private theorem counter_seed (H : Finset ℕ) (i : ℕ) (hi : i∈H) :
    0 < prefixCount H (i+1) := by
  rw [prefix_succ,if_pos hi]
  omega

private theorem counter_carry (H : Finset ℕ) (i j : ℕ) (h : j < prefixCount H i) :
    j < prefixCount H (i+1) := lt_of_lt_of_le h (prefix_mono_succ H i)

private theorem counter_step (H : Finset ℕ) (i j : ℕ) (hi : i∈H)
    (h : j < prefixCount H i) : j+1 < prefixCount H (i+1) := by
  rw [prefix_succ,if_pos hi]
  omega


abbrev Position := Fin 289

inductive Variable
  | hole (p : Position)
  | counter (p : Position) (j : Fin 3)
  deriving DecidableEq

/-- Standalone catalog IDs: holes 1153..1441, flags 1442..2308. -/
def varCode : Variable → ℕ
  | .hole p => 1153 + p.val
  | .counter p j => 1442 + 3 * p.val + j.val

theorem varCode_inj : Function.Injective varCode := by
  intro u v h
  cases u <;> cases v <;> simp only [varCode] at h
  case hole.hole p q => congr 1; apply Fin.ext; omega
  case hole.counter => omega
  case counter.hole => omega
  case counter.counter p i q j => congr 1 <;> apply Fin.ext <;> omega

theorem varCode_bounds (v : Variable) : 1153 ≤ varCode v ∧ varCode v ≤ 2308 := by
  cases v <;> simp only [varCode] <;> omega

/-- Flags mean that the inclusive hole prefix has crossed a threshold. -/
def valuation (H : Finset ℕ) : Variable → Bool
  | .hole p => decide (p.val ∈ H)
  | .counter p j => decide (j.val < prefixCount H (p.val + 1))

theorem hole_value (H : Finset ℕ) (p : Position) :
    valuation H (.hole p) = true ↔ p.val ∈ H := by
  simp [valuation]

inductive Primitive
  | seed (p : Position)
  | carry (p : Fin 288) (j : Fin 3)
  | step (p : Fin 288) (j : Fin 2)
  | overflow (p : Fin 288)
  deriving DecidableEq

def Primitive.clause : Primitive → CNF.Clause Variable
  | .seed p => [(.hole p, false), (.counter p 0, true)]
  | .carry p j => [(.counter p.castSucc j, false), (.counter p.succ j, true)]
  | .step p j => [(.hole p.succ, false), (.counter p.castSucc j.castSucc, false),
      (.counter p.succ j.succ, true)]
  | .overflow p => [(.hole p.succ, false), (.counter p.castSucc 2, false)]

theorem prefix_overflow (H : Finset ℕ) (cap : H.card ≤ 3) (i : ℕ) (hi : i ∈ H) :
    ¬ 2 < prefixCount H i := by
  have h := prefix_le_total H (i + 1)
  rw [prefix_succ, if_pos hi] at h
  omega

theorem Primitive.physical (q : Primitive) (H : Finset ℕ) (cap : H.card ≤ 3) :
    q.clause.eval (valuation H) = true := by
  cases q with
  | seed p =>
    by_cases hi : p.val ∈ H
    · have h := counter_seed H p.val hi
      simpa [Primitive.clause, valuation, hi] using h
    · simp [Primitive.clause, valuation, hi]
  | carry p j =>
    by_cases h : j.val < prefixCount H (p.val + 1)
    · have next := counter_carry H (p.val + 1) j.val h
      simp [Primitive.clause, valuation, h, next]
    · simp [Primitive.clause, valuation, h]
  | step p j =>
    by_cases hi : p.val + 1 ∈ H
    · by_cases h : j.val < prefixCount H (p.val + 1)
      · have next := counter_step H (p.val + 1) j.val hi h
        simp [Primitive.clause, valuation, hi, h, next]
      · simp [Primitive.clause, valuation, hi, h]
    · simp [Primitive.clause, valuation, hi]
  | overflow p =>
    by_cases hi : p.val + 1 ∈ H
    · have no := prefix_overflow H cap (p.val + 1) hi
      simp [Primitive.clause, valuation, hi, no]
    · simp [Primitive.clause, valuation, hi]

/-- Exact stage order in standalone CNF rows 53841..55857. -/
def orderedPrimitives : List Primitive :=
  [.seed 0] ++ (List.finRange 288).flatMap fun p =>
    [.seed p.succ] ++
    (List.finRange 3).map (Primitive.carry p) ++
    (List.finRange 2).map (Primitive.step p) ++
    [.overflow p]

def formula (qs : List Primitive) : CNF Variable :=
  ⟨(qs.map Primitive.clause).toArray⟩

theorem formula_physical (qs : List Primitive) (H : Finset ℕ) (cap : H.card ≤ 3) :
    (formula qs).eval (valuation H) = true := by
  simp only [formula, CNF.eval, List.all_toArray, List.all_eq_true, List.mem_map]
  rintro c ⟨q, _, rfl⟩
  exact q.physical H cap

theorem ordered_length : orderedPrimitives.length = 2017 := by decide

theorem ordered_formula_physical (H : Finset ℕ) (cap : H.card ≤ 3) :
    (formula orderedPrimitives).eval (valuation H) = true :=
  formula_physical orderedPrimitives H cap

/-- Concrete auxiliary witnesses retain every chosen physical hole bit. -/
theorem hole_assignment_extends (H : Finset ℕ) (cap : H.card ≤ 3) :
    ∃ a : Variable → Bool,
      (∀ p : Position, a (.hole p) = decide (p.val ∈ H)) ∧
      (formula orderedPrimitives).eval a = true := by
  exact ⟨valuation H, fun _ => rfl, ordered_formula_physical H cap⟩

/-- Install only the 867 fresh flags, preserving every other DIMACS bit. -/
def extend (a : ℕ → Bool) (H : Finset ℕ) (v : ℕ) : Bool :=
  if 1442 ≤ v ∧ v ≤ 2308 then
    decide ((v - 1442) % 3 < prefixCount H ((v - 1442) / 3 + 1))
  else a v

theorem extend_outside (a : ℕ → Bool) (H : Finset ℕ) (v : ℕ)
    (outside : v < 1442 ∨ 2308 < v) : extend a H v = a v := by
  have h : ¬ (1442 ≤ v ∧ v ≤ 2308) := by omega
  simp only [extend, if_neg h]

theorem extend_code (a : ℕ → Bool) (H : Finset ℕ)
    (holes : ∀ p : Position, a (1153 + p.val) = decide (p.val ∈ H)) (v : Variable) :
    extend a H (varCode v) = valuation H v := by
  cases v with
  | hole p =>
    rw [show varCode (.hole p) = 1153 + p.val from rfl,
      extend_outside a H _ (Or.inl (by omega))]
    exact holes p
  | counter p j =>
    have within : 1442 ≤ 1442 + 3 * p.val + j.val ∧
        1442 + 3 * p.val + j.val ≤ 2308 := by omega
    have quotient : (1442 + 3 * p.val + j.val - 1442) / 3 = p.val := by omega
    have remainder : (1442 + 3 * p.val + j.val - 1442) % 3 = j.val := by omega
    simp only [varCode, extend, if_pos within, quotient, remainder, valuation]

theorem dimacs_formula_extends (a : ℕ → Bool) (H : Finset ℕ) (cap : H.card ≤ 3)
    (holes : ∀ p : Position, a (1153 + p.val) = decide (p.val ∈ H)) :
    ((formula orderedPrimitives).relabel varCode).eval (extend a H) = true := by
  have same : extend a H ∘ varCode = valuation H := by
    funext v
    exact extend_code a H holes v
  rw [CNF.eval_relabel, same]
  exact ordered_formula_physical H cap

theorem dimacs_hole_assignment_extends (a : ℕ → Bool) (H : Finset ℕ)
    (cap : H.card ≤ 3)
    (holes : ∀ p : Position, a (1153 + p.val) = decide (p.val ∈ H)) :
    ∃ b : ℕ → Bool,
      (∀ v, v < 1442 ∨ 2308 < v → b v = a v) ∧
      ((formula orderedPrimitives).relabel varCode).eval b = true := by
  exact ⟨extend a H, extend_outside a H, dimacs_formula_extends a H cap holes⟩

#print axioms varCode_inj
#print axioms varCode_bounds
#print axioms hole_value
#print axioms prefix_overflow
#print axioms Primitive.physical
#print axioms formula_physical
#print axioms ordered_length
#print axioms ordered_formula_physical
#print axioms hole_assignment_extends
#print axioms extend_outside
#print axioms extend_code
#print axioms dimacs_formula_extends
#print axioms dimacs_hole_assignment_extends

end Packing35.CornerCounterReview
