import Extrema
import Std.Tactic.BVDecide.LRAT.Checker

namespace Erdos142Interval90.CatalogueCNF

open FourTermInterval
open Std.Sat

/-- Number selected in the first n positions, accumulated in the order of
the SAT counter circuit. -/
def prefixCount (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => prefixCount s n + if s n then 1 else 0

private theorem count_snoc (s : Nat → Bool) (i n : Nat) :
    count s i (n+1) = count s i n + (if s (i+n) then 1 else 0) := by
  induction n generalizing i with
  | zero => simp [count]
  | succ n ih =>
    rw [count, ih (i+1)]
    simp only [count]
    rw [show i+1+n = i+(n+1) by omega]
    omega

theorem prefix_count (s : Nat → Bool) (n : Nat) : prefixCount s n = count s 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefixCount, ih, count_snoc, Nat.zero_add]

inductive Atom where
  | point (i : Nat)
  | threshold (length population : Nat)
deriving DecidableEq, Repr

def atomValue (s : Nat → Bool) : Atom → Bool
  | .point i => s i
  | .threshold n k => decide (k ≤ prefixCount s n)

inductive Signal where
  | fixed (value : Bool)
  | wire (a : Atom)
deriving DecidableEq, Repr

def val (s : Nat → Bool) : Signal → Bool
  | .fixed b => b
  | .wire a => atomValue s a

def cutoff (n k : Nat) : Signal :=
  if k = 0 then .fixed true else if n < k then .fixed false else .wire (.threshold n k)

theorem cutoff_value (s : Nat → Bool) (n k : Nat) :
    val s (cutoff n k) = decide (k ≤ prefixCount s n) := by
  have cap : prefixCount s n ≤ n := by rw [prefix_count]; exact count_le s 0 n
  by_cases z : k = 0
  · simp [cutoff, z, val]
  · by_cases high : n < k
    · have fail : ¬ k ≤ prefixCount s n := by omega
      simp [cutoff, z, high, val, fail]
    · simp [cutoff, z, high, val, atomValue]

theorem gate_relation (s : Nat → Bool) (i j : Nat) :
    val s (cutoff (i+1) (j+1)) =
      (val s (cutoff i (j+1)) || (val s (cutoff i j) && s i)) := by
  simp only [cutoff_value, prefixCount]
  by_cases yes : s i = true
  · simp [yes] <;> omega
  · have no : s i = false := Bool.eq_false_iff.mpr yes
    simp [no]

inductive Gate where
  | inheritPos | extendPos | sourceNeg | pointNeg
deriving DecidableEq, Repr

abbrev Row := List (Signal × Bool)

def gateRow (mode : Gate) (x a b z : Signal) : Row :=
  match mode with
  | .inheritPos => [(a,false), (z,true)]
  | .extendPos => [(b,false), (x,false), (z,true)]
  | .sourceNeg => [(z,false), (a,true), (b,true)]
  | .pointNeg => [(z,false), (a,true), (x,true)]

def holds (s : Nat → Bool) (row : Row) : Bool := row.any (fun lit => val s lit.1 == lit.2)

private def gateTest (g : Gate) (x a b z : Bool) : Bool := match g with
  | .inheritPos => (a == false) || (z == true)
  | .extendPos => (b == false) || ((x == false) || (z == true))
  | .sourceNeg => (z == false) || ((a == true) || (b == true))
  | .pointNeg => (z == false) || ((a == true) || (x == true))

private theorem gate_literal_values (s : Nat → Bool) (g : Gate) (x a b z : Signal) :
    holds s (gateRow g x a b z) = gateTest g (val s x) (val s a) (val s b) (val s z) := by
  cases g <;> simp [holds, gateRow, gateTest]

private theorem gate_truth (g : Gate) (x a b : Bool) :
    gateTest g x a b (a || (b && x)) = true := by
  cases g <;> cases x <;> cases a <;> cases b <;> rfl

theorem gate_holds (s : Nat → Bool) (i j : Nat) (g : Gate) :
    holds s (gateRow g (.wire (.point i)) (cutoff i (j+1)) (cutoff i j)
      (cutoff (i+1) (j+1))) = true := by
  rw [gate_literal_values, gate_relation]
  exact gate_truth g (s i) _ _

/-- Normalize exactly as the DIMACS producer does. A true constant drops
the entire clause. A false constant drops only that literal. -/
def normalize : Row → Option (CNF.Clause Atom)
  | [] => some []
  | (.fixed value, sign) :: row =>
    if value = sign then none else normalize row
  | (.wire a, sign) :: row => (normalize row).map (fun t => (a,sign) :: t)

theorem normalize_sound {s : Nat → Bool} {row : Row} {clause : CNF.Clause Atom}
    (same : normalize row = some clause) (live : holds s row = true) :
    clause.eval (atomValue s) = true := by
  induction row generalizing clause with
  | nil => simp [holds] at live
  | cons lit rest ih =>
    rcases lit with ⟨signal,sign⟩
    cases signal with
    | fixed value =>
      by_cases matchSign : value = sign
      · simp [normalize, matchSign] at same
      · apply ih (by simpa [normalize, matchSign] using same)
        simpa [holds, val, matchSign] using live
    | wire a =>
      cases h : normalize rest with
      | none => simp [normalize, h] at same
      | some tail =>
        have eq : (a,sign) :: tail = clause := by simpa [normalize, h] using same
        subst clause
        by_cases first : atomValue s a = sign
        · simp [CNF.Clause.eval_cons, first]
        · have next : holds s rest = true := by simpa [holds, val, first] using live
          simp [CNF.Clause.eval_cons, ih h next]

inductive Origin where
  | progression (a d : Nat)
  | counter (i j : Nat) (gate : Gate)
  | target
  | excluded (m : Nat)
deriving DecidableEq, Repr

def rowOf (n k : Nat) : Origin → Row
  | .progression a d => [(.wire (.point a),false),(.wire (.point (a+d)),false),
      (.wire (.point (a+2*d)),false),(.wire (.point (a+3*d)),false)]
  | .counter i j gate => gateRow gate (.wire (.point i)) (cutoff i (j+1)) (cutoff i j)
      (cutoff (i+1) (j+1))
  | .target => [(cutoff n k,true)]
  | .excluded m => ((List.range n).filter m.testBit).map (fun i => (.wire (.point i),false))

def legal (n : Nat) (catalogue : List Nat) : Origin → Prop
  | .progression a d => 0 < d ∧ a+3*d < n
  | .excluded m => m ∈ catalogue
  | _ => True

def Contains (s : Nat → Bool) (n m : Nat) := ∀ i < n, m.testBit i = true → s i = true

theorem row_holds {s : Nat → Bool} {n k : Nat} {catalogue : List Nat}
    (free : Free s n) (enough : k ≤ count s 0 n)
    (missing : ∀ m ∈ catalogue, ¬ Contains s n m) (origin : Origin)
    (ok : legal n catalogue origin) : holds s (rowOf n k origin) = true := by
  cases origin with
  | progression a d =>
    obtain ⟨pos,bound⟩ := ok
    have banned := free a d pos bound
    cases h₀ : s a <;> cases h₁ : s (a+d) <;> cases h₂ : s (a+2*d) <;>
      cases h₃ : s (a+3*d) <;> simp_all [rowOf, holds, val, atomValue]
  | counter i j g => exact gate_holds s i j g
  | target => simpa [rowOf, holds, cutoff_value, prefix_count] using enough
  | excluded m =>
    have bad := missing m ok
    apply List.any_eq_true.mpr
    apply Classical.byContradiction
    intro none
    apply bad
    intro i hi hit
    cases b : s i
    · exfalso
      apply none
      refine ⟨(.wire (.point i),false), ?_, ?_⟩
      · apply List.mem_map.mpr
        exact ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi,hit⟩,rfl⟩
      · simp [val, atomValue, b]
    · rfl

theorem decode_eval (s : Nat → Bool) (tags : Nat → Atom) (c : CNF.Clause Nat) :
    c.eval (fun j => atomValue s (tags j)) =
    CNF.Clause.eval (atomValue s) (c.map (fun lit => (tags lit.1,lit.2))) := by
  induction c with
  | nil => rfl
  | cons lit ls ih => simp only [List.map_cons, CNF.Clause.eval_cons, ih]

/-- Unsatisfiability of the annotated clauses forces a listed support. -/
theorem cover_of_unsat {n k : Nat} {catalogue : List Nat} {formula : CNF Nat}
    (tags : Nat → Atom)
    (origins : ∀ c ∈ formula.clauses, ∃ o, legal n catalogue o ∧
      normalize (rowOf n k o) = some (c.map (fun lit => (tags lit.1,lit.2))))
    (unsat : formula.Unsat)
    {s : Nat → Bool} (free : Free s n) (enough : k ≤ count s 0 n) :
    ∃ m ∈ catalogue, Contains s n m := by
  apply Classical.byContradiction
  intro no
  have omitted : ∀ m ∈ catalogue, ¬ Contains s n m := fun m hm inside => no ⟨m,hm,inside⟩
  have sat : formula.eval (fun j => atomValue s (tags j)) = true := by
    apply Array.all_eq_true.mpr
    intro idx hi
    let c := formula.clauses[idx]
    obtain ⟨o,valid,eq⟩ := origins c (Array.getElem_mem hi)
    rw [decode_eval]
    exact normalize_sound eq (row_holds free enough omitted o valid)
  have contradiction := unsat (fun j => atomValue s (tags j))
  simp [sat] at contradiction

/-- A standard-library LRAT refutation of the annotated CNF proves the catalogue
covers every progression-free selector of the specified density. -/
theorem cover_of_lrat {n k : Nat} {catalogue : List Nat} {formula : CNF Nat}
    (tags : Nat → Atom)
    (origins : ∀ c ∈ formula.clauses, ∃ o, legal n catalogue o ∧
      normalize (rowOf n k o) = some (c.map (fun lit => (tags lit.1,lit.2))))
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (checked : Std.Tactic.BVDecide.LRAT.check proof formula = true)
    {s : Nat → Bool} (free : Free s n) (enough : k ≤ count s 0 n) :
    ∃ m ∈ catalogue, Contains s n m :=
  cover_of_unsat tags origins (Std.Tactic.BVDecide.LRAT.check_sound proof formula checked) free enough

#print axioms cover_of_lrat

end Erdos142Interval90.CatalogueCNF
