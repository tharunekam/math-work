import CatalogueCNF
import SpanBounds

namespace Erdos142Interval90.OpposedCNF
open FourTermInterval Std.Sat

abbrev Atom := Bool × CatalogueCNF.Atom

def offset (width : Nat) (right : Bool) : Nat := if right then width else 0

def value (width : Nat) (s : Nat → Bool) (atom : Atom) : Bool :=
  CatalogueCNF.atomValue (fun i => s (offset width atom.1 + i)) atom.2

def embed (right : Bool) (row : CNF.Clause CatalogueCNF.Atom) : CNF.Clause Atom :=
  row.map fun literal => ((right, literal.1), literal.2)

theorem embed_eval (width : Nat) (s : Nat → Bool) (right : Bool)
    (row : CNF.Clause CatalogueCNF.Atom) :
    (embed right row).eval (value width s) =
      row.eval (CatalogueCNF.atomValue (fun i => s (offset width right + i))) := by
  induction row with
  | nil => rfl
  | cons literal tail ih =>
    simpa only [embed, List.map_cons, CNF.Clause.eval_cons, value] using
      congrArg (fun rest =>
        (CatalogueCNF.atomValue (fun i => s (offset width right + i)) literal.1 == literal.2)
          || rest) ih

def point (width i : Nat) : Atom :=
  if i < width then (false, .point i) else (true, .point (i - width))

theorem point_value (width i : Nat) (s : Nat → Bool) :
    value width s (point width i) = s i := by
  by_cases inside : i < width
  · simp [point, inside, value, offset, CatalogueCNF.atomValue]
  · have back : width + (i - width) = i := by omega
    simp [point, inside, value, offset, CatalogueCNF.atomValue, back]

inductive Origin where
  | half (right : Bool) (origin : CatalogueCNF.Origin)
  | crossing (start step : Nat)
deriving DecidableEq, Repr

def legal (width : Nat) : Origin → Prop
  | .half _ origin => CatalogueCNF.legal width [] origin
  | .crossing start step => 0 < step ∧ start + 3 * step < 2 * width

def clause (width leftMinimum rightMinimum : Nat) : Origin → Option (CNF.Clause Atom)
  | .half right origin =>
    (CatalogueCNF.normalize
      (CatalogueCNF.rowOf width (if right then rightMinimum else leftMinimum) origin)).map
        (embed right)
  | .crossing start step => some
    [(point width start, false), (point width (start + step), false),
     (point width (start + 2 * step), false), (point width (start + 3 * step), false)]

theorem clause_sound {width leftMinimum rightMinimum : Nat} {s : Nat → Bool}
    (free : Free s (2 * width)) (left : leftMinimum ≤ count s 0 width)
    (right : rightMinimum ≤ count s width width) (origin : Origin)
    (valid : legal width origin) {row : CNF.Clause Atom}
    (same : clause width leftMinimum rightMinimum origin = some row) :
    row.eval (value width s) = true := by
  cases origin with
  | half isRight origin =>
    have inside : offset width isRight + width ≤ 2 * width := by
      cases isRight <;> simp [offset] <;> omega
    have halfFree := free_translate free inside
    have halfCount :
        (if isRight then rightMinimum else leftMinimum) ≤
          count (fun i => s (offset width isRight + i)) 0 width := by
      rw [count_translate, Nat.add_zero]
      cases isRight
      · simpa [offset] using left
      · simpa [offset] using right
    have missing : ∀ m ∈ ([] : List Nat),
        ¬ CatalogueCNF.Contains (fun i => s (offset width isRight + i)) width m := by
      intro m member
      exact False.elim (List.not_mem_nil member)
    have live := CatalogueCNF.row_holds halfFree halfCount missing origin valid
    cases normalized : CatalogueCNF.normalize
        (CatalogueCNF.rowOf width (if isRight then rightMinimum else leftMinimum) origin) with
    | none => simp [clause, normalized] at same
    | some original =>
      have equality : embed isRight original = row := by
        simpa only [clause, normalized, Option.map_some, Option.some.injEq] using same
      rw [← equality, embed_eval]
      exact CatalogueCNF.normalize_sound normalized live
  | crossing start step =>
    have excluded := free start step valid.1 valid.2
    simp only [clause, Option.some.injEq] at same
    rw [← same]
    simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, point_value]
    cases first : s start <;> cases second : s (start + step) <;>
      cases third : s (start + 2 * step) <;> cases fourth : s (start + 3 * step) <;>
      simp_all

theorem decode_eval (width : Nat) (s : Nat → Bool) (tags : Nat → Atom)
    (row : CNF.Clause Nat) :
    row.eval (fun variable => value width s (tags variable)) =
      (row.map (fun literal => (tags literal.1, literal.2))).eval (value width s) := by
  induction row with
  | nil => rfl
  | cons literal tail ih => simp only [List.map_cons, CNF.Clause.eval_cons, ih]

theorem eval_permutation {first second : CNF.Clause Atom}
    (permutation : first.Perm second) (evaluate : Atom → Bool) :
    first.eval evaluate = second.eval evaluate := by
  induction permutation with
  | nil => rfl
  | cons literal permutation ih => simp only [CNF.Clause.eval_cons, ih]
  | swap first second tail =>
    simp only [CNF.Clause.eval_cons]
    cases (evaluate first.1 == first.2) <;> cases (evaluate second.1 == second.2) <;> rfl
  | trans left right ihLeft ihRight => exact ihLeft.trans ihRight

theorem incompatible_of_unsat {width leftMinimum rightMinimum : Nat} {formula : CNF Nat}
    (tags : Nat → Atom)
    (origins : ∀ row ∈ formula.clauses, ∃ origin original,
      legal width origin ∧ clause width leftMinimum rightMinimum origin = some original ∧
        original.Perm (row.map (fun literal => (tags literal.1, literal.2))))
    (unsat : formula.Unsat) {s : Nat → Bool} (free : Free s (2 * width))
    (left : leftMinimum ≤ count s 0 width) (right : rightMinimum ≤ count s width width) :
    False := by
  have satisfied : formula.eval (fun variable => value width s (tags variable)) = true := by
    apply Array.all_eq_true.mpr
    intro index inside
    let row := formula.clauses[index]
    obtain ⟨origin, original, valid, same, permutation⟩ := origins row (Array.getElem_mem inside)
    rw [decode_eval, ← eval_permutation permutation]
    exact clause_sound free left right origin valid same
  have impossible := unsat (fun variable => value width s (tags variable))
  simp [satisfied] at impossible

#print axioms embed_eval
#print axioms point_value
#print axioms clause_sound
#print axioms eval_permutation
#print axioms incompatible_of_unsat
end Erdos142Interval90.OpposedCNF
