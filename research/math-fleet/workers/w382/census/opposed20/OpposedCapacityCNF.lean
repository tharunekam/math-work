import OpposedCNF
import CapacityClause

namespace Erdos142Interval90.OpposedCapacityCNF

open FourTermInterval FourTermInterval.Capped Std.Sat

inductive Origin where
  | base (origin : OpposedCNF.Origin)
  | capacity (right : Bool) (start length population : Nat)
deriving DecidableEq, Repr

def legal (width : Nat) : Origin → Prop
  | .base origin => OpposedCNF.legal width origin
  | .capacity _ start length _ => start + length ≤ width

def clause (capacities : List Nat) (width leftMinimum rightMinimum : Nat) :
    Origin → Option (CNF.Clause OpposedCNF.Atom)
  | .base origin => OpposedCNF.clause width leftMinimum rightMinimum origin
  | .capacity right start length population =>
    (CatalogueCNF.normalize
      [(CatalogueCNF.cutoff (start + length) population, false),
       (CatalogueCNF.cutoff start (population - bound capacities length), true)]).map
        (OpposedCNF.embed right)

theorem clause_sound {capacities : List Nat} (known : CapsValid capacities)
    {width leftMinimum rightMinimum : Nat} {s : Nat → Bool}
    (free : Free s (2 * width)) (left : leftMinimum ≤ count s 0 width)
    (right : rightMinimum ≤ count s width width) (origin : Origin)
    (valid : legal width origin) {row : CNF.Clause OpposedCNF.Atom}
    (same : clause capacities width leftMinimum rightMinimum origin = some row) :
    row.eval (OpposedCNF.value width s) = true := by
  cases origin with
  | base origin =>
    exact OpposedCNF.clause_sound free left right origin valid same
  | capacity isRight start length population =>
    have inside : OpposedCNF.offset width isRight + width ≤ 2 * width := by
      cases isRight <;> simp [OpposedCNF.offset] <;> omega
    have halfFree := free_translate free inside
    have live := CatalogueCNF.capacity_clause known halfFree start length population valid
    cases normalized : CatalogueCNF.normalize
        [(CatalogueCNF.cutoff (start + length) population, false),
         (CatalogueCNF.cutoff start (population - bound capacities length), true)] with
    | none => simp [clause, normalized] at same
    | some original =>
      have equality : OpposedCNF.embed isRight original = row := by
        simpa only [clause, normalized, Option.map_some, Option.some.injEq] using same
      rw [← equality, OpposedCNF.embed_eval]
      exact CatalogueCNF.normalize_sound normalized live

theorem incompatible_of_unsat {capacities : List Nat} (known : CapsValid capacities)
    {width leftMinimum rightMinimum : Nat} {formula : CNF Nat}
    (tags : Nat → OpposedCNF.Atom)
    (origins : ∀ row ∈ formula.clauses, ∃ origin original,
      legal width origin ∧
      clause capacities width leftMinimum rightMinimum origin = some original ∧
      original.Perm (row.map (fun literal => (tags literal.1, literal.2))))
    (unsat : formula.Unsat) {s : Nat → Bool} (free : Free s (2 * width))
    (left : leftMinimum ≤ count s 0 width) (right : rightMinimum ≤ count s width width) :
    False := by
  have satisfied : formula.eval (fun variable => OpposedCNF.value width s (tags variable)) =
      true := by
    apply Array.all_eq_true.mpr
    intro index inside
    let row := formula.clauses[index]
    obtain ⟨origin, original, valid, same, permutation⟩ := origins row (Array.getElem_mem inside)
    rw [OpposedCNF.decode_eval, ← OpposedCNF.eval_permutation permutation]
    exact clause_sound known free left right origin valid same
  have impossible := unsat (fun variable => OpposedCNF.value width s (tags variable))
  simp [satisfied] at impossible

#print axioms clause_sound
#print axioms incompatible_of_unsat

end Erdos142Interval90.OpposedCapacityCNF
