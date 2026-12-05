import CatalogueCNF

namespace Erdos142Interval90.CatalogueCNF

open FourTermInterval Std.Sat

abbrev MarkedRow := Origin × CNF.Clause Nat

def legalFlag (n : Nat) (catalogue : List Nat) : Origin → Bool
  | .progression a d => decide (0 < d ∧ a+3*d < n)
  | .excluded m => decide (m ∈ catalogue)
  | _ => true

theorem of_legal_flag {n : Nat} {catalogue : List Nat} {o : Origin}
    (valid : legalFlag n catalogue o = true) : legal n catalogue o := by
  cases o <;> simp_all [legalFlag, legal]

def annotation (n k : Nat) (catalogue : List Nat) (tags : Nat → Atom) (r : MarkedRow) : Bool :=
  legalFlag n catalogue r.1 && decide
    (normalize (rowOf n k r.1) = some (r.2.map (fun lit => (tags lit.1,lit.2))))

def numericFormula (rows : List MarkedRow) : CNF Nat := ⟨(rows.map Prod.snd).toArray⟩

theorem cover_rows_of_unsat {s : Nat → Bool} {n k : Nat} {catalogue : List Nat}
    (rows : List MarkedRow) (tags : Nat → Atom)
    (annotations : rows.all (annotation n k catalogue tags) = true)
    (unsat : (numericFormula rows).Unsat)
    (free : Free s n) (enough : k ≤ count s 0 n) : ∃ m ∈ catalogue, Contains s n m := by
  apply cover_of_unsat tags _ unsat free enough
  intro c hc
  have inList : c ∈ rows.map Prod.snd := by simpa [numericFormula] using hc
  obtain ⟨⟨o,r⟩, member, eq⟩ := List.mem_map.mp inList
  dsimp at eq
  subst c
  have row := List.all_eq_true.mp annotations (o,r) member
  simp only [annotation, Bool.and_eq_true, decide_eq_true_eq] at row
  exact ⟨o, of_legal_flag row.1, row.2⟩

theorem cover_of_rows {s : Nat → Bool} {n k : Nat} {catalogue : List Nat}
    (rows : List MarkedRow) (tags : Nat → Atom)
    (annotations : rows.all (annotation n k catalogue tags) = true)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (checked : Std.Tactic.BVDecide.LRAT.check proof (numericFormula rows) = true)
    (free : Free s n) (enough : k ≤ count s 0 n) : ∃ m ∈ catalogue, Contains s n m :=
  cover_rows_of_unsat rows tags annotations (Std.Tactic.BVDecide.LRAT.check_sound proof _ checked) free enough

#print axioms cover_of_rows

end Erdos142Interval90.CatalogueCNF
