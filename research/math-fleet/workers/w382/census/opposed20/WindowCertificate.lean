import CentralWindowCNF

namespace Erdos142Interval90.WindowCertificate
open FourTermInterval FourTermInterval.Capped Std.Sat

private instance legalDecidable (width : Nat) (origin : CentralWindowCNF.Origin) :
    Decidable (CentralWindowCNF.legal width origin) := by
  cases origin with
  | crossing a e _ => exact inferInstanceAs (Decidable (a ≤ width ∧ e ≤ width))
  | previous o =>
    cases o with
    | capacity _ a n _ => exact inferInstanceAs (Decidable (a+n ≤ width))
    | base o =>
      cases o with
      | crossing a d => exact inferInstanceAs (Decidable (0 < d ∧ a+3*d < 2*width))
      | half _ h =>
        cases h with
        | progression a d => exact inferInstanceAs (Decidable (0 < d ∧ a+3*d < width))
        | counter _ _ _ => exact isTrue True.intro
        | target => exact isTrue True.intro
        | excluded m => exact inferInstanceAs (Decidable (m ∈ ([] : List Nat)))

abbrev Entry := CentralWindowCNF.Origin × CNF.Clause Nat

def decode (tags : Nat → OpposedCNF.Atom) (row : CNF.Clause Nat) : CNF.Clause OpposedCNF.Atom :=
  row.map fun lit => (tags lit.1,lit.2)

def checked (cs : List Nat) (width left right : Nat)
    (tags : Nat → OpposedCNF.Atom) (e : Entry) : Bool :=
  decide (CentralWindowCNF.legal width e.1) &&
  decide (CentralWindowCNF.clause cs width left right e.1 = some (decode tags e.2))

def Valid (cs : List Nat) (width left right : Nat) (tags : Nat → OpposedCNF.Atom)
    (rows : List (CNF.Clause Nat)) : Prop :=
  ∀ row ∈ rows, ∃ o, CentralWindowCNF.legal width o ∧
    CentralWindowCNF.clause cs width left right o = some (decode tags row)

/-- Check every literal, including its polarity and order, against its physical origin. -/
theorem page {cs : List Nat} {width left right : Nat} {tags : Nat → OpposedCNF.Atom}
    (entries : List Entry) (ok : entries.all (checked cs width left right tags) = true) :
    Valid cs width left right tags (entries.map Prod.snd) := by
  intro row member
  obtain ⟨entry, contained, rfl⟩ := List.mem_map.mp member
  have verified := List.all_eq_true.mp ok entry contained
  obtain ⟨legal, exactRow⟩ := Bool.and_eq_true_iff.mp verified
  exact ⟨entry.1, of_decide_eq_true legal, of_decide_eq_true exactRow⟩

theorem append {cs : List Nat} {width left right : Nat} {tags : Nat → OpposedCNF.Atom}
    {a b : List (CNF.Clause Nat)} (ha : Valid cs width left right tags a)
    (hb : Valid cs width left right tags b) : Valid cs width left right tags (a++b) := by
  intro row member
  rcases List.mem_append.mp member with before | after
  · exact ha row before
  · exact hb row after

theorem exclude {cs : List Nat} (known : CapsValid cs) {width left right : Nat}
    {tags : Nat → OpposedCNF.Atom} {rows : List (CNF.Clause Nat)}
    (coverage : Valid cs width left right tags rows) (refuted : (CNF.mk rows.toArray).Unsat)
    {s : Nat → Bool} (free : Free s (2*width))
    (leftCount : left ≤ count s 0 width) (rightCount : right ≤ count s width width) : False := by
  apply CentralWindowCNF.incompatible_of_unsat known tags ?_ refuted free leftCount rightCount
  intro row member
  have inside : row ∈ rows := by simpa using member
  obtain ⟨origin, legal, same⟩ := coverage row inside
  exact ⟨origin, decode tags row, legal, same, List.Perm.refl _⟩

#print axioms page
#print axioms append
#print axioms exclude
end Erdos142Interval90.WindowCertificate
