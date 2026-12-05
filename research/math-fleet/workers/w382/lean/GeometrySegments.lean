import ResolutionSegments
import ResolutionGeometry

namespace Erdos142Interval90.Resolution
open FourTermInterval Erdos142Interval90.CatalogueCNF

/-- An interval of original clauses uses only the named geometric exclusions. -/
def Geometric (table : Nat → Clause) (tags : Nat → Atom) (width size first stop : Nat)
    (supports : List Nat) : Prop :=
  ∀ {s : Nat → Bool}, Free s width → size ≤ count s 0 width →
    (∀ m ∈ supports, ¬ Contains s width m) →
    ∀ i, first ≤ i → i < stop → Sat (fun j => atomValue s (tags j)) (table i)

theorem geometric_inputs {table : Nat → Clause} {tags : Nat → Atom}
    {n k first amount : Nat} {supports : List Nat} (rows : List MarkedRow)
    (ok : rows.all (annotation n k supports tags) = true)
    (bounded : amount ≤ (numericFormula rows).clauses.size)
    (align : Window (fun j => table (first+j) == fromFormula (numericFormula rows) j) 0 amount) :
    Geometric table tags n k first (first+amount) supports := by
  intro s free enough omitted i low high
  have assignment := eval_marked rows tags ok free enough omitted
  have all := original_window (n:=amount) (fun j => table (first+j)) assignment bounded align
  have one := all (i-first) (by omega)
  simpa only [Nat.add_sub_of_le low] using one

theorem join_geometry {table : Nat → Clause} {tags : Nat → Atom}
    {n k first middle stop : Nat} {a b : List Nat}
    (left : Geometric table tags n k first middle a) (right : Geometric table tags n k middle stop b) :
    Geometric table tags n k first stop (a++b) := by
  intro s free enough omitted i low high
  by_cases h : i < middle
  · exact left free enough (fun m hm => omitted m (List.mem_append_left b hm)) i low h
  · exact right free enough (fun m hm => omitted m (List.mem_append_right a hm)) i (by omega) high

theorem coverage_by_segments {table : Nat → Clause} {tags : Nat → Atom}
    {n k inputs stop last : Nat} {supports : List Nat}
    (source : Geometric table tags n k 0 inputs supports) (derivation : Segment table inputs stop)
    (inside : last < stop) (empty : table last = (0,0))
    {s : Nat → Bool} (free : Free s n) (enough : k ≤ count s 0 n) :
    ∃ m ∈ supports, Contains s n m := by
  by_cases found : ∃ m ∈ supports, Contains s n m
  · exact found
  · exfalso
    apply refute_by_segments derivation inside empty (v:=fun j => atomValue s (tags j))
    intro i hi
    exact source free enough (fun m hm seen => found ⟨m,hm,seen⟩) i (Nat.zero_le i) hi

#print axioms geometric_inputs
#print axioms join_geometry
#print axioms coverage_by_segments
end Erdos142Interval90.Resolution
