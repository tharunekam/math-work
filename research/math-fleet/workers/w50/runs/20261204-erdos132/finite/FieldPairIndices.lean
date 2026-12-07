import FieldQuota
import FieldSpoke

namespace Erdos132.FieldQuota.PairIndices
open Erdos132.FourCoefficient
open Erdos132.FieldSpoke (Model)

/-- Lexicographic order of the original core word, independent of the geometry. -/
def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun i =>
    ((List.range n).filter (fun j => decide (i<j))).map (fun j => (i,j)))

def offset (n : Nat) (ij : Nat × Nat) : Nat :=
  ij.1*(2*n-ij.1-1)/2+(ij.2-ij.1-1)

def correct (n : Nat) : Bool :=
  decide ((pairs n).map (offset n)=List.range (n*(n-1)/2))

theorem actual_sizes : correct 6=true ∧ correct 7=true ∧ correct 8=true ∧ correct 9=true := by
  decide +kernel

theorem digits_in_order (n w : Nat) (ok : correct n=true) :
    (pairs n).map (fun e => digit w (offset n e)) =
      (List.range (n*(n-1)/2)).map (digit w) := by
  have e : (pairs n).map (offset n)=List.range (n*(n-1)/2) := of_decide_eq_true ok
  simpa only [List.map_map,Function.comp_def] using congrArg (List.map (digit w)) e

/-- The four palette entries must be distinct as reduced field elements.
The numerical checks also establish that every actual core edge uses one. -/
def paletteOK (m : Model) : Bool :=
  decide m.palette.Nodup && correct m.n &&
    (List.range (m.n*(m.n-1)/2)).all fun i => decide (digit m.word i<4)

theorem colour_bounds {m : Model} (ok : paletteOK m=true) :
    m.palette.Nodup ∧ correct m.n=true ∧ ∀ i<m.n*(m.n-1)/2, digit m.word i<4 := by
  obtain ⟨both,ranks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨nd,ord⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨of_decide_eq_true nd,ord,?_⟩
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp ranks i (List.mem_range.mpr hi))

theorem mem_pairs {n i j : Nat} :
    (i,j)∈pairs n ↔ i<j ∧ j<n := by
  constructor
  · intro h
    obtain ⟨a,_,t⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨bn,ab⟩ := List.mem_filter.mp hb
    exact ⟨of_decide_eq_true ab,List.mem_range.mp bn⟩
  · rintro ⟨ij,jn⟩
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨j,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr jn,decide_eq_true ij⟩

end Erdos132.FieldQuota.PairIndices
#print axioms Erdos132.FieldQuota.PairIndices.mem_pairs
#print axioms Erdos132.FieldQuota.PairIndices.actual_sizes
#print axioms Erdos132.FieldQuota.PairIndices.digits_in_order
#print axioms Erdos132.FieldQuota.PairIndices.colour_bounds
