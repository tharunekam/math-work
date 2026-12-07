import SingleEdgeProfiles
import CoverageCore
import SparseCircleRestriction

namespace Erdos132.SingleEdgePhysical
open Erdos132.PatternRestriction Erdos132.Coverage Erdos132.SingleEdgeProfiles

def row {n k : Nat} (g : Colouring n k) (S : Finset (Fin n)) (x : Fin n) (c : Fin k) : Nat :=
  (S.filter fun y => x ≠ y ∧ label g x y = c).card

private theorem row_insert {n k : Nat} (g : Colouring n k) (S : Finset (Fin n))
    (x y : Fin n) (hy : y ∉ S) (hne : x ≠ y) (c : Fin k) :
    row g (insert y S) x c = row g S x c + (if label g x y=c then 1 else 0) := by
  classical
  by_cases h : label g x y=c
  · simp [row, Finset.filter_insert, h, hne, hy]
  · simp [row, Finset.filter_insert, h, hne, hy]

/-- Agreement of all vertex degrees in two single-site extensions implies that
the two new edges at each shared vertex have the same physical colour. -/
theorem twin_of_row {n k : Nat} (g : Colouring n k) (S : Finset (Fin n))
    (a b x : Fin n) (ha : a∉S) (hb : b∉S) (xa : x≠a) (xb : x≠b)
    (degrees : ∀ c, row g (insert a S) x c = row g (insert b S) x c) :
    label g x a = label g x b := by
  have h := degrees (label g x a)
  rw [row_insert g S x a ha xa, row_insert g S x b hb xb] at h
  by_cases same : label g x b = label g x a
  · exact same.symm
  · simp [same] at h

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem label_code : ∀ i j : Fin 8,
    (label (packed 8 (word8 7)) i j).val = SingleEdgeProfiles.colour 8 (word8 7) i j := by
  decide +kernel

/-- An eight-site template 5514 and an additional contextual twin cannot be
simultaneously realized in the Euclidean plane. -/
theorem excludes_duplicate {n k : Nat} (g : Colouring n k)
    (e : Embedding (packed 8 (word8 7)) g) (a : Fin 8) (b : Fin n)
    (outside : ∀ x, e.site x ≠ b)
    (twins : ∀ x, x ≠ a → label g (e.site x) b = label g (e.site x) (e.site a)) :
    ¬ Realizable g := by
  obtain ⟨s,i,j,as',ai,aj,si,sj,ij,hi,hj⟩ := twin_collision8 a
  have linked {u : Fin 8} (us : u ≠ s) (ua : u ≠ a)
      (eq : SingleEdgeProfiles.colour 8 (word8 7) u s = SingleEdgeProfiles.colour 8 (word8 7) u a) :
      label g (e.site u) (e.site a) = label g (e.site u) (e.site s) := by
    rw [e.edges u a ua, e.edges u s us]
    apply congrArg e.colour
    apply Fin.ext
    simpa only [label_code] using eq.symm
  let v : Fin 5 → Fin n := ![e.site i,e.site j,e.site a,b,e.site s]
  have vi : Function.Injective v := by
    intro u t h
    fin_cases u <;> fin_cases t <;> simp_all [v] <;> grind
  apply SparseCircleRestriction.no_column g ⟨v,vi⟩
  · exact (twins i ai.symm).symm
  · exact linked si.symm ai.symm hi
  · exact (twins j aj.symm).symm
  · exact linked sj.symm aj.symm hj

/-- Application of the numeric equal-degree conclusion to the actual graph. -/
theorem excludes_equal_rows {n k : Nat} (g : Colouring n k)
    (e : Embedding (packed 8 (word8 7)) g) (a : Fin 8) (b : Fin n) (S : Finset (Fin n))
    (ha : e.site a ∉ S) (hb : b ∉ S) (outside : ∀ x, e.site x ≠ b)
    (degrees : ∀ x, x ≠ a → ∀ c, row g (insert (e.site a) S) (e.site x) c =
      row g (insert b S) (e.site x) c) : ¬ Realizable g := by
  apply excludes_duplicate g e a b outside
  intro x xa
  exact (twin_of_row g S (e.site a) b (e.site x) ha hb (e.site.injective.ne xa)
    (outside x) (degrees x xa)).symm

end Erdos132.SingleEdgePhysical
#print axioms Erdos132.SingleEdgePhysical.twin_of_row
#print axioms Erdos132.SingleEdgePhysical.excludes_duplicate
#print axioms Erdos132.SingleEdgePhysical.excludes_equal_rows
