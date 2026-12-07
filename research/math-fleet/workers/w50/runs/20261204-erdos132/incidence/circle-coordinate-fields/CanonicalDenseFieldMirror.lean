import DenseFieldMirror
import ConstructibleRare

namespace Erdos132.DenseFieldMirror
open Finset CircleFieldTower ArbitraryFieldRows
open OMA.S_erdos_132 (rareDistances)
open scoped ComplexConjugate Classical

/-- A small canonical rare count forces every outside-quadratic
observer onto a base bisector with the stated number of exchanged
sites. All finite sets and distances are those of the input. -/
theorem forced_by_rare (K:IntermediateField ℚ ℂ) (A B:Finset ℂ) (p:ℂ)
    (sub:B⊆A) (two:2≤A.card) (pa:p∈A) (no:OutsideQuadratics K p)
    (bk:∀x∈B,x∈K) (ck:∀x∈B,conj x∈K)
    (low : 2*(rareDistances (ConstructibleRare.planar A)).card+A.card < 2*(spectrum B).card+2*B.card) :
    ∃x∈B,∃y∈B,x≠y ∧ reflectPair x y p=p ∧
      (∀a b:ℂ,dist (reflectPair x y a) (reflectPair x y b)=dist a b) ∧
      2*(spectrum B).card+2*B.card+2 ≤
        2*(rareDistances (ConstructibleRare.planar A)).card+A.card+(reflected B x y).card := by
  have raw := ConstructibleRare.from_budget A A 0 two (by simp)
  simp only [zero_pow (by decide : 2≠0),mul_zero,zero_add,add_zero] at raw
  obtain little|axis := alternative K A B p sub pa no bk ck
  · omega
  · obtain ⟨x,xb,y,yb,diff,fixed,isom,mass⟩ := axis
    exact ⟨x,xb,y,yb,diff,fixed,isom,by omega⟩

end Erdos132.DenseFieldMirror
#print axioms Erdos132.DenseFieldMirror.forced_by_rare
