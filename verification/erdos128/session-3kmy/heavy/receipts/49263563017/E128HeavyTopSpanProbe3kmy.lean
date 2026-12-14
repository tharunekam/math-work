import FaceLayer9
import ConeCovers
import RouterFinal
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160RouterFinal

theorem links_append {U K : Type*} [DecidableEq U] {n : ℕ}
    (archived : K → Fin n → U)
    {xs ys : List (List U)} {ks ls : List K}
    (hxs : links archived xs ks = true) (hys : links archived ys ls = true) :
    links archived (xs ++ ys) (ks ++ ls) = true := by
  induction xs generalizing ks with
  | nil =>
    cases ks with
    | nil => exact hys
    | cons _ _ => cases hxs
  | cons vs xs ih =>
    cases ks with
    | nil => cases hxs
    | cons k ks =>
      have hparts :
          vs.all (fun u => decide (u ∈ List.ofFn (archived k))) = true ∧
            links archived xs ks = true :=
        Bool.and_eq_true_iff.mp hxs
      exact Bool.and_eq_true_iff.mpr ⟨hparts.1, ih (ks := ks) hparts.2⟩

end W160RouterFinal

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def topDen : X → ℕ := ![60,60,60,60,60,60,60,60,60,60]
def topNum : X → Fin 10 → ℤ := ![![2,-13,50,0,-36,-13,4,2,-15,20],![2,2,-20,-10,4,2,4,2,15,0],![-3,2,0,0,-6,2,4,2,0,0],![-3,2,0,0,4,2,-6,2,0,0],![2,2,-10,0,4,2,4,-3,0,0],![2,2,0,-10,4,2,4,-3,0,0],![2,2,0,0,-6,-3,4,2,0,0],![2,-3,0,0,4,2,-6,2,0,0],![-3,-3,10,10,-6,-3,-6,2,0,0],![2,-3,0,0,4,-3,4,-3,0,0]]
theorem topSpan (w : X → ℝ) : w ∈ space vertices basis884 := by
  apply from_all_axes
  intro i
  apply in_span (fun x => if x=i then (1:ℤ) else 0) (fun j => vertices (basis884 j)) (topDen i) (topNum i)
  · exact (by decide +kernel : ∀ k : X, 0 < topDen k) i
  · exact (by decide +kernel : ∀ (k x : X), (topDen k : ℤ)*(if x=k then 1 else 0) = ∑ j, topNum k j * vertices (basis884 j) x) i
#print axioms topSpan

end W160ConcreteFan
