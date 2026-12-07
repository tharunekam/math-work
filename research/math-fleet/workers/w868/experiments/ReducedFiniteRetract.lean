import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace W868.ReducedGraphs

open Filter

variable {I : Type*} {V : I → Type*}

noncomputable def representative (D : Filter I) (x : D.Product V) : ∀ i, V i :=
  @Quotient.out _ (D.productSetoid V) x

theorem representative_class (D : Filter I) (x : ∀ i, V i) :
    ∀ᶠ i in D, representative D (x : D.Product V) i = x i :=
  @Quotient.exact _ (D.productSetoid V) _ _ (Quotient.out_eq _)

/-- The ordinary reduced product of graphs over a proper filter. -/
noncomputable def reduced (D : Filter I) [D.NeBot] (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (D.Product V) where
  Adj x y := ∀ᶠ i in D, (G i).Adj (representative D x i) (representative D y i)
  symm := ⟨fun _ _ h => h.mono (fun _ edge => edge.symm)⟩
  loopless := ⟨fun _ h => let ⟨_,bad⟩ := h.exists; bad.ne rfl⟩

theorem finite_value {K : Type*} [Finite K] (U : Ultrafilter I) (p : I → K) :
    ∃ k, ∀ᶠ i in U, p i = k := by
  obtain ⟨k,eq⟩ := Ultrafilter.eq_pure_of_finite (U.map p)
  refine ⟨k,?_⟩
  change ∀ᶠ v in ((U.map p : Ultrafilter K) : Filter K), v = k
  rw [eq]
  exact rfl

/-- A D-large family of sections and a U-large family of retractions induce
a genuine graph retraction on D-equivalence classes when the target is finite. -/
theorem finite_retract {K : Type*} [Finite K] (D : Filter I) [D.NeBot]
    (U : Ultrafilter I) (extend : (U : Filter I) ≤ D)
    (G : ∀ i, SimpleGraph (V i)) (H : SimpleGraph K)
    (s : K → ∀ i, V i) (p : ∀ i, V i → K)
    (edgeUp : ∀ x y, H.Adj x y → ∀ᶠ i in D, (G i).Adj (s x i) (s y i))
    (edgeDown : ∀ᶠ i in U, ∀ x y, (G i).Adj x y → H.Adj (p i x) (p i y))
    (identity : ∀ x, ∀ᶠ i in U, p i (s x i) = x) :
    ∃ sectionMap : H →g reduced D G, ∃ projection : reduced D G →g H,
      Function.LeftInverse projection sectionMap := by
  classical
  let sect (x : K) : D.Product V := (s x : D.Product V)
  let project (x : D.Product V) := (finite_value U (fun i => p i (representative D x i))).choose
  have limit (x : D.Product V) : ∀ᶠ i in U, p i (representative D x i) = project x :=
    (finite_value U _).choose_spec
  have up {x y : K} (edge : H.Adj x y) : (reduced D G).Adj (sect x) (sect y) := by
    filter_upwards [representative_class D (s x),representative_class D (s y),edgeUp x y edge]
      with i hx hy h
    simpa only [sect,hx,hy] using h
  have down {x y : D.Product V} (edge : (reduced D G).Adj x y) : H.Adj (project x) (project y) := by
    have ae : ∀ᶠ i in U, (G i).Adj (representative D x i) (representative D y i) :=
      Filter.Eventually.filter_mono extend edge
    obtain ⟨i,hi,hj,hk,hl⟩ := (ae.and (edgeDown.and ((limit x).and (limit y)))).exists
    exact hk ▸ hl ▸ hj _ _ hi
  refine ⟨⟨sect,fun h => up h⟩,⟨project,fun h => down h⟩,?_⟩
  intro x
  have ae := Filter.Eventually.filter_mono extend (representative_class D (s x))
  obtain ⟨i,hx,hu,hv⟩ := (ae.and ((identity x).and (limit (sect x)))).exists
  change project (sect x) = x
  rw [← hv]
  change p i (representative D (s x : D.Product V) i) = x
  rw [hx,hu]

end W868.ReducedGraphs

#print axioms W868.ReducedGraphs.finite_retract
