import BispoMapCore
import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1
import Batteries.Tactic.OpenPrivate

/-! Weighted transportation from the published double-apex-deleted target.
The target theorem itself is an explicit input to this Lean declaration. -/

namespace VegaBispoMaps
open scoped Classical
open private hom_pullback_sparse_half from OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1

/-- Every nonnegative normalized weighting on the fourteen-vertex target has a sparse half. -/
def TargetSparse : Prop :=
  ∀ (W : Host → ℝ), (∀ b, 0 ≤ W b) → (∑ b, W b) = 1 →
    ∃ t : Host → ℝ, (∀ b, 0 ≤ t b ∧ t b ≤ W b) ∧ (∑ b, t b) = 1/2 ∧
      25*(∑ a : Host, ∑ b : Host, if targetEdge a b = true then t a*t b else 0) ≤ 1

theorem weighted_half_of_Bispo (target : TargetSparse) (k : Fin 11) (w : Vertex → ℝ) (hw : ∀ z, 0 ≤ w z)
    (norm : (∑ z, w z) = 1) (off : ∀ z, inside k z = false → w z = 0) :
    ∃ s : Vertex → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1/2 ∧
      25*(∑ x : Vertex, ∑ y : Vertex, if edge x y = true then s x*s y else 0) ≤ 1 := by
  classical
  let z₀ := omitted k
  let φ := image k
  let W : Host → ℝ := fun b => ∑ x ∈ Finset.univ.filter (fun x => x ≠ z₀ ∧ φ x = b), w x
  have zero : w z₀ = 0 := off _ (omitted_inactive k)
  have pos : ∀ b, 0 ≤ W b := fun b => Finset.sum_nonneg fun x _ => hw x
  have mass : (∑ b, W b) = 1 := by
    have erased : (∑ x : Vertex, w x) = ∑ x ∈ Finset.univ.erase z₀, w x := by
      symm
      refine Finset.sum_subset (Finset.erase_subset _ _) fun x _ hx => ?_
      have eq : x = z₀ := by
        by_contra h
        exact hx (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
      rw [eq,zero]
    rw [← norm,erased,← Finset.sum_fiberwise_of_maps_to (g := φ)
      (t := (Finset.univ : Finset Host)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr (by ext x; simp [Finset.mem_erase]) fun _ _ => rfl
  obtain ⟨t,box,total,cost⟩ := target W pos mass
  let R (x y : Vertex) : Prop := inside k x = true ∧ inside k y = true ∧ edge x y = true
  have maps : ∀ x y, x ≠ z₀ → y ≠ z₀ → R x y → targetEdge (φ x) (φ y) = true := by
    intro x y _ _ h
    exact original_edges k x y h.1 h.2.1 h.2.2
  obtain ⟨s,hs,hm,he⟩ := hom_pullback_sparse_half R (fun a b : Host => targetEdge a b = true) w hw z₀ φ maps ⟨t,box,total,cost⟩
  have vanishes (x : Vertex) (hx : inside k x = false) : s x=0 :=
    le_antisymm ((hs x).2.trans_eq (off x hx)) (hs x).1
  have same (x y : Vertex) : (if edge x y = true then s x*s y else 0) =
      (if R x y then s x*s y else 0) := by
    by_cases hx : inside k x = false
    · simp only [vanishes x hx,zero_mul,ite_self]
    by_cases hy : inside k y = false
    · simp only [vanishes y hy,mul_zero,ite_self]
    have ax : inside k x = true := by
      cases h : inside k x
      · exact False.elim (hx h)
      · rfl
    have ay : inside k y = true := by
      cases h : inside k y
      · exact False.elim (hy h)
      · rfl
    simp [R,ax,ay]
  refine ⟨s,hs,hm,?_⟩
  calc
    25*(∑ x : Vertex, ∑ y : Vertex, if edge x y = true then s x*s y else 0) =
        25*(∑ x : Vertex, ∑ y : Vertex, if R x y then s x*s y else 0) := by
          rw [show (∑ x : Vertex, ∑ y : Vertex, if edge x y = true then s x*s y else 0) =
            (∑ x : Vertex, ∑ y : Vertex, if R x y then s x*s y else 0) from
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => same x y]
    _ ≤ 1 := he


theorem finite_half_of_Bispo {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (k : Fin 11) (f : X → Vertex)
    (support : ∀ v, inside k (f v) = true)
    (preserves : ∀ u v, G.Adj u v → edge (f u) (f v) = true)
    (published : ∀ h : X → Host, (∀ u v, G.Adj u v → targetEdge (h u) (h v) = true) →
      ∃ T : Set X, 2*T.ncard+1 ≥ Fintype.card X ∧ 50*(G.induce T).edgeSet.ncard ≤ Fintype.card X^2) :
    ∃ T : Set X, 2*T.ncard+1 ≥ Fintype.card X ∧ 50*(G.induce T).edgeSet.ncard ≤ Fintype.card X^2 := by
  obtain ⟨h, maps⟩ := map_to_double_deletion G.Adj k f support preserves
  exact published h maps
end VegaBispoMaps
#print axioms VegaBispoMaps.weighted_half_of_Bispo
#print axioms VegaBispoMaps.finite_half_of_Bispo
