module
prelude
public import DisjointAnchorBins
public import Mathlib.Algebra.Group.Subgroup.Defs

@[expose] public section
namespace Erdos41.OrderedIntegralAnchors

variable {G : Type u} [AddGroup G]

/-- Every integral expression in sites of a genuine additive subgroup stays in it. -/
theorem Span.mem_subgroup {sites : List G} {x : G} (expr : Span sites x)
    (K : AddSubgroup G) (inside : ∀ y ∈ sites, y ∈ K) : x ∈ K := by
  induction expr with
  | member hm => exact inside _ hm
  | zero => exact K.zero_mem
  | add _ _ ih₁ ih₂ => exact K.add_mem ih₁ ih₂
  | sub _ _ ih₁ ih₂ => exact K.sub_mem ih₁ ih₂

/-- Actual site anchors in any Mathlib additive group, simultaneously for every subgroup. -/
theorem physical_bin_subgroups {I : Type v} {B : Type w} (value : I → G)
    (label : I → I → I → B) (sites : List I) (bins : List B)
    (covers : ∀ a b c, [a,b,c].Sublist sites → label a b c ∈ bins)
    (sound : ∀ a b c d e f, [a,b,c,d,e,f].Sublist sites → label a b c = label d e f →
      value a+(value b+value c) = value d+(value e+value f)) :
    ∃ a : List I, a.Sublist sites ∧ a.length ≤ 3*bins.length+2 ∧
      ∀ K : AddSubgroup G, (∀ i ∈ a, value i ∈ K) → ∀ i ∈ sites, value i ∈ K := by
  obtain ⟨a,ha,hspan,hsize⟩ :=
    three_sites_per_bin value label add_sub_cancel_right sites bins covers sound
  refine ⟨a,ha,hsize,?_⟩
  intro K hK i hi
  apply (hspan i hi).mem_subgroup K
  intro y hy
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  exact hK j hj

end Erdos41.OrderedIntegralAnchors
#print axioms Erdos41.OrderedIntegralAnchors.physical_bin_subgroups
