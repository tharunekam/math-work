module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Setoid.Basic

/-! The stabilizer of zero for the twisted action associated to a cocycle is its zero
fibre. Two group elements give the same cocycle value precisely when they lie in the
same left coset of that subgroup. The subgroup is not assumed normal. -/

@[expose] public section

namespace BSDResearch

variable {G A : Type*} [Group G] [AddCommGroup A]
    (a : G → A →+ A) (inj : ∀ g, Function.Injective (a g))
    (c : G → A) (law : ∀ g h, c (g * h) = c g + a g (c h))

include a inj law

private theorem zero_inv_mul_iff (g h : G) : c (g⁻¹ * h) = 0 ↔ c g = c h := by
  have hz : c h = c g + a g (c (g⁻¹ * h)) := by simpa [← mul_assoc] using law g (g⁻¹ * h)
  constructor
  · intro hh
    simpa [hh] using hz.symm
  · intro heq
    apply inj g
    rw [map_zero]
    apply add_left_cancel (a := c g)
    simpa only [add_zero] using hz.symm.trans heq.symm

/-- The subgroup where the cocycle has value zero. -/
def cocycleZeroSubgroup : Subgroup G where
  carrier := {g | c g = 0}
  one_mem' := by simpa using (zero_inv_mul_iff a inj c law 1 1).mpr rfl
  mul_mem' := by
    intro g h hg hh
    change c g = 0 at hg
    change c h = 0 at hh
    change c (g * h) = 0
    rw [law, hg, hh, map_zero, add_zero]
  inv_mem' := by
    intro g hg
    have h1 : c 1 = 0 := by simpa using (zero_inv_mul_iff a inj c law 1 1).mpr rfl
    change c g = 0 at hg
    change c g⁻¹ = 0
    simpa using (zero_inv_mul_iff a inj c law g 1).mpr (hg.trans h1.symm)

/-- The number of values of a cocycle equals the index of its zero stabilizer. -/
theorem cocycleZeroSubgroup_index :
    (cocycleZeroSubgroup a inj c law).index = Nat.card (Set.range c) := by
  let H := cocycleZeroSubgroup a inj c law
  have hrel : QuotientGroup.leftRel H = Setoid.ker c := by
    apply Setoid.ext
    intro g h
    exact QuotientGroup.leftRel_apply.trans (zero_inv_mul_iff a inj c law g h)
  change Nat.card (Quotient (QuotientGroup.leftRel H)) = Nat.card (Set.range c)
  rw [hrel]
  exact Nat.card_congr (Setoid.quotientKerEquivRange c)

/-- Each subgroup of zero restriction has index divisible by the number of values. -/
theorem cocycle_range_card_dvd_subgroup_index (H : Subgroup G) (hzero : ∀ g ∈ H, c g = 0) :
    Nat.card (Set.range c) ∣ H.index := by
  rw [← cocycleZeroSubgroup_index a inj c law]
  exact Subgroup.index_dvd_of_le (show H ≤ cocycleZeroSubgroup a inj c law from fun g hg => hzero g hg)

end BSDResearch

#print axioms BSDResearch.cocycleZeroSubgroup_index
#print axioms BSDResearch.cocycle_range_card_dvd_subgroup_index
