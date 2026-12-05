import W96SidonExtension

/-! An exact gluing criterion when each of the two single-type sumsets is disjoint
from the mixed sumset. It applies to the two arcs used in perfect difference completion. -/

namespace W96SidonUnion

open Set

/-- Under the mixed-sum exclusions, a union of two Sidon sets is Sidon exactly
when their positive difference sets and their unordered sumsets are disjoint.
Disjointness of the sets is needed in the forward implication. -/
theorem sidon_union_iff {F T : Set ℕ} (hF : IsSidon F) (hT : IsSidon T)
    (dis : ∀ a ∈ F, a ∉ T)
    (mixedOld : ∀ f ∈ F, ∀ x ∈ T, ∀ a ∈ F, ∀ b ∈ F, f+x ≠ a+b)
    (mixedNew : ∀ f ∈ F, ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, f+x ≠ y+z) :
    IsSidon (F ∪ T) ↔
      (∀ a ∈ F, ∀ b ∈ F, ∀ x ∈ T, ∀ y ∈ T, a < b → x < y → b-a ≠ y-x) ∧
      (∀ a ∈ F, ∀ b ∈ F, ∀ x ∈ T, ∀ y ∈ T, a+b ≠ x+y) := by
  constructor
  · intro h
    constructor
    · intro a ha b hb x hx y hy hab hxy eqn
      have he : b+x = a+y := by omega
      rcases h b (Or.inl hb) a (Or.inl ha) x (Or.inr hx) y (Or.inr hy) he with
        ⟨hba, _⟩ | ⟨hby, _⟩
      · omega
      · exact dis b hb (hby.symm ▸ hy)
    · intro a ha b hb x hx y hy he
      rcases h a (Or.inl ha) x (Or.inr hx) b (Or.inl hb) y (Or.inr hy) he with
        ⟨hax, _⟩ | ⟨hay, _⟩
      · exact dis a ha (hax.symm ▸ hx)
      · exact dis a ha (hay.symm ▸ hy)
  · rintro ⟨sep, sums⟩ a ha b hb c hc d hd he
    rcases ha with haF | haT <;> rcases hb with hbF | hbT <;>
      rcases hc with hcF | hcT <;> rcases hd with hdF | hdT
    all_goals first
      | exact hF a haF b hbF c hcF d hdF he
      | exact hT a haT b hbT c hcT d hdT he
      | exact Or.inl (W96SidonExtension.mixed_sum_inj sep haF hbF hcT hdT he)
      | exact Or.inr (W96SidonExtension.mixed_sum_inj sep haF hdF hcT hbT (by omega))
      | exact Or.inr (and_comm.mp (W96SidonExtension.mixed_sum_inj sep hcF hbF haT hdT (by omega)))
      | exact Or.inl (and_comm.mp (W96SidonExtension.mixed_sum_inj sep hcF hdF haT hbT (by omega)))
      | exact False.elim (sums a haF c hcF b hbT d hdT he)
      | exact False.elim (sums b hbF d hdF a haT c hcT he.symm)
      | exact False.elim (mixedOld a haF c hcT b hbF d hdF he)
      | exact False.elim (mixedOld c hcF a haT b hbF d hdF (by omega))
      | exact False.elim (mixedOld b hbF d hdT a haF c hcF he.symm)
      | exact False.elim (mixedOld d hdF b hbT a haF c hcF (by omega))
      | exact False.elim (mixedNew a haF c hcT b hbT d hdT he)
      | exact False.elim (mixedNew c hcF a haT b hbT d hdT (by omega))
      | exact False.elim (mixedNew b hbF d hdT a haT c hcT he.symm)
      | exact False.elim (mixedNew d hdF b hbT a haT c hcT (by omega))

end W96SidonUnion
