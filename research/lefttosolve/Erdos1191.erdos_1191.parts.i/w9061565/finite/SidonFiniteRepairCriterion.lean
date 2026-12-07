import SidonRepairEquivalence
import SidonPerfectDifferenceRigidity

namespace SidonFiniteRepairCriterion

open SidonInsertion (Row Valid)
open SidonPerfectDifferenceRigidity (partners finite_partner_bound)

/-- A missing point can be added to a Sidon set after finitely many old
deletions exactly when finitely many old summands participate in x+a=b+c. -/
theorem finite_repair_iff_partners_finite {S : Set ℕ} (sid : IsSidon S)
    {x : ℕ} (hx : x ∉ S) :
    (∃ D : Finset ℕ, IsSidon (insert x (S \ (D : Set ℕ)))) ↔ (partners S x).Finite := by
  classical
  constructor
  · rintro ⟨D, hd⟩
    obtain ⟨B, sub, _⟩ := finite_partner_bound sid hx D hd
    exact B.finite_toSet.subset sub
  · intro hp
    let D := hp.toFinset ∪ Finset.Iic (2*x)
    let T := S \ (D : Set ℕ)
    have sidT : IsSidon T := fun a ha b hb c hc d hd eqn => sid a ha.1 b hb.1 c hc.1 d hd.1 eqn
    have hxT : x ∉ T := fun h => hx h.1
    have none (r : Row) : r ∈ (∅ : Finset Row) ↔ Valid T x r := by
      constructor
      · simp
      · intro h
        obtain ⟨ha, hb, hc, _, eqn⟩ := h
        have hy : r.b ∈ partners S x := ⟨hb.1, r.a, ha.1, r.c, hc.1, eqn⟩
        exact (hb.2 (Finset.mem_union_left _ (hp.mem_toFinset.mpr hy))).elim
    have repaired := (SidonRepairEquivalence.repair_iff sidT hxT ∅ none ∅).mpr
      (show _ from ⟨fun _ he => (Finset.notMem_empty _ he).elim, by
        intro b hb c _hc eqn
        have hle : b ≤ 2*x := by omega
        exact (hb.2 (Finset.mem_union_right _ (Finset.mem_Iic.mpr hle))).elim⟩)
    exact ⟨D, by simpa [T] using repaired⟩

end SidonFiniteRepairCriterion
