import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Frattini

namespace W383Control

theorem finite_two_group_character_detects_proper {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (H : Subgroup G) (hH : H ≠ ⊤) :
    ∃ f : G →* Multiplicative (ZMod 2), Function.Surjective f ∧ H ≤ f.ker := by
  classical
  obtain ⟨M, hM, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  letI : Group.IsNilpotent G := hG.isNilpotent
  letI : M.Normal := ((Group.isNilpotent_of_finite_tfae (G := G)).out 0 2 rfl rfl).mp
    (inferInstance : Group.IsNilpotent G) M hM
  letI : Nontrivial (G ⧸ M) := by
    rcases subsingleton_or_nontrivial (G ⧸ M) with hs | hn
    · exact (hM.1 (QuotientGroup.subgroup_eq_top_of_subsingleton M hs)).elim
    · exact hn
  letI : IsSimpleGroup (G ⧸ M) := by
    refine ⟨?_⟩
    intro K _
    rcases eq_or_lt_of_le (QuotientGroup.le_comap_mk' M K) with he | hl
    · left
      apply Subgroup.comap_injective (QuotientGroup.mk'_surjective M)
      simpa using he.symm
    · right
      apply Subgroup.comap_injective (QuotientGroup.mk'_surjective M)
      simpa using hM.2 _ hl
  letI : Group.IsNilpotent (G ⧸ M) := (hG.to_quotient M).isNilpotent
  have hp : Nat.Prime (Nat.card (G ⧸ M)) := IsSimpleGroup.prime_card
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hG.to_quotient M)
  have hd : Nat.card (G ⧸ M) ∣ 2 :=
    hp.dvd_of_dvd_pow (show Nat.card (G ⧸ M) ∣ 2 ^ n by rw [← hn])
  have hc : Nat.card (G ⧸ M) = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one
  let e : (G ⧸ M) ≃* Multiplicative (ZMod 2) := by
    simpa only [hc] using (zmodCyclicMulEquiv (G := G ⧸ M) inferInstance).symm
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M),
    e.surjective.comp (QuotientGroup.mk'_surjective M), ?_⟩
  intro x hx
  change e (x : G ⧸ M) = 1
  rw [(QuotientGroup.eq_one_iff x).2 (hHM hx), map_one]

theorem subgroup_eq_top_of_characters {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (H : Subgroup G)
    (detected : ∀ f : G →* Multiplicative (ZMod 2),
      Function.Surjective f → ¬H ≤ f.ker) : H = ⊤ := by
  by_contra h
  obtain ⟨f, hf, hker⟩ := finite_two_group_character_detects_proper hG H h
  exact detected f hf hker

end W383Control

#print axioms W383Control.finite_two_group_character_detects_proper
#print axioms W383Control.subgroup_eq_top_of_characters
