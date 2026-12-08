import factory

namespace Erdos132W50

open Filter OMA.S_erdos_132

/-- The finite-set minimum is attained in every cardinality. -/
private theorem attained (n : ℕ) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n ∧
      (rareDistances A).card = minRareCount n := by
  let S : Set ℕ := {k | ∃ A : Finset (EuclideanSpace ℝ (Fin 2)),
    A.card = n ∧ (rareDistances A).card = k}
  obtain ⟨B,hB⟩ := OMA.R_erdos_132_R1.configuration_exists n
  have nonempty : S.Nonempty := ⟨(rareDistances B).card,B,hB,rfl⟩
  exact Nat.sInf_mem nonempty

/-- The unconditional planar level theorem of Factory's Erdős 132 proof
implies the exact asymptotic conjunct in the original catalogue. -/
theorem asymptotic_of_factory :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨k,hk⟩ := exists_nat_ge b
  obtain ⟨N,hN⟩ := Erdos132.TwoBridge.level_target_curves Erdos132.outsideTwo k
  refine ⟨N,fun n hn => hk.trans ?_⟩
  obtain ⟨A,hA,count⟩ := attained n
  have hbig : N ≤ A.card := hA.symm ▸ hn
  have h : k ≤ minRareCount n := count ▸ hN A hbig
  exact_mod_cast h

end Erdos132W50

#print axioms Erdos132.TwoBridge.level_target_curves
#print axioms Erdos132.outsideTwo
#print axioms Erdos132W50.asymptotic_of_factory
