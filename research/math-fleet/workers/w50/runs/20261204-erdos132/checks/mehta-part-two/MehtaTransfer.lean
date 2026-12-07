import Mathlib
import Solution
import OMAStatements.S_erdos_132

/-!
Transfer of Dwij Mehta's asymptotic theorem to the second conjunct of the
Left to Solve statement. Mehta's proof source is pinned separately. This file
supplies only the change of definitions and the cast from naturals to reals.
-/

namespace Erdos132MehtaTransfer

open Filter
open OMA.S_erdos_132
open scoped Classical Topology

private theorem realized_of_positive (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ)
    (h : 0 < pairMultiplicity A d) :
    d ∈ A.offDiag.image (fun p => dist p.1 p.2) := by
  classical
  have hcard : 0 < (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card := by
    unfold pairMultiplicity at h
    omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hcard
  exact Finset.mem_image.mpr ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩

theorem counts_equal (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    (rareDistances A).card = (Erdos132.lowMultiplicityDistances A).ncard := by
  classical
  have he : (↑(rareDistances A) : Set ℝ) = Erdos132.lowMultiplicityDistances A := by
    ext d
    change d ∈ rareDistances A ↔ 0 < pairMultiplicity A d ∧ pairMultiplicity A d ≤ A.card
    rw [rareDistances, Finset.mem_filter]
    constructor
    · rintro ⟨_, hpos, hcard⟩
      exact ⟨by omega, hcard⟩
    · rintro ⟨hpos, hcard⟩
      exact ⟨realized_of_positive A d hpos, by omega, hcard⟩
  rw [← he, Set.ncard_coe_finset]

theorem minima_equal (n : ℕ) : minRareCount n = Erdos132.minLowMultiplicityDistances n := by
  unfold minRareCount Erdos132.minLowMultiplicityDistances
  apply congrArg sInf
  ext k
  change (∃ A : Finset (EuclideanSpace ℝ (Fin 2)),
    A.card = n ∧ (rareDistances A).card = k) ↔
    ∃ (A : Finset (EuclideanSpace ℝ (Fin 2))) (_ : A.card = n),
      (Erdos132.lowMultiplicityDistances A).ncard = k
  constructor
  · rintro ⟨A, hA, hk⟩
    exact ⟨A,hA,(counts_equal A).symm.trans hk⟩
  · rintro ⟨A,hA,hk⟩
    exact ⟨A,hA,(counts_equal A).trans hk⟩

theorem asymptotic :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨k, hk⟩ := exists_nat_ge b
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp Erdos132.erdos_132.parts.ii) k
  refine ⟨N, fun n hn => hk.trans ?_⟩
  have hkn : k ≤ minRareCount n := by
    rw [minima_equal]
    exact hN n hn
  exact_mod_cast hkn

#print axioms Erdos132.erdos_132.parts.ii
#print axioms counts_equal
#print axioms minima_equal
#print axioms asymptotic

end Erdos132MehtaTransfer
