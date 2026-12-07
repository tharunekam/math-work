import TorsionPhysicalDensity

namespace Erdos132.TorsionAmbientBudget

open OddGridSpectrum OddOrbitPure OddRealRarity

/-- Count the ordered arcs of all high-frequency labels directly in the
actual squared-distance palette. -/
theorem frequency (A : Finset ℂ) (two : 2≤A.card) :
    (palette A).card < (rare A).card + A.card/2 := by
  classical
  let P := palette A
  let R := rare A
  let H := P\R
  have part : H.card+R.card=P.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have maps : Set.MapsTo (fun e : ℂ×ℂ => sqd e.1 e.2) (↑A.offDiag : Set (ℂ×ℂ)) (↑P : Set ℂ) :=
    fun e he => Finset.mem_image_of_mem _ he
  have sum : (∑d∈P,(arc A d).card)=A.offDiag.card := (Finset.card_eq_sum_card_fiberwise maps).symm
  have hn : H⊆P := Finset.sdiff_subset
  have heavy (d : ℂ) (hd : d∈H) : 2*A.card+1≤(arc A d).card := by
    obtain ⟨pd,out⟩ := Finset.mem_sdiff.mp hd
    by_contra! h
    exact out (Finset.mem_filter.mpr ⟨pd,by omega⟩)
  have cost : H.card*(2*A.card+1)≤A.card*(A.card-1) := calc
    _ = ∑_d∈H,(2*A.card+1) := by simp
    _ ≤ ∑d∈H,(arc A d).card := Finset.sum_le_sum heavy
    _ ≤ ∑d∈P,(arc A d).card := Finset.sum_le_sum_of_subset_of_nonneg hn (by intros;omega)
    _ = A.offDiag.card := sum
    _ = _ := by rw [Finset.offDiag_card,Nat.mul_sub,Nat.mul_one]
  have fewer : H.card<A.card/2 := by
    by_contra! bad
    have gap : A.card-1≤2*H.card := by omega
    have bound := Nat.mul_le_mul_left A.card gap
    have pos : 0<H.card := by omega
    nlinarith
  change P.card<R.card+A.card/2
  omega

#print axioms frequency

end Erdos132.TorsionAmbientBudget