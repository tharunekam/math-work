import E128Session82f0.D1Bind

/-!
Transfer of the new alternate-heavy interval through W9061604's original
support homomorphisms. The four finite maps and the transfer argument retain
their original authorship. The additional independent-set bound is explicit.
-/
noncomputable section
namespace E128Session82f0

open W160VegaRounding W9061604VegaDonors
open scoped BigOperators

/-- These are exactly the four alternate-heavy rows in the original table. -/
theorem alternateHeavyRows : ∀ k : Fin 13,
    rowDomain k = (3 : Fin 4) ↔ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 := by
  decide +kernel

/-- The new donor interval transfers through each of its four original maps.
The pushforward bound is retained as a hypothesis; the unrestricted donor
obligation at 2/5 is not asserted here. -/
theorem alternateHeavyRow (k : Fin 13) (hk : rowDomain k = (3 : Fin 4))
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V,
      (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ x ∈ I, w x) < 2/5)
    (hheavy : 1/2 < ∑ p : Fin 8, w (.inl p))
    (support : ∀ i, 0 < w i → active k i = true)
    (hbound : independentBound alpha (W160SupportLift.push (image k) w)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧
      25 * W160VegaRounding.energy (W160VegaRounding.choose w I j) ≤ 1 := by
  have hmass := push_core_mass k w hw support
  rw [hk] at hmass
  have hzero : ∀ j : X, occupied (3 : Fin 4) j = false →
      W160SupportLift.push (image k) w j = 0 := by
    simpa only [hk] using push_zero_off_image k w hw support
  apply mask_of_support_hom true alternateHeavyDomain alternateHeavySparse
    (image k) w hw hn hind
  · exact ⟨⟨lt_of_lt_of_le hheavy hmass, hzero⟩, hbound⟩
  · intro i j edge hi hj
    have h := preserves_edges k i j (support i hi) (support j hj) edge
    simpa [secondDonor, hk, isSecond] using h

#print axioms alternateHeavyRows
#print axioms alternateHeavyRow
end E128Session82f0
