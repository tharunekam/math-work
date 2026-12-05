import BSDResearch.RegisteredPeriodIndex

/-! The splitting index is also the gcd of the actual point-orbit cardinalities of a
single representative's twisted action on the geometric points. Changing the point
translates the image of the corresponding shifted cocycle. -/

open scoped Classical
open WeierstrassCurve
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

namespace BSDResearch

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

/-- The orbit of a geometric point for the action twisted by the cocycle. -/
def twistedPointOrbit (c : locallyTrivialCocycles E) (P : Affine.Point (E⁄(AlgebraicClosure K))) :
    Set (Affine.Point (E⁄(AlgebraicClosure K))) := Set.range (fun g => c.val g + pointAction E g P)

private def subRangeEquiv {G A : Type*} [AddCommGroup A] (f : G → A) (P : A) :
    Set.range f ≃ Set.range (fun g => f g - P) where
  toFun x := ⟨x.val - P, by obtain ⟨g, hg⟩ := x.property; exact ⟨g, congrArg (· - P) hg⟩⟩
  invFun y := ⟨y.val + P, by obtain ⟨g, hg⟩ := y.property; exact ⟨g, by rw [← hg, sub_add_cancel]⟩⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv y := Subtype.ext (add_sub_cancel_right _ _)

/-- Each geometric orbit is a translate of the image of the shifted representative. -/
theorem twistedPointOrbit_card (c : locallyTrivialCocycles E) (P : Affine.Point (E⁄(AlgebraicClosure K))) :
    Nat.card (twistedPointOrbit E c P) = Nat.card (Set.range (CarterleffenKummer.shiftCocycle c (-P)).val) := by
  have he : (CarterleffenKummer.shiftCocycle c (-P)).val =
      fun g => (c.val g + pointAction E g P) - P := by
    funext g
    change c.val g - (pointAction E g (-P) - -P) = _
    rw [map_neg]
    abel
  rw [he]
  exact Nat.card_congr (subRangeEquiv (fun g => c.val g + pointAction E g P) P)

/-- Each twisted orbit has cardinality exactly the degree of a finite splitting field
for the cocycle class. The restriction already has the displayed geometric witness. -/
theorem twistedPointOrbit_realized_by_splitting_degree (c : locallyTrivialCocycles E)
    (P : Affine.Point (E⁄(AlgebraicClosure K))) :
    ∃ F : IntermediateField K (AlgebraicClosure K), FiniteDimensional K F ∧
      Module.finrank K F = Nat.card (twistedPointOrbit E c P) ∧
      ∀ σ : Field.absoluteGaloisGroup K, σ ∈ F.fixingSubgroup → c.val σ = pointAction E σ (-P) - (-P) := by
  obtain ⟨F, hf, hdegree, hz⟩ :=
    representative_image_realized_as_splitting_degree E (CarterleffenKummer.shiftCocycle c (-P))
  refine ⟨F, hf, hdegree.trans (twistedPointOrbit_card E c P).symm, ?_⟩
  intro σ hσ
  exact sub_eq_zero.mp (hz σ hσ)

/-- The gcd of the cardinalities of all twisted point orbits for a fixed representative
has precisely the same divisors as the class splitting index. -/
theorem dvd_shaSplittingIndex_iff_dvd_twistedPointOrbits (c : locallyTrivialCocycles E) (k : ℕ) :
    k ∣ shaSplittingIndex E (Quot.mk _ c) ↔ ∀ P : Affine.Point (E⁄(AlgebraicClosure K)),
      k ∣ Nat.card (twistedPointOrbit E c P) := by
  rw [dvd_shaSplittingIndex_iff_dvd_images]
  constructor
  · intro h P
    rw [twistedPointOrbit_card]
    apply h
    symm
    apply Quot.sound
    refine ⟨-P, fun σ => ?_⟩
    change c.val σ - (c.val σ - (pointAction E σ (-P) - (-P))) = pointAction E σ (-P) - (-P)
    abel
  · intro h d hdc
    have he := congrArg (classValue E) hdc.symm
    change cochainClass (pointAction E) c.val = cochainClass (pointAction E) d.val at he
    obtain ⟨Q, hQ⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
    have hshift : (CarterleffenKummer.shiftCocycle c Q).val = d.val := by
      funext σ
      have hz : pointAction E σ Q - Q = c.val σ - d.val σ := congrFun hQ σ
      change c.val σ - (pointAction E σ Q - Q) = d.val σ
      rw [hz]
      abel
    have hcard := h (-Q)
    rw [twistedPointOrbit_card, neg_neg, hshift] at hcard
    exact hcard

end BSDResearch

#print axioms BSDResearch.twistedPointOrbit_card
#print axioms BSDResearch.twistedPointOrbit_realized_by_splitting_degree
#print axioms BSDResearch.dvd_shaSplittingIndex_iff_dvd_twistedPointOrbits
