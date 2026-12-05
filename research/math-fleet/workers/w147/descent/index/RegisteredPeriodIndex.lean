import BSDResearch.CocycleOrbitIndex
import BSDResearch.RegisteredPrincipalSplittingDegree
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.FieldTheory.Galois.Infinite

/-! The period and index of the registered Tate–Shafarevich class. Splitting is expressed
by a coboundary on the subgroup fixing a finite intermediate field. No normality
hypothesis is imposed. The zero fibre of each continuous cocycle is an open subgroup;
its fixed field realizes the exact cardinality of its twisted orbit as a splitting degree. -/

open scoped Classical
open WeierstrassCurve
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

namespace BSDResearch

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

private theorem pointAction_injective (g : Field.absoluteGaloisGroup K) :
    Function.Injective (pointAction E g) := Affine.Point.map_injective (W' := E) g.toAlgHom

/-- A representative image has size dividing the degree of every finite field on whose
fixing subgroup it vanishes, whether or not the field is normal. -/
theorem representative_image_card_dvd_degree (c : locallyTrivialCocycles E)
    (F : IntermediateField K (AlgebraicClosure K))
    (h : ∀ σ : Field.absoluteGaloisGroup K, σ ∈ F.fixingSubgroup → c.val σ = 0) :
    Nat.card (Set.range c.val) ∣ Module.finrank K F := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index (F := K) (E' := AlgebraicClosure K) (L := F)]
  exact cocycle_range_card_dvd_subgroup_index (pointAction E) (pointAction_injective E)
    c.val c.property.2.1 F.fixingSubgroup h

private theorem exists_equivalent_zero_restriction (c : locallyTrivialCocycles E)
    (F : IntermediateField K (AlgebraicClosure K))
    (h : ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      σ ∈ F.fixingSubgroup → c.val σ = pointAction E σ P - P) :
    ∃ d : locallyTrivialCocycles E, (Quot.mk _ c : sha E) = Quot.mk _ d ∧
      ∀ σ : Field.absoluteGaloisGroup K, σ ∈ F.fixingSubgroup → d.val σ = 0 := by
  obtain ⟨P, hP⟩ := h
  let d := CarterleffenKummer.shiftCocycle c P
  refine ⟨d, ?_, ?_⟩
  · apply Quot.sound
    refine ⟨P, fun σ => ?_⟩
    change c.val σ - (c.val σ - (pointAction E σ P - P)) = pointAction E σ P - P
    abel
  · intro σ hσ
    change c.val σ - (pointAction E σ P - P) = 0
    exact sub_eq_zero.mpr (hP σ hσ)

/-- A class split by a coboundary on an arbitrary finite subextension has period dividing
its degree. The input contains only the local coboundary equation on the fixing subgroup. -/
theorem shaPeriod_dvd_finite_splitting_degree (c : locallyTrivialCocycles E)
    (F : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K F]
    (h : ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      σ ∈ F.fixingSubgroup → c.val σ = pointAction E σ P - P) :
    shaPeriod E (Quot.mk _ c) ∣ Module.finrank K F := by
  obtain ⟨d, heq, hz⟩ := exists_equivalent_zero_restriction E c F h
  rw [heq]
  exact (shaPeriod_dvd_representative_image E d).trans (representative_image_card_dvd_degree E d F hz)

/-- The splitting field attached to the zero fibre has degree exactly the image size,
which is the orbit cardinality for the affine action twisted by the given representative. -/
theorem representative_image_realized_as_splitting_degree (c : locallyTrivialCocycles E) :
    ∃ F : IntermediateField K (AlgebraicClosure K), FiniteDimensional K F ∧
      Module.finrank K F = Nat.card (Set.range c.val) ∧
      ∀ σ : Field.absoluteGaloisGroup K, σ ∈ F.fixingSubgroup → c.val σ = 0 := by
  let H : Subgroup Gal(AlgebraicClosure K/K) :=
    cocycleZeroSubgroup (pointAction E) (pointAction_injective E) c.val c.property.2.1
  have ho : IsOpen H.carrier := c.property.1 0
  let F := IntermediateField.fixedField H
  have hF : F.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨H, H.isClosed_of_isOpen ho⟩ : ClosedSubgroup Gal(AlgebraicClosure K/K))
  have hf : FiniteDimensional K F := (InfiniteGalois.isOpen_iff_finite F).mp (by rw [hF]; exact ho)
  refine ⟨F, hf, ?_, ?_⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index (F := K) (E' := AlgebraicClosure K) (L := F), hF]
    exact cocycleZeroSubgroup_index (pointAction E) (pointAction_injective E) c.val c.property.2.1
  · intro σ hσ
    rw [hF] at hσ
    exact hσ

/-- Degrees of finite subextensions over which a representative of the given class
becomes a coboundary. The fixed algebraic closure is the one in the registered definition. -/
def shaSplittingDegrees (x : sha E) : Set ℕ := {n | ∃ F : IntermediateField K (AlgebraicClosure K),
  FiniteDimensional K F ∧ n = Module.finrank K F ∧ ∃ c : locallyTrivialCocycles E,
  (Quot.mk _ c : sha E) = x ∧ ∃ P : Affine.Point (E⁄(AlgebraicClosure K)),
  ∀ σ : Field.absoluteGaloisGroup K, σ ∈ F.fixingSubgroup → c.val σ = pointAction E σ P - P}

private theorem positive_splitting_degree (x : sha E) : ∃ n, n ∈ shaSplittingDegrees E x ∧ 0 < n := by
  refine Quot.inductionOn x ?_
  intro c
  obtain ⟨F, hf, -, hzero⟩ := representative_image_realized_as_splitting_degree E c
  let := hf
  refine ⟨Module.finrank K F, ⟨F, hf, rfl, c, rfl, 0, ?_⟩, Module.finrank_pos⟩
  intro σ hσ
  simp [hzero σ hσ]

/-- Greatest common divisor of all finite splitting degrees. The finite set used to
compute it contains every common divisor, since one splitting degree is positive. -/
noncomputable def shaSplittingIndex (x : sha E) : ℕ :=
  ((Finset.range ((positive_splitting_degree E x).choose + 1)).filter
    (fun k => ∀ n ∈ shaSplittingDegrees E x, k ∣ n)).lcm id

theorem shaSplittingIndex_dvd (x : sha E) {n : ℕ} (hn : n ∈ shaSplittingDegrees E x) :
    shaSplittingIndex E x ∣ n := by
  unfold shaSplittingIndex
  exact Finset.lcm_dvd (fun k hk => (Finset.mem_filter.mp hk).2 n hn)

theorem dvd_shaSplittingIndex_iff (x : sha E) (k : ℕ) :
    k ∣ shaSplittingIndex E x ↔ ∀ n ∈ shaSplittingDegrees E x, k ∣ n := by
  constructor
  · intro h n hn
    exact h.trans (shaSplittingIndex_dvd E x hn)
  · intro h
    have hs := (positive_splitting_degree E x).choose_spec
    have hk := Nat.le_of_dvd hs.2 (h _ hs.1)
    unfold shaSplittingIndex
    exact Finset.dvd_lcm (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), h⟩)

theorem shaSplittingIndex_pos (x : sha E) : 0 < shaSplittingIndex E x := by
  obtain ⟨n, hn, hpos⟩ := positive_splitting_degree E x
  exact Nat.pos_of_dvd_of_pos (shaSplittingIndex_dvd E x hn) hpos

/-- The period of every registered class divides the gcd of its finite splitting degrees. -/
theorem shaPeriod_dvd_shaSplittingIndex (x : sha E) : shaPeriod E x ∣ shaSplittingIndex E x := by
  apply (dvd_shaSplittingIndex_iff E x _).2
  rintro n ⟨F, hf, rfl, c, hcx, hP⟩
  let := hf
  rw [← hcx]
  exact shaPeriod_dvd_finite_splitting_degree E c F hP

/-- Equivalently, the index is the gcd of the twisted orbit sizes. Each representative
image is the orbit of zero for its twisted action, and the cardinality of such an image
is realized exactly by the degree of its fixed field. -/
theorem dvd_shaSplittingIndex_iff_dvd_images (x : sha E) (k : ℕ) :
    k ∣ shaSplittingIndex E x ↔ ∀ c : locallyTrivialCocycles E,
      (Quot.mk _ c : sha E) = x → k ∣ Nat.card (Set.range c.val) := by
  rw [dvd_shaSplittingIndex_iff]
  constructor
  · intro h c hcx
    obtain ⟨F, hf, hdegree, hz⟩ := representative_image_realized_as_splitting_degree E c
    apply h _
    refine ⟨F, hf, hdegree.symm, c, hcx, 0, ?_⟩
    intro σ hσ
    simp [hz σ hσ]
  · rintro h n ⟨F, hf, rfl, c, hc, hP⟩
    obtain ⟨d, hcd, hz⟩ := exists_equivalent_zero_restriction E c F hP
    exact (h d (hcd.symm.trans hc)).trans (representative_image_card_dvd_degree E d F hz)

end BSDResearch

#print axioms BSDResearch.representative_image_card_dvd_degree
#print axioms BSDResearch.shaPeriod_dvd_finite_splitting_degree
#print axioms BSDResearch.representative_image_realized_as_splitting_degree
#print axioms BSDResearch.shaSplittingIndex_dvd
#print axioms BSDResearch.dvd_shaSplittingIndex_iff
#print axioms BSDResearch.shaSplittingIndex_pos
#print axioms BSDResearch.shaPeriod_dvd_shaSplittingIndex
#print axioms BSDResearch.dvd_shaSplittingIndex_iff_dvd_images
