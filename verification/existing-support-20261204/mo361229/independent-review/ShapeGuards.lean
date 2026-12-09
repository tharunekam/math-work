import LocalProduct

namespace IndependentShapeAudit
variable {ι κ : Type*} (R : ι → Type*) (S : κ → Type*) [∀ i, CommRing (R i)]
  [∀ j, CommRing (S j)] [∀ i, IsLocalRing (R i)] [∀ j, IsLocalRing (S j)]

example (e : ∀ i, R i) : LocalProduct.Primitive e ↔ ∃! i : ι, e = LocalProduct.indicator R i := by
  constructor
  · intro he
    obtain ⟨i, hi⟩ := LocalProduct.primitive_iff.mp he
    refine ⟨i, hi, ?_⟩
    intro j hj
    exact LocalProduct.indicator_injective (hj.symm.trans hi)
  · rintro ⟨i, hi, _⟩
    exact LocalProduct.primitive_iff.mpr ⟨i, hi⟩

example (F : (∀ i, R i) ≃+* (∀ j, S j)) :
    ∃ (σ : ι ≃ κ) (φ : ∀ i, R i ≃+* S (σ i)), ∀ (x : ∀ i, R i) (i : ι), φ i (x i) = F x (σ i) :=
  ⟨LocalProduct.indexEquiv F, LocalProduct.factorEquiv F, fun x i => LocalProduct.factorEquiv_apply F i x⟩

variable (A : Type*) [CommRing A] [IsLocalRing A]

example (e : Empty → A) : ¬ LocalProduct.Primitive e := by
  rw [LocalProduct.primitive_iff]
  rintro ⟨i, _⟩
  exact Empty.elim i

example (e : ℕ → A) : LocalProduct.Primitive e ↔ ∃ i, e = LocalProduct.indicator (fun _ : ℕ => A) i :=
  LocalProduct.primitive_iff

#print axioms LocalProduct.primitive_iff
#print axioms LocalProduct.indexEquiv
#print axioms LocalProduct.factorEquiv
#print axioms LocalProduct.factorEquiv_apply
end IndependentShapeAudit
