import W863ChartTransport
import W863PrismSupport

/-! Two ambient maps can be inverse along a projective variety without
being inverse on its ambient vector space. The registered chain
pushforward only uses values on the support of the input. -/

namespace W863PushSupport

open OMA.S_wp_hodge_conjecture W863ChartTransport

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {j : ℕ}

theorem preimage (f : C(A,B)) (c : Chain j A) {t : Simplex j B} (ht : push j f c t ≠ 0) :
    ∃ s : Simplex j A, c s ≠ 0 ∧ f.comp s = t := by
  classical
  obtain ⟨s, hs, eq⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := fun s : Simplex j A => f.comp s)
      (s := c) (Finsupp.mem_support_iff.mpr ht))
  exact ⟨s, Finsupp.mem_support_iff.mp hs, eq⟩

theorem inside {X : Set A} {Y : Set B} (f : C(A,B)) (hf : Set.MapsTo f X Y)
    (c : Chain j A) (hc : ChainIn X c) : ChainIn Y (push j f c) := by
  intro t ht p
  obtain ⟨s, hs, rfl⟩ := preimage f c ht
  exact hf (hc s hs p)

theorem retraction_on {X : Set A} (f : C(A,B)) (g : C(B,A))
    (inverse : ∀ x ∈ X, g (f x) = x) (c : Chain j A) (inside : ChainIn X c) :
    push j g (push j f c) = c := by
  change ((push j g).comp (push j f)) c = (LinearMap.id : Chain j A →ₗ[ℚ] Chain j A) c
  apply W863PrismSupport.agree_on_support
  intro s hs
  rw [LinearMap.comp_apply, push_single, push_single, LinearMap.id_apply]
  exact congrArg (fun t : Simplex j A => Finsupp.single t (c s))
    (ContinuousMap.ext fun p => inverse _ (inside s (Finsupp.mem_support_iff.mp hs) p))

theorem smooth {m n : ℕ} (f : C(HSpace m,HSpace n))
    (pres : ∀ s : Simplex j (HSpace m), IsSmoothSimplex s → IsSmoothSimplex (f.comp s))
    (c : Chain j (HSpace m)) (hc : IsSmoothChain c) : IsSmoothChain (push j f c) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := preimage f c ht
  exact pres s (hc s hs)

end W863PushSupport
