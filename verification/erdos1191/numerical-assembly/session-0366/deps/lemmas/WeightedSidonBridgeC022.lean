import lemmas.EndpointGapInvolution3727
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Prod

/-!
# Consistent endpoint codes supply the finite Sidon interfaces

Session `sess-20261210-0111-c022`.  These bridges derive the two injectivity
premises of the weighted finite incidence bounds directly from the registered
consistency premise.  Product sums are injective when every low mark precedes
every remote mark.  Tagged increasing remote pairs have distinct gap labels
when their blocks are disjoint.  Neither injectivity property is assumed.
-/

namespace WeightedSidonBridgeC022

open EndpointGapInvolution

/-- A represented positive difference determines both of its marked endpoints. -/
theorem marked_gap_endpoints {b : ℕ → ℕ} (code : Consistent b)
    {a c u v : ℕ} (ha : Mark b a) (hc : Mark b c)
    (hu : Mark b u) (hv : Mark b v) (hac : a < c) (huv : u < v)
    (hgap : c - a = v - u) : a = u ∧ c = v := by
  have hleft := difference code ha hc hac
  have hright := difference code hu hv huv
  rw [hgap, hright] at hleft
  exact ⟨hleft.symm, by omega⟩

/-- Low/remote sum injectivity, in the direct finite-membership form used by
the weighted product interval lower bound. -/
theorem product_sum_injective {b : ℕ → ℕ} (code : Consistent b)
    (P R : Finset ℕ)
    (hP : ∀ a ∈ P, Mark b a) (hR : ∀ r ∈ R, Mark b r)
    (hsep : ∀ a ∈ P, ∀ r ∈ R, a < r) :
    ∀ p ∈ P ×ˢ R, ∀ q ∈ P ×ˢ R,
      p.1 + p.2 = q.1 + q.2 → p = q := by
  rintro ⟨a, r⟩ hp ⟨c, t⟩ hq hsum
  obtain ⟨ha, hr⟩ := Finset.mem_product.mp hp
  obtain ⟨hc, ht⟩ := Finset.mem_product.mp hq
  have endpoints := marked_outer_pair_eq_of_sum_eq code
    (hP a ha) (hR r hr) (hP c hc) (hR t ht)
    (hsep a ha r hr) (hsep c hc t ht) hsum
  exact Prod.ext endpoints.1 endpoints.2

/-- The same sum injectivity as a `Set.InjOn` statement. -/
theorem product_sum_injOn {b : ℕ → ℕ} (code : Consistent b)
    (P R : Finset ℕ)
    (hP : ∀ a ∈ P, Mark b a) (hR : ∀ r ∈ R, Mark b r)
    (hsep : ∀ a ∈ P, ∀ r ∈ R, a < r) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) (↑(P ×ˢ R) : Set (ℕ × ℕ)) := by
  intro p hp q hq hsum
  exact product_sum_injective code P R hP hR hsep p hp q hq hsum

/-- Tagging increasing remote mark pairs does not introduce multiplicity in
their positive-gap labels: consistency recovers the endpoints, and block
disjointness recovers the tag. -/
theorem tagged_remote_gap_injOn {b : ℕ → ℕ} (code : Consistent b)
    (J : Finset ℕ) (R : ℕ → Finset ℕ)
    (hmarks : ∀ j ∈ J, ∀ x ∈ R j, Mark b x)
    (hdisjoint : ∀ j ∈ J, ∀ k ∈ J, ∀ x ∈ R j, x ∈ R k → j = k) :
    Set.InjOn (fun p : Σ _ : ℕ, ℕ × ℕ => p.2.2 - p.2.1)
      (↑(J.sigma fun j => (R j ×ˢ R j).filter fun p => p.1 < p.2) :
        Set (Σ _ : ℕ, ℕ × ℕ)) := by
  intro p hp q hq hgap
  rcases p with ⟨j, a, c⟩
  rcases q with ⟨k, u, v⟩
  have hpmem : j ∈ J ∧ (a ∈ R j ∧ c ∈ R j) ∧ a < c := by
    simpa only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product] using hp
  have hqmem : k ∈ J ∧ (u ∈ R k ∧ v ∈ R k) ∧ u < v := by
    simpa only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product] using hq
  obtain ⟨hj, ⟨ha, hc⟩, hac⟩ := hpmem
  obtain ⟨hk, ⟨hu, hv⟩, huv⟩ := hqmem
  have endpoints := marked_gap_endpoints code
    (hmarks j hj a ha) (hmarks j hj c hc)
    (hmarks k hk u hu) (hmarks k hk v hv) hac huv hgap
  rcases endpoints with ⟨rfl, rfl⟩
  have hjk := hdisjoint j hj k hk a ha hu
  subst k
  rfl

/-- Direct finite-membership form of tagged remote gap injectivity. -/
theorem tagged_remote_gap_injective {b : ℕ → ℕ} (code : Consistent b)
    (J : Finset ℕ) (R : ℕ → Finset ℕ)
    (hmarks : ∀ j ∈ J, ∀ x ∈ R j, Mark b x)
    (hdisjoint : ∀ j ∈ J, ∀ k ∈ J, ∀ x ∈ R j, x ∈ R k → j = k) :
    ∀ p ∈ J.sigma (fun j => (R j ×ˢ R j).filter fun p => p.1 < p.2),
      ∀ q ∈ J.sigma (fun j => (R j ×ˢ R j).filter fun p => p.1 < p.2),
        p.2.2 - p.2.1 = q.2.2 - q.2.1 → p = q := by
  intro p hp q hq hgap
  exact tagged_remote_gap_injOn code J R hmarks hdisjoint hp hq hgap

end WeightedSidonBridgeC022

#print axioms WeightedSidonBridgeC022.marked_gap_endpoints
#print axioms WeightedSidonBridgeC022.product_sum_injective
#print axioms WeightedSidonBridgeC022.product_sum_injOn
#print axioms WeightedSidonBridgeC022.tagged_remote_gap_injOn
#print axioms WeightedSidonBridgeC022.tagged_remote_gap_injective
