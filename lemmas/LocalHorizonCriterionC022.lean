import lemmas.LocalHorizonCapacityC022
import lemmas.LocalHorizonAllowanceC022
import lemmas.ProfileHorizonBridgeC022

/-!
# Local bounded means suffice for a square-root forward allowance

Session sess-20261210-0111-c022. Building on W96, 3727, 6b31, e7c4,
polarized-9c42, the original-gap assignment of cca8 and the c022
incidence criterion. This is a finite implication with an explicit test,
not a proof that any particular scale profile passes it.
-/

namespace LocalHorizonCriterionC022

open Finset EndpointGapInvolution AssignedProxyWeightCCA8 AssignedHorizonMassCCA8
  AssignedHorizonConcentrationCCA8 SeparatedMixingC022 SeparatedHorizonCountC022
  ProfileHorizonBridgeC022 LocalHorizonAllowanceC022

/-- The uniform forward cap follows solely from the endpoint means at
powers of four. It does not require a count profile on low prefixes. -/
theorem forward_local {b : ℕ → ℕ} (code : Consistent b) (P : Finset ℕ)
    (D J s U : ℕ) (hP : ∀ a ∈ P, Mark b a) (hcap : ∀ a ∈ P, a ≤ 4^J)
    (hmean : ∀ j ≤ J, endpointMass b (4^j) ≤ U * 4^j) :
    ∀ a ∈ P, (∑ c ∈ P with a < c ∧ c ≤ 4^s * a, proxyWeight D c) ≤
      allowance D U s := by
  intro a ha
  exact sharp (LocalHorizonCapacityC022.forward_square_capacity
    code P D J s U hP hcap hmean a ha)

/-- With the local quadratic allowance, the test forces r occupied
horizons with adequate mass on original gaps of actual participating
pairs, and at least r qualifying exponents for the full endpoint sum. -/
theorem local_horizons {b : ℕ → ℕ} (code : Consistent b)
    (I P : Finset ℕ) (R : ℕ → Finset ℕ) (B : ℕ → ℕ)
    (H K D J m s p q U r : ℕ)
    (hH : 0 < H) (hHJ : H ≤ 4^J) (hm : 0 < m)
    (hP : ∀ a ∈ P, Mark b a) (hPb : ∀ a ∈ P, m ≤ a ∧ a ≤ H)
    (hR : ∀ i ∈ I, ∀ x ∈ R i, Mark b x)
    (hRb : ∀ i ∈ I, ∀ x ∈ R i, B i < x ∧ x ≤ B i + H)
    (hfar : ∀ i ∈ I, H ≤ B i)
    (hdis : ∀ i ∈ I, ∀ k ∈ I, ∀ x ∈ R i, x ∈ R k → i = k)
    (hmean : ∀ j ≤ J, endpointMass b (4^j) ≤ U * 4^j)
    (hp : p ≤ q * U)
    (htest : test I P R H K D J m (allowance D U s) p q U r) :
    r ≤ (goodHorizons b (separated I P R K (4^s)) p q).card ∧
    r ≤ (fullGood b J p q).card := by
  have hlow (a : ℕ) (ha : a ∈ P) : 1 ≤ a ∧ a ≤ H :=
    ⟨Nat.le_trans hm (hPb a ha).1, (hPb a ha).2⟩
  have hcap (a : ℕ) (ha : a ∈ P) : a ≤ 4^J := (hPb a ha).2.trans hHJ
  have hf := forward_local code P D J s U hP hcap hmean
  have hbudget := separated_budget code I P R (proxyWeight D) B H K (4^s)
    (proxyWeight D m) (allowance D U s) hH hP hlow hR hRb hfar hdis
    (fun a ha => proxy_cap D hm (hPb a ha).1) hf
  let E := separated I P R K (4^s)
  have mem (e : ℕ × ℕ) (he : e ∈ E) : e.1 ∈ P ∧ e.2 ∈ P ∧ e.1 < e.2 := by
    obtain ⟨prod, lt⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1
    exact ⟨(mem_product.mp prod).1, (mem_product.mp prod).2, lt⟩
  have marks (e : ℕ × ℕ) (he : e ∈ E) : Mark b e.1 ∧ Mark b e.2 ∧ e.1 < e.2 :=
    ⟨hP _ (mem e he).1, hP _ (mem e he).2.1, (mem e he).2.2⟩
  have cap (e : ℕ × ℕ) (he : e ∈ E) : e.2 ≤ 4^J := hcap _ (mem e he).2.1
  have hocc : ∀ N ∈ occupied E, endpointMass b N ≤ U * N := by
    intro N hN
    obtain ⟨e, he, rfl⟩ := mem_image.mp hN
    exact hmean _ (horizon_index_le_and_dvd (hlow _ (mem e he).2.1).1 (cap e he)).1
  have hr := force_good_horizons code I P R K (4^s) D J p q U r
    _ _ _ _ _ _ _ hP hcap hocc hp hbudget htest
  exact ⟨hr, hr.trans (restricted_to_full code E J p q marks cap)⟩

end LocalHorizonCriterionC022

#print axioms LocalHorizonCriterionC022.forward_local
#print axioms LocalHorizonCriterionC022.local_horizons

