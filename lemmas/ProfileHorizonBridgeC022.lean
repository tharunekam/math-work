import lemmas.SeparatedHorizonCountC022
import lemmas.ProxyShellBudgetC022

/-!
# From finite marked profiles to many actual endpoint means

Session sess-20261210-0111-c022. Uses the W96/3727 endpoint criterion,
6b31's profile framework, the e7c4 and polarized-9c42 counting argument,
the c022 incidence estimates and cca8's original-gap concentration.
The capacity argument specializes session 3727's counting observation
to the given low subset. This is a finite conditional theorem. In particular
the scalar strict inequality is not proved for asymptotic profiles here.
-/

namespace ProfileHorizonBridgeC022

open Finset EndpointGapInvolution AssignedProxyWeightCCA8 AssignedHorizonMassCCA8
  AssignedHorizonConcentrationCCA8 SeparatedMixingC022

/-- The proxy at the bottom of the support bounds all the weights. -/
theorem proxy_cap {m a : ℕ} (D : ℕ) (hm : 0 < m) (ha : m ≤ a) :
    proxyWeight D a ≤ proxyWeight D m := by
  have sq := (Nat.sqrt_le (D^2 / a)).trans (Nat.div_le_div_left ha hm)
  have up := Nat.lt_succ_sqrt (D^2 / m)
  by_contra h
  have hle : (D^2 / m).sqrt.succ ≤ (D^2 / a).sqrt := Nat.lt_of_not_ge h
  exact (Nat.not_le_of_lt up) ((Nat.mul_le_mul hle hle).trans sq)

/-- A universal (possibly coarse) cumulative profile, from marked positive
gap uniqueness alone. A sharper prefix estimate can replace it. -/
theorem sidon_profile {b : ℕ → ℕ} (code : Consistent b) (P : Finset ℕ)
    (hP : ∀ a ∈ P, Mark b a) (j : ℕ) :
    (P.filter fun a => a ≤ 4^j).card ≤ 2 * 2^j := by
  let S := P.filter fun a => a ≤ 4^j
  let E := (S ×ˢ S).filter fun e => e.1 < e.2
  have marks (e : ℕ × ℕ) (he : e ∈ E) : Mark b e.1 ∧ Mark b e.2 ∧ e.1 < e.2 := by
    obtain ⟨hp, hlt⟩ := mem_filter.mp he
    obtain ⟨ha, hc⟩ := mem_product.mp hp
    exact ⟨hP _ (mem_filter.mp ha).1, hP _ (mem_filter.mp hc).1, hlt⟩
  have cap (e : ℕ × ℕ) (he : e ∈ E) : e.2 ≤ 4^j :=
    (mem_filter.mp (mem_product.mp (mem_filter.mp he).1).2).2
  have h := card_le_card (gapLabels_spec code E (4^j) marks cap).1
  unfold gapLabels at h
  rw [card_image_of_injOn (gap_injective code E marks)] at h
  have hcount : S.card.choose 2 ≤ 4^j := by
    simpa only [E, card_product_filter_lt, Nat.card_Icc, Nat.add_sub_cancel] using h
  change S.card ≤ 2 * 2^j
  by_contra hn
  have hbig := (Nat.choose_le_choose 2 (show 2 * 2^j + 1 ≤ S.card from
    Nat.lt_of_not_ge hn)).trans hcount
  rw [Nat.choose_two_right, Nat.add_sub_cancel] at hbig
  have heq : (2 * 2^j + 1) * (2 * 2^j) = 4 * 4^j + 2 * 2^j := by
    rw [show (4:ℕ)^j = 2^j * 2^j by rw [← mul_pow]; rfl]
    ring
  rw [heq] at hbig
  have hpos : 0 < (4:ℕ)^j := Nat.pow_pos (by decide)
  omega

/-- Good horizons counted through actual original-gap fibers give distinct
exponents satisfying the threshold on the full endpoint sum. -/
def fullGood (b : ℕ → ℕ) (J p q : ℕ) : Finset ℕ :=
  (range (J+1)).filter fun j => p * 4^j ≤ q * endpointMass b (4^j)

theorem restricted_to_full {b : ℕ → ℕ} (code : Consistent b)
    (E : Finset (ℕ × ℕ)) (J p q : ℕ)
    (hmarks : ∀ e ∈ E, Mark b e.1 ∧ Mark b e.2 ∧ e.1 < e.2)
    (hcap : ∀ e ∈ E, e.2 ≤ 4^J) :
    (good (occupied E) (restricted b E assignedHorizon) p q).card ≤
      (fullGood b J p q).card := by
  apply Nat.le_trans _ (card_image_le (f := fun j : ℕ => 4^j) (s := fullGood b J p q))
  apply card_le_card
  intro N hN
  obtain ⟨hocc, hgood⟩ := mem_filter.mp hN
  obtain ⟨e, he, rfl⟩ := mem_image.mp hocc
  have hpos (z : ℕ × ℕ) (hz : z ∈ E) : 0 < z.2 :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (hmarks z hz).2.2
  have hj := (horizon_index_le_and_dvd (hpos e he) (hcap e he)).1
  refine mem_image.mpr ⟨horizonIndex e.2, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩, rfl⟩
  apply hgood.trans
  apply Nat.mul_le_mul_left
  apply gapMass_le_endpointMass code
  · exact fun z hz => hmarks z (mem_filter.mp hz).1
  · intro z hz
    obtain ⟨hmem, heq⟩ := mem_filter.mp hz
    rw [← heq]
    exact (horizon_index_bounds z.2 (hpos z hmem)).1

/-- The strict finite test involves only low weights, the remote block
sizes, and numerical parameters. It does not count any mixed edges. -/
def test (I P : Finset ℕ) (R : ℕ → Finset ℕ) (H K D J m F p q U r : ℕ) : Prop :=
  let Q := WeightedSumsetLowerC022.binCount (2*H-1) K
  let W := ∑ a ∈ P, proxyWeight D a
  let V := ∑ a ∈ P, (proxyWeight D a)^2
  let M := proxyWeight D m
  let n := ∑ i ∈ I, (R i).card
  let Z := ∑ i ∈ I, (R i).card^2
  Q * (q * ((n + 2*K)*V + 2*(n+K)*K*M^2 + 4*K*(W*F)) +
       16*K*D^2*(p*(J+1) + (q*U-p)*(r-1))) < q * (W^2 * Z)

/-- Profile criterion with a cumulative upper bound. Both pointwise and
forward-neighborhood bounds are derived. The conclusion counts exponents
of four via the full endpoint mass, not a multiset of occupied fibers. -/
theorem profile_horizons {b : ℕ → ℕ} (code : Consistent b)
    (I P : Finset ℕ) (R : ℕ → Finset ℕ) (B : ℕ → ℕ)
    (H K D J m s F p q U r L C : ℕ)
    (hH : 0 < H) (hHJ : H ≤ 4^J) (hm : 0 < m)
    (hP : ∀ a ∈ P, Mark b a) (hPb : ∀ a ∈ P, m ≤ a ∧ a ≤ H)
    (hR : ∀ i ∈ I, ∀ x ∈ R i, Mark b x)
    (hRb : ∀ i ∈ I, ∀ x ∈ R i, B i < x ∧ x ≤ B i + H)
    (hfar : ∀ i ∈ I, H ≤ B i)
    (hdis : ∀ i ∈ I, ∀ k ∈ I, ∀ x ∈ R i, x ∈ R k → i = k)
    (hprefix : ∀ j ≤ J, L * (P.filter fun a => a ≤ 4^j).card ≤ C * 2^j)
    (hL : 0 < L) (hF : 2*(s+1)*C*D ≤ L*F)
    (hmean : ∀ j ≤ J, endpointMass b (4^j) ≤ U * 4^j)
    (hp : p ≤ q * U)
    (htest : test I P R H K D J m F p q U r) :
    r ≤ (fullGood b J p q).card := by
  have hlow (a : ℕ) (ha : a ∈ P) : 1 ≤ a ∧ a ≤ H :=
    ⟨Nat.le_trans hm (hPb a ha).1, (hPb a ha).2⟩
  have hcap (a : ℕ) (ha : a ∈ P) : a ≤ 4^J := (hPb a ha).2.trans hHJ
  have hf := ProxyShellBudgetC022.forward_proxy_budget P D J s L C F
    (fun a ha => ⟨(hlow a ha).1, hcap a ha⟩) hprefix hL hF
  have hbudget := separated_budget code I P R (proxyWeight D) B H K (4^s)
    (proxyWeight D m) F hH hP hlow hR hRb hfar hdis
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
  exact (SeparatedHorizonCountC022.force_good_horizons code I P R K (4^s) D J p q U r
    _ _ _ _ _ _ _ hP hcap hocc hp hbudget htest).trans
    (restricted_to_full code E J p q marks cap)

/-- The universal Sidon estimate suffices with a coarser explicit loss.
No separate cumulative density hypothesis is needed in this version. -/
theorem sidon_horizons {b : ℕ → ℕ} (code : Consistent b)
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
    (htest : test I P R H K D J m (4*(s+1)*D) p q U r) :
    r ≤ (fullGood b J p q).card := by
  apply profile_horizons code I P R B H K D J m s (4*(s+1)*D) p q U r 1 2
    hH hHJ hm hP hPb hR hRb hfar hdis _ (by decide) _ hmean hp htest
  · intro j _
    rw [one_mul]
    exact sidon_profile code P hP j
  · exact le_of_eq (by ring)

end ProfileHorizonBridgeC022

#print axioms ProfileHorizonBridgeC022.proxy_cap
#print axioms ProfileHorizonBridgeC022.sidon_profile
#print axioms ProfileHorizonBridgeC022.restricted_to_full
#print axioms ProfileHorizonBridgeC022.profile_horizons
#print axioms ProfileHorizonBridgeC022.sidon_horizons

