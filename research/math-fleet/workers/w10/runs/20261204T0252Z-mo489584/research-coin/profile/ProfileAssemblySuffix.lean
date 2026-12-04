/- Append after the archived ConditionalClassification, FiniteKernel, and
PeriodProfile sources. This file uses their existing definitions unchanged. -/

namespace OMA.CoinProfileAssembly489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinFiniteKernel489584
open OMA.CoinPeriodProfile489584

private theorem many_positive_steps (P : ℕ → Prop)
    (hinf : ∀ a : ℕ, ∃ s > a, P s) (K : ℕ) :
    ∃ T : Finset ℕ, K ≤ T.card ∧ ∀ s ∈ T, 0 < s ∧ P s := by
  classical
  induction K with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ K ih =>
    obtain ⟨T, hc, hall⟩ := ih
    obtain ⟨s, hs, hP⟩ := hinf (T.sup id)
    have hnot : s ∉ T := by
      intro hm
      have hle : s ≤ T.sup id := Finset.le_sup (f := id) hm
      omega
    refine ⟨insert s T, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnot]
      omega
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | hmem
      · exact ⟨by omega, hP⟩
      · exact hall a hmem

private theorem forced_scaled_member {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p n s : ℕ) (hs : s ≤ n) (hcoin : p*s ∈ S)
    (hlt : (R (p*(n-s))).card < (R (p*n)).card) : p*s ∈ R (p*n) := by
  let T := p*s ::ₘ R (p*(n-s))
  have hT : IsRep S (p*n) T := by
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | hmem
      · exact hcoin
      · exact (hR _).1.1 a hmem
    · change (p*s ::ₘ R (p*(n-s))).sum = p*n
      rw [Multiset.sum_cons, (hR _).1.2, ← Nat.mul_add]
      congr 1
      omega
  have hcard : T.card = (R (p*n)).card := by
    have hmin := (hR (p*n)).2 T hT
    have hc : T.card = (R (p*(n-s))).card+1 := Multiset.card_cons _ _
    omega
  have hshort : IsShortest S (p*n) T :=
    ⟨hT, fun V hV => hcard.trans_le ((hR _).2 V hV)⟩
  have he := shortest_unique hu hshort (hR _)
  rw [← he]
  exact Multiset.mem_cons_self _ _

/-- The period and zero-class profile required by the counting argument,
starting from the actual unique shortest payments and the Cesàro-distance
properties. The tail alphabet need not supply its own unique shortest payments. -/
theorem zero_class_profile {S : Set ℕ} (hu : UniqueSSR S)
    (hinf : ∀ a : ℕ, ∃ s > a, s ∈ S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (K : ℕ) (hK : ∀ n, (R n).card ≤ K)
    (D : AdditiveDistance) (hrefl : ∀ n, D.dist n n = 0)
    (htail : ∀ e : ℝ, 0 < e → ∃ a : ℕ, ∀ s ∈ S, a ≤ s → D.dist 0 s < e)
    (hrare : ∀ p : ℕ, D.dist 0 p = 0 → RareFailures (fun n => (R n).card) p) :
    ∃ p H : ℕ, 0 < p ∧ (∃ a : ℕ, ∀ s ∈ S, a ≤ s → p ∣ s) ∧
      (∃ a : ℕ, ∀ n ≥ a, (R (p*n)).card ≤ H) ∧
      ∀ u d : ℕ, 0 < d → ¬∀ j : ℕ, (R (p*(u+j*d))).card < H := by
  classical
  have hc : ∀ n, Reach D S K n := by
    intro n
    exact ⟨R n, (hR n).1.1, hK n, by rw [(hR n).1.2]; exact hrefl n⟩
  obtain ⟨a, ha⟩ := eventually_coins_in_kernel D S htail ⟨K, hc⟩
  obtain ⟨s₀, hsa, hs₀⟩ := hinf a
  let C : ℕ → Prop := fun n => D.dist 0 n = 0
  have hcadd (x y : ℕ) (hx : C x) (hy : C y) : C (x+y) := by
    have hshift : D.dist x (x+y) = D.dist 0 y := by
      simpa [Nat.add_comm y x] using D.shift 0 y x
    change D.dist 0 x = 0 at hx
    change D.dist 0 y = 0 at hy
    change D.dist 0 (x+y) = 0
    have htri := D.triangle 0 x (x+y)
    linarith [D.nonneg 0 (x+y)]
  have hcsub (x y : ℕ) (hle : y ≤ x) (hx : C x) (hy : C y) : C (x-y) := by
    have hshift := D.shift 0 (x-y) y
    rw [Nat.zero_add, Nat.sub_add_cancel hle] at hshift
    change D.dist 0 x = 0 at hx
    change D.dist 0 y = 0 at hy
    change D.dist 0 (x-y) = 0
    have htri := D.triangle y 0 x
    linarith [D.nonneg 0 (x-y), D.symm y 0]
  obtain ⟨p, hp, hCp, hdiv⟩ := least_positive_kernel_period C (hrefl 0) hcadd hcsub
    ⟨s₀, by omega, ha s₀ hs₀ (by omega)⟩
  have hlarge (s : ℕ) (hs : s ∈ S) (has : a ≤ s) : p ∣ s := (hdiv s).1 (ha s hs has)
  let g := fun n : ℕ => (R (p*n)).card
  obtain ⟨H, ⟨A, hA⟩, hrec⟩ := exists_eventual_height g K (fun n => hK (p*n))
  have hmany (n : ℕ) : ∃ z > n, p*z ∈ S := by
    obtain ⟨s, hbig, hs⟩ := hinf (max a (p*n))
    obtain ⟨z, hz⟩ := hlarge s hs ((le_max_left _ _).trans (Nat.le_of_lt hbig))
    refine ⟨z, ?_, hz ▸ hs⟩
    by_contra! hzn
    have hh := Nat.mul_le_mul_left p hzn
    have hle := le_max_right a (p*n)
    omega
  obtain ⟨steps, hnum, hsteps⟩ := many_positive_steps (fun z => p*z ∈ S) hmany (K+1)
  let B := steps.sup id
  let tags := fun n : ℕ => steps.filter (fun s => p*s ∈ R (p*n))
  have hinj : Function.Injective (fun s : ℕ => p*s) := by
    intro s t heq
    exact Nat.eq_of_mul_eq_mul_left hp heq
  have htags (n : ℕ) : (tags n).card ≤ K := by
    let U := (tags n).image (fun s => p*s)
    have hsupp : U.val ≤ R (p*n) := (Multiset.le_iff_subset U.nodup).2 (by
      intro z hz
      obtain ⟨s, hs, hmul⟩ := Finset.mem_image.mp (show z ∈ U from hz)
      exact hmul ▸ (Finset.mem_filter.mp hs).2)
    have hh : U.card ≤ (R (p*n)).card := Multiset.card_le_card hsupp
    have hsize : U.card = (tags n).card := Finset.card_image_of_injective _ hinj
    exact hsize ▸ hh.trans (hK _)
  have hforce (n s : ℕ) (hs : s ∈ steps) (hle : s ≤ n) (hlt : g (n-s) < g n) : s ∈ tags n :=
    Finset.mem_filter.mpr ⟨hs, forced_scaled_member hu R hR p n s hle (hsteps s hs).2 hlt⟩
  have hpos (s : ℕ) (hs : s ∈ steps) : 0 < s ∧ s ≤ B :=
    ⟨(hsteps s hs).1, Finset.le_sup (f := id) hs⟩
  have hdesc := descent_of_omitted_coin g tags steps K H A B (by omega) htags hpos hA hforce
  have htop := syndetic_of_descent g H (A+B) B hrec hdesc
  refine ⟨p, H, hp, ⟨a, hlarge⟩, ⟨A, hA⟩, ?_⟩
  exact no_submaximal_progression (fun n => (R n).card) p H (A+B) B hp (hrare p hCp) htop

end OMA.CoinProfileAssembly489584

#print axioms OMA.CoinProfileAssembly489584.zero_class_profile
