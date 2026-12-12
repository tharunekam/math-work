import lemmas.WeightedMixedDegreeC022
import lemmas.WeightedSumsetLowerC022
import lemmas.WeightedSidonBridgeC022
import lemmas.EndpointGapInvolution3727
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Weighted mixed collisions for Erdos 1191(i)

Finite counting part of equations (38)--(39) in the released weighted-incidence
argument of session sess-20261209-1418-polarized-9c42, building on W96,
session 3727 and e7c4. Formalization: sess-20261210-0111-c022.
These research lemmas do not assert the open bounded-positive-means conjecture.
-/

namespace WeightedSidonCollisionC022

open Finset

abbrev Pair := ℕ × ℕ
abbrev RemotePair := Σ _ : ℕ, Pair
abbrev RemoteMark := Σ _ : ℕ, ℕ
abbrev Event := Σ _ : ℕ, Pair × Pair
abbrev MixedKey := Σ _ : Pair, ℕ
abbrev Key := (ℕ × ℕ) ⊕ ((Pair × RemoteMark) ⊕ ((Pair × ℕ) ⊕ MixedKey))

/-- Increasing pairs, each represented exactly once. -/
def incPairs (S : Finset ℕ) : Finset Pair :=
  (S ×ˢ S).filter fun p => p.1 < p.2

def shortPairs (S : Finset ℕ) (K : ℕ) : Finset Pair :=
  (incPairs S).filter fun p => p.2 - p.1 ≤ K

def remotePairs (J : Finset ℕ) (R : ℕ → Finset ℕ) : Finset RemotePair :=
  J.sigma fun j => incPairs (R j)

def gap (p : RemotePair) : ℕ := p.2.2 - p.2.1

def remoteGaps (J : Finset ℕ) (R : ℕ → Finset ℕ) : Finset ℕ :=
  (remotePairs J R).image gap

/-- Lexicographic orientation selects one representative of each unordered pair.
Zero-distance sum pairs are excluded, as required for mixed gap incidence. -/
def closeEvents (P R : Finset ℕ) (K : ℕ) : Finset (Pair × Pair) :=
  ((P ×ˢ R) ×ˢ (P ×ˢ R)).filter fun x =>
    (x.1.1 < x.2.1 ∨ x.1.1 = x.2.1 ∧ x.1.2 < x.2.2) ∧
    0 < Nat.dist (x.1.1 + x.1.2) (x.2.1 + x.2.2) ∧
    Nat.dist (x.1.1 + x.1.2) (x.2.1 + x.2.2) ≤ K

def events (J P : Finset ℕ) (R : ℕ → Finset ℕ) (K : ℕ) : Finset Event :=
  J.sigma fun j => closeEvents P (R j) K

def pairWeight (w : ℕ → ℕ) (p : Pair) : ℕ := w p.1 * w p.2

def lowShortWeight (P : Finset ℕ) (w : ℕ → ℕ) (K : ℕ) : ℕ :=
  ∑ p ∈ shortPairs P K, pairWeight w p

def mixedWeight (J P : Finset ℕ) (R : ℕ → Finset ℕ) (w : ℕ → ℕ) (K : ℕ) : ℕ :=
  ∑ p ∈ incPairs P, pairWeight w p *
    (WeightedMixedDegreeC022.neighbors (remoteGaps J R) (p.2 - p.1) K).card

def eventWeight (w : ℕ → ℕ) (e : Event) : ℕ := w e.2.1.1 * w e.2.2.1

def budgetKeys (J P : Finset ℕ) (R : ℕ → Finset ℕ) (K : ℕ) : Finset Key :=
  (P ×ˢ Icc 1 K).disjSum
    ((shortPairs P K ×ˢ J.sigma R).disjSum
      ((shortPairs P K ×ˢ Icc 1 K).disjSum
        ((incPairs P).sigma fun p =>
          WeightedMixedDegreeC022.neighbors (remoteGaps J R) (p.2 - p.1) K)))

def keyWeight (w : ℕ → ℕ) : Key → ℕ
  | .inl (a, _) => w a ^ 2
  | .inr (.inl (p, _)) => pairWeight w p
  | .inr (.inr (.inl (p, _))) => pairWeight w p
  | .inr (.inr (.inr p)) => pairWeight w p.1

/-- The four genuine collision categories. -/
def encode (e : Event) : Key :=
  let a := e.2.1.1
  let r := e.2.1.2
  let c := e.2.2.1
  let t := e.2.2.2
  if a = c then .inl (a, t - r)
  else if r = t then .inr (.inl ((a, c), ⟨e.1, r⟩))
  else if r < t then .inr (.inr (.inl ((a, c), t - r)))
  else .inr (.inr (.inr ⟨(a, c), r - t⟩))

private theorem mem_event {J P : Finset ℕ} {R : ℕ → Finset ℕ} {K j a r c t : ℕ}
    (h : (⟨j, ((a,r),(c,t))⟩ : Event) ∈ events J P R K) :
    j ∈ J ∧ a ∈ P ∧ r ∈ R j ∧ c ∈ P ∧ t ∈ R j ∧
      (a < c ∨ a = c ∧ r < t) ∧
      0 < Nat.dist (a+r) (c+t) ∧ Nat.dist (a+r) (c+t) ≤ K := by
  simpa only [events, closeEvents, mem_sigma, mem_filter, mem_product, and_assoc] using h

private theorem mem_remote {J : Finset ℕ} {R : ℕ → Finset ℕ} {j r t : ℕ}
    (hj : j ∈ J) (hr : r ∈ R j) (ht : t ∈ R j) (hrt : r < t) :
    (⟨j, (r,t)⟩ : RemotePair) ∈ remotePairs J R := by
  simp only [remotePairs, incPairs, mem_sigma, mem_filter, mem_product]
  exact ⟨hj, ⟨hr, ht⟩, hrt⟩

theorem encode_mem {J P : Finset ℕ} {R : ℕ → Finset ℕ} {K : ℕ}
    {e : Event} (he : e ∈ events J P R K) : encode e ∈ budgetKeys J P R K := by
  rcases e with ⟨j, ⟨a,r⟩, ⟨c,t⟩⟩
  obtain ⟨hj,ha,hr,hc,ht,hlex,hpos,hnear⟩ := mem_event he
  have hnear' := hnear
  simp only [Nat.dist] at hnear'
  by_cases hac : a = c
  · have hrt : r < t := by omega
    have hgap : t-r ≤ K := by omega
    simp only [encode]
    rw [if_pos hac]
    simp only [budgetKeys, inl_mem_disjSum, mem_product, mem_Icc]
    exact ⟨ha, by omega, hgap⟩
  · have hac' : a < c := by omega
    by_cases hrt : r = t
    · have hgap : c-a ≤ K := by omega
      simp only [encode]
      rw [if_neg hac, if_pos hrt]
      simp only [budgetKeys, inr_mem_disjSum,
        inl_mem_disjSum, mem_product, shortPairs, incPairs, mem_filter, mem_sigma]
      exact ⟨⟨⟨⟨ha,hc⟩,hac'⟩,hgap⟩, hj, hr⟩
    · by_cases hrlt : r < t
      · have hlow : c-a ≤ K := by omega
        have hhigh : t-r ≤ K := by omega
        simp only [encode]
        rw [if_neg hac, if_neg hrt, if_pos hrlt]
        simp only [budgetKeys,
          inr_mem_disjSum, inl_mem_disjSum, mem_product, shortPairs, incPairs,
          mem_filter, mem_Icc]
        exact ⟨⟨⟨⟨ha,hc⟩,hac'⟩,hlow⟩,by omega,hhigh⟩
      · have htr : t < r := by omega
        have hg : r-t ∈ remoteGaps J R :=
          mem_image.mpr ⟨⟨j,(t,r)⟩, mem_remote hj ht hr htr, rfl⟩
        have hdist : Nat.dist (c-a) (r-t) = Nat.dist (a+r) (c+t) := by
          simp only [Nat.dist]
          omega
        simp only [encode]
        rw [if_neg hac, if_neg hrt, if_neg hrlt]
        simp only [budgetKeys, inr_mem_disjSum,
          mem_sigma, incPairs, mem_filter, mem_product,
          WeightedMixedDegreeC022.neighbors]
        exact ⟨⟨⟨ha,hc⟩,hac'⟩,hg,by simpa [hdist] using hpos,by simpa [hdist] using hnear⟩

theorem encode_weight {J P : Finset ℕ} {R : ℕ → Finset ℕ} {K : ℕ}
    (w : ℕ → ℕ) {e : Event} (he : e ∈ events J P R K) :
    keyWeight w (encode e) = eventWeight w e := by
  rcases e with ⟨j, ⟨a,r⟩, ⟨c,t⟩⟩
  by_cases hac : a = c
  · simp [encode, hac, keyWeight, eventWeight, pow_two]
  · by_cases hrt : r = t <;> by_cases hrlt : r < t <;>
      simp [encode, hac, hrt, hrlt, keyWeight, eventWeight, pairWeight]

theorem encode_injective {J P : Finset ℕ} {R : ℕ → Finset ℕ} {K : ℕ}
    (hinj : Set.InjOn gap (↑(remotePairs J R) : Set RemotePair)) :
    Set.InjOn encode (↑(events J P R K) : Set Event) := by
  intro e he f hf hkey
  rcases e with ⟨j, ⟨a, r⟩, ⟨c, t⟩⟩
  rcases f with ⟨k, ⟨b, u⟩, ⟨d, v⟩⟩
  obtain ⟨hj, ha, hr, hc, ht, hlex, hpos, hnear⟩ := mem_event he
  obtain ⟨hk, hb, hu, hd, hv, hlex', hpos', hnear'⟩ := mem_event hf
  have hremote {j k r t u v : ℕ}
      (hj : j ∈ J) (hr : r ∈ R j) (ht : t ∈ R j) (hrt : r < t)
      (hk : k ∈ J) (hu : u ∈ R k) (hv : v ∈ R k) (huv : u < v)
      (hgap : t - r = v - u) : j = k ∧ r = u ∧ t = v := by
    have hh := hinj (mem_remote hj hr ht hrt) (mem_remote hk hu hv huv)
      (show gap ⟨j, (r, t)⟩ = gap ⟨k, (u, v)⟩ from hgap)
    have hfirst := congrArg Sigma.fst hh
    have hsecond := congrArg (fun z : RemotePair => z.2) hh
    exact ⟨hfirst, Prod.mk.inj hsecond⟩
  by_cases hac : a = c <;> by_cases hbd : b = d
  · simp only [encode, if_pos hac, if_pos hbd, Sum.inl.injEq, Prod.mk.injEq] at hkey
    rcases hkey with ⟨hab, hgap⟩
    have hrt : r < t := by omega
    have huv : u < v := by omega
    obtain ⟨hjk, hru, htv⟩ := hremote hj hr ht hrt hk hu hv huv hgap
    subst_vars
    rfl
  · simp only [encode, if_pos hac, if_neg hbd] at hkey
    split_ifs at hkey
  · simp only [encode, if_neg hac, if_pos hbd] at hkey
    split_ifs at hkey
  · by_cases hrt : r = t <;> by_cases huv : u = v
    · simp only [encode, if_neg hac, if_neg hbd, if_pos hrt, if_pos huv,
        Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hkey
      rcases hkey with ⟨⟨hab, hcd⟩, hmark⟩
      have hjk := congrArg Sigma.fst hmark
      have hru := congrArg (fun z : RemoteMark => z.2) hmark
      subst_vars
      rfl
    · simp only [encode, if_neg hac, if_neg hbd, if_pos hrt, if_neg huv] at hkey
      split_ifs at hkey <;> simp_all only [Sum.inr.injEq, Sum.inl_ne_inr]
    · simp only [encode, if_neg hac, if_neg hbd, if_neg hrt, if_pos huv] at hkey
      split_ifs at hkey <;> simp_all only [Sum.inr.injEq, Sum.inr_ne_inl]
    · by_cases hrlt : r < t <;> by_cases hult : u < v
      · simp only [encode, if_neg hac, if_neg hbd, if_neg hrt, if_neg huv,
          if_pos hrlt, if_pos hult, Sum.inr.injEq, Sum.inl.injEq,
          Prod.mk.injEq] at hkey
        rcases hkey with ⟨⟨hab, hcd⟩, hgap⟩
        obtain ⟨hjk, hru, htv⟩ := hremote hj hr ht hrlt hk hu hv hult hgap
        subst_vars
        rfl
      · simp only [encode, if_neg hac, if_neg hbd, if_neg hrt, if_neg huv,
          if_pos hrlt, if_neg hult, Sum.inr.injEq, Sum.inl_ne_inr] at hkey
      · simp only [encode, if_neg hac, if_neg hbd, if_neg hrt, if_neg huv,
          if_neg hrlt, if_pos hult, Sum.inr.injEq, Sum.inr_ne_inl] at hkey
      · simp only [encode, if_neg hac, if_neg hbd, if_neg hrt, if_neg huv,
          if_neg hrlt, if_neg hult, Sum.inr.injEq] at hkey
        have hlow := congrArg Sigma.fst hkey
        have hgap := congrArg (fun z : MixedKey => z.2) hkey
        rcases Prod.mk.inj hlow with ⟨hab, hcd⟩
        have htr : t < r := by omega
        have hvu : v < u := by omega
        obtain ⟨hjk, htv, hru⟩ := hremote hj ht hr htr hk hv hu hvu hgap
        subst_vars
        rfl

/-- Sum of the weights of the four explicit target families. -/
theorem budgetKeys_weight (J P : Finset ℕ) (R : ℕ → Finset ℕ) (w : ℕ → ℕ) (K : ℕ) :
    (∑ k ∈ budgetKeys J P R K, keyWeight w k) =
      K * (∑ a ∈ P, w a ^ 2) +
        ((∑ j ∈ J, (R j).card) + K) * lowShortWeight P w K + mixedWeight J P R w K := by
  simp [budgetKeys, keyWeight, lowShortWeight, mixedWeight,
    sum_product, sum_sigma, mul_sum, mul_add, mul_comm, add_assoc]
  exact sum_comm

/-- The exact four-category collision budget.  Unique remote labels are the
only counting premise; the Sidon bridge below derives them from consistency. -/
theorem weighted_collision_upper {J P : Finset ℕ} {R : ℕ → Finset ℕ} {K : ℕ}
    (w : ℕ → ℕ) (hinj : Set.InjOn gap (remotePairs J R : Set RemotePair)) :
    (∑ e ∈ events J P R K, eventWeight w e) ≤
      K * (∑ a ∈ P, w a ^ 2) +
        ((∑ j ∈ J, (R j).card) + K) * lowShortWeight P w K + mixedWeight J P R w K := by
  classical
  calc
    _ = ∑ e ∈ events J P R K, keyWeight w (encode e) := by
      apply sum_congr rfl
      intro e he
      exact (encode_weight w he).symm
    _ = ∑ k ∈ (events J P R K).image encode, keyWeight w k :=
      (sum_image (encode_injective hinj)).symm
    _ ≤ ∑ k ∈ budgetKeys J P R K, keyWeight w k := by
      apply sum_le_sum_of_subset
      intro k hk
      obtain ⟨e,he,rfl⟩ := mem_image.mp hk
      exact encode_mem he
    _ = _ := budgetKeys_weight J P R w K

/-- Combining Cauchy in every remote window with the four-category budget.
This addition form avoids truncated natural subtraction. -/
theorem weighted_collision_lower {J P : Finset ℕ} {R : ℕ → Finset ℕ}
    (w : ℕ → ℕ) (L : ℕ → ℕ) (M K : ℕ)
    (hwindow : ∀ j ∈ J, ∀ p ∈ P ×ˢ R j,
      L j ≤ p.1 + p.2 ∧ p.1 + p.2 < L j + M)
    (hsum : ∀ j ∈ J, ∀ p ∈ P ×ˢ R j, ∀ r ∈ P ×ˢ R j,
      p.1 + p.2 = r.1 + r.2 → p = r)
    (hinj : Set.InjOn gap (remotePairs J R : Set RemotePair)) :
    (∑ a ∈ P, w a)^2 * (∑ j ∈ J, (R j).card^2) ≤
      2 * WeightedSumsetLowerC022.binCount M K *
        (mixedWeight J P R w K + K * (∑ a ∈ P, w a^2) +
          ((∑ j ∈ J, (R j).card) + K) * lowShortWeight P w K) +
      WeightedSumsetLowerC022.binCount M K * (∑ a ∈ P, w a^2) *
        (∑ j ∈ J, (R j).card) := by
  let q := WeightedSumsetLowerC022.binCount M K
  have hs := sum_le_sum fun j hj =>
    WeightedSumsetLowerC022.weighted_product_interval P (R j) w (L j) M K
      (hwindow j hj) (hsum j hj)
  have hlow :
      (∑ a ∈ P, w a)^2 * (∑ j ∈ J, (R j).card^2) ≤
        q * (∑ a ∈ P, w a^2) * (∑ j ∈ J, (R j).card) +
        2*q*(∑ e ∈ events J P R K, eventWeight w e) := by
    calc
      _ = ∑ j ∈ J, (∑ a ∈ P, w a)^2 * (R j).card^2 := mul_sum ..
      _ ≤ ∑ j ∈ J, q * ((∑ a ∈ P, w a^2) * (R j).card +
          2 * ∑ e ∈ closeEvents P (R j) K, w e.1.1*w e.2.1) := hs
      _ = (∑ j ∈ J, q * (∑ a ∈ P, w a^2) * (R j).card) +
          ∑ j ∈ J, 2*q*(∑ e ∈ closeEvents P (R j) K, w e.1.1*w e.2.1) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← mul_sum, ← mul_sum]; simp only [events, sum_sigma, eventWeight]
  have hu := Nat.mul_le_mul_left (2*q) (weighted_collision_upper (J:=J) (P:=P) (R:=R) (K:=K) w hinj)
  calc
    _ ≤ _ := hlow
    _ ≤ q * (∑ a ∈ P, w a^2) * (∑ j ∈ J, (R j).card) +
        2*q*(K*(∑ a ∈ P, w a^2) +
          ((∑ j ∈ J, (R j).card)+K)*lowShortWeight P w K + mixedWeight J P R w K) :=
      Nat.add_le_add_left hu _
    _ = _ := by dsimp [q]; ring

/-- Equation (38) for actual marked Sidon blocks.  The low marks lie in [1,H],
remote block j lies in (B j,B j+H], and distinct blocks are disjoint. -/
theorem weighted_collision_38_add {b : ℕ → ℕ} (code : EndpointGapInvolution.Consistent b)
    (J P : Finset ℕ) (R : ℕ → Finset ℕ) (w B : ℕ → ℕ) (H K : ℕ)
    (hH : 0 < H)
    (hP : ∀ a ∈ P, EndpointGapInvolution.Mark b a)
    (hPbound : ∀ a ∈ P, 1 ≤ a ∧ a ≤ H)
    (hR : ∀ j ∈ J, ∀ r ∈ R j, EndpointGapInvolution.Mark b r)
    (hRbound : ∀ j ∈ J, ∀ r ∈ R j, B j < r ∧ r ≤ B j + H)
    (hfar : ∀ j ∈ J, H ≤ B j)
    (hdisjoint : ∀ j ∈ J, ∀ k ∈ J, ∀ x ∈ R j, x ∈ R k → j = k) :
    (∑ a ∈ P, w a)^2 * (∑ j ∈ J, (R j).card^2) ≤
      2 * WeightedSumsetLowerC022.binCount (2*H-1) K *
        (mixedWeight J P R w K + K * (∑ a ∈ P, w a^2) +
          ((∑ j ∈ J, (R j).card) + K) * lowShortWeight P w K) +
      WeightedSumsetLowerC022.binCount (2*H-1) K * (∑ a ∈ P, w a^2) *
        (∑ j ∈ J, (R j).card) := by
  apply weighted_collision_lower w (fun j => B j + 2) (2*H-1) K
  · intro j hj p hp
    obtain ⟨ha,hr⟩ := mem_product.mp hp
    have ha' := hPbound p.1 ha
    have hr' := hRbound j hj p.2 hr
    omega
  · intro j hj
    apply WeightedSidonBridgeC022.product_sum_injective code P (R j) hP (hR j hj)
    intro a ha r hr
    have ha' := (hPbound a ha).2
    have hr' := (hRbound j hj r hr).1
    have far := hfar j hj
    omega
  · change Set.InjOn (fun p : RemotePair => p.2.2 - p.2.1) _
    exact WeightedSidonBridgeC022.tagged_remote_gap_injOn code J R hR hdisjoint

/-- The original natural-weight form of (38), with natural subtraction. -/
theorem weighted_collision_38 {b : ℕ → ℕ} (code : EndpointGapInvolution.Consistent b)
    (J P : Finset ℕ) (R : ℕ → Finset ℕ) (w B : ℕ → ℕ) (H K : ℕ)
    (hH : 0 < H)
    (hP : ∀ a ∈ P, EndpointGapInvolution.Mark b a)
    (hPbound : ∀ a ∈ P, 1 ≤ a ∧ a ≤ H)
    (hR : ∀ j ∈ J, ∀ r ∈ R j, EndpointGapInvolution.Mark b r)
    (hRbound : ∀ j ∈ J, ∀ r ∈ R j, B j < r ∧ r ≤ B j + H)
    (hfar : ∀ j ∈ J, H ≤ B j)
    (hdisjoint : ∀ j ∈ J, ∀ k ∈ J, ∀ x ∈ R j, x ∈ R k → j = k) :
    (∑ a ∈ P, w a)^2 * (∑ j ∈ J, (R j).card^2) -
      WeightedSumsetLowerC022.binCount (2*H-1) K * (∑ a ∈ P, w a^2) *
        (∑ j ∈ J, (R j).card) ≤
      2 * WeightedSumsetLowerC022.binCount (2*H-1) K *
        (mixedWeight J P R w K + K * (∑ a ∈ P, w a^2) +
          ((∑ j ∈ J, (R j).card) + K) * lowShortWeight P w K) := by
  exact Nat.sub_le_iff_le_add.mpr
    (weighted_collision_38_add code J P R w B H K hH hP hPbound hR hRbound hfar hdisjoint)

/-- Equation (39) for the very same mixed weight used in (38). -/
theorem weighted_collision_39 (J P : Finset ℕ) (R : ℕ → Finset ℕ)
    (w : ℕ → ℕ) (K : ℕ) :
    mixedWeight J P R w K ≤
      2*K*∑ p ∈ WeightedMixedDegreeC022.active (incPairs P) (remoteGaps J R)
        (fun p => p.2-p.1) K, pairWeight w p := by
  exact WeightedMixedDegreeC022.weighted_degree_le (incPairs P) (remoteGaps J R)
    (fun p => p.2-p.1) (pairWeight w) K

/-- The label-based mixed weight is exactly the original sum over tagged remote
mark pairs when remote gaps are unique. No multiplicity is discarded. -/
theorem mixedWeight_eq_tagged_pairs {J P : Finset ℕ} {R : ℕ → Finset ℕ}
    (w : ℕ → ℕ) (K : ℕ) (hinj : Set.InjOn gap (remotePairs J R : Set RemotePair)) :
    mixedWeight J P R w K =
      ∑ p ∈ incPairs P,
        ∑ _r ∈ WeightedMixedDegreeC022.neighborIndices (remotePairs J R) gap (p.2-p.1) K,
          pairWeight w p := by
  unfold mixedWeight
  apply sum_congr rfl
  intro p _
  rw [sum_const, nsmul_eq_mul,
    WeightedMixedDegreeC022.card_neighborIndices_eq (remotePairs J R) gap hinj]
  exact Nat.mul_comm _ _

end WeightedSidonCollisionC022

#print axioms WeightedSidonCollisionC022.encode_mem
#print axioms WeightedSidonCollisionC022.encode_weight
#print axioms WeightedSidonCollisionC022.encode_injective
#print axioms WeightedSidonCollisionC022.budgetKeys_weight
#print axioms WeightedSidonCollisionC022.weighted_collision_upper
#print axioms WeightedSidonCollisionC022.weighted_collision_lower
#print axioms WeightedSidonCollisionC022.weighted_collision_38_add
#print axioms WeightedSidonCollisionC022.weighted_collision_38
#print axioms WeightedSidonCollisionC022.weighted_collision_39
#print axioms WeightedSidonCollisionC022.mixedWeight_eq_tagged_pairs
