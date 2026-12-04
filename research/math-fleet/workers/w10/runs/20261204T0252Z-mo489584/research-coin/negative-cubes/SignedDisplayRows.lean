/- Integration after GridDisplaysSuffix, NormalWordsSuffix, FirstFailurePaymentsSuffix,
ScaledWordLinksSuffix, and UniformPartners. All row and partner values are original amounts. -/
namespace OMA.CoinSignedRows489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinCube489584
open OMA.CoinAnalytic489584 OMA.CoinWordCount489584 OMA.CoinNormalCount489584

noncomputable def displayPool (S : Set ℕ) (p X : ℕ) : Finset ℕ :=
  (denomPrefix {s | p*s ∈ S} X).image (p*·)

def displayOffsets (p W : ℕ) : Finset ℕ :=
  (Finset.Icc W (3*W)).image (p*·)

private theorem row_union_le {α β : Type*} [DecidableEq β] (O : Finset α)
    (F : α → Finset β) : (O.biUnion F).card ≤ ∑ b ∈ O, (F b).card := by
  classical
  induction O using Finset.induction_on with
  | empty => simp
  | @insert b O hb ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hb]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Normal signed displays map to a true optimal word fiber in each original
partner row. Shortened words are charged once for each possible denominator. -/
theorem signedDisplays_card_le_rows {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p H q X W L : ℕ) (hp : 0 < p) (hq : 0 < q) (hqH : q ≤ H) (hW : 0 < W)
    (hlinks : ∀ b, (R (p*b)).card < H →
      ((denomPrefix {s | p*s ∈ S} X).filter (fun a =>
        (R (p*(b+a))).card ≤ (R (p*b)).card)).card ≤ L) :
    (signedDisplays {s | p*s ∈ S} q X W).card ≤
      q.factorial*(∑ b ∈ displayOffsets p W, (exactNegativePartners (displayPool S p X) R q b).card)
      + q*L*(denomPrefix {s | p*s ∈ S} X).card^q := by
  classical
  let D : Set ℕ := {s | p*s ∈ S}
  let labels := denomPrefix D X
  let A := displayPool S p X
  let O := displayOffsets p W
  let P := exactNegativePartners A R q
  let row (b t : ℕ) := (wordFiber S p q X ((t-b)/p)).image (fun w => (w,t/p))
  let rows (b : ℕ) := (P b).biUnion (row b)
  let bad := (orderedPrefix D q X).filter (fun w => (R (p*∑ i, w i)).card < q)
  have unscale (s : ℕ) : (p*s)/p = s :=
    Nat.eq_of_mul_eq_mul_left hp (Nat.mul_div_cancel' (show p ∣ p*s from ⟨s,rfl⟩))
  have hrows (b : ℕ) (hb : b ∈ O) : (rows b).card ≤ (P b).card*q.factorial := by
    apply Finset.card_biUnion_le_card_mul
    intro t ht
    have h := Finset.mem_filter.mp (show t ∈ exactNegativePartners A R q b from ht)
    have hdiv : p ∣ t-b := by
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp (show t ∈ displayPool S p X from h.1)
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp (show b ∈ displayOffsets p W from hb)
      exact ⟨s-c,(Nat.mul_sub p s c).symm⟩
    have hrank : (R (p*((t-b)/p))).card = q := by
      rw [Nat.mul_div_cancel' hdiv]
      exact h.2.2
    exact Finset.card_image_le.trans (normal_fiber_card_le hu R hR hp hrank)
  have hcover : signedDisplays D q X W ⊆ (O.biUnion rows) ∪ (bad ×ˢ labels) := by
    rintro ⟨w,s⟩ he
    obtain ⟨hw,hs,hlo,hhi⟩ := mem_signedDisplays.mp he
    let z := ∑ i, w i
    have hzX : z ≤ X := by dsimp [z]; omega
    have hzs : z < s := by dsimp [z]; omega
    have hprefix : w ∈ orderedPrefix D q X := mem_orderedPrefix.mpr ⟨fun i => (hw i).1,hzX⟩
    have hrep := scaled_word_isRep (p := p) w (fun i => (hw i).1) (show (∑ i,w i) = z from rfl)
    have hrank : (R (p*z)).card ≤ q := by
      simpa using (hR (p*z)).2 _ hrep
    by_cases hg : (R (p*z)).card = q
    · apply Finset.mem_union_left
      have hzpos : 0 < z := by
        let i : Fin q := ⟨0,hq⟩
        have hpi := hpos (p*w i) (hw i).1
        have hi : 0 < w i := by
          by_contra! hzero
          have hwi : w i = 0 := by omega
          simp [hwi] at hpi
        exact hi.trans_le (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      let c := s-z
      have hc : c ∈ Finset.Icc W (3*W) := by
        apply Finset.mem_Icc.mpr
        dsimp [c,z]
        omega
      have hcO : p*c ∈ O := Finset.mem_image_of_mem _ hc
      have htA : p*s ∈ A := Finset.mem_image_of_mem _ (mem_denomPrefix.mpr hs)
      have hcsmall : c < s := by dsimp [c]; omega
      have hdiff : p*s-p*c = p*z := by
        rw [← Nat.mul_sub]
        congr 1
        dsimp [c]
        omega
      have htP : p*s ∈ P (p*c) := Finset.mem_filter.mpr ⟨htA,
        Nat.mul_lt_mul_of_pos_left hcsmall hp,by simpa only [hdiff] using hg⟩
      refine Finset.mem_biUnion.mpr ⟨p*c,hcO,Finset.mem_biUnion.mpr ⟨p*s,htP,?_⟩⟩
      apply Finset.mem_image.mpr
      refine ⟨w,Finset.mem_filter.mpr ⟨hprefix,?_⟩,?_⟩
      · simp only [hdiff,unscale,z]
      · simp only [unscale]
    · apply Finset.mem_union_right
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hprefix,by omega⟩,mem_denomPrefix.mpr hs⟩
  have hgood : (O.biUnion rows).card ≤ q.factorial*(∑ b ∈ O, (P b).card) := by
    calc
      _ ≤ ∑ b ∈ O, (rows b).card := row_union_le O rows
      _ ≤ ∑ b ∈ O, (P b).card*q.factorial := Finset.sum_le_sum hrows
      _ = _ := by rw [← Finset.sum_mul, Nat.mul_comm]
  have hbad := card_nonoptimal_orderedPrefix R hR p X H L q hqH hlinks
  have htail : (bad ×ˢ labels).card ≤ q*L*labels.card^q := by
    rw [Finset.card_product]
    calc
      _ ≤ (q*L*labels.card^(q-1))*labels.card := Nat.mul_le_mul_right _ hbad
      _ = q*L*labels.card^q := by
        rw [Nat.mul_assoc, ← pow_succ, show q-1+1=q by omega]
  exact (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hgood htail))

/-- The profile supplies both incidence bounds with the same finite budget. -/
theorem signedDisplays_and_row_cap {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p H q l X W Y : ℕ) (hp : 0 < p) (hq : 0 < q) (hqH : q < H)
    (hl : 0 < l) (hW : 0 < W) (hY : 0 < Y) (hX : p*X ≤ Y^l)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H) :
    (signedDisplays {s | p*s ∈ S} q X W).card ≤
      q.factorial*(∑ b ∈ displayOffsets p W, (exactNegativePartners (displayPool S p X) R q b).card)
      + q*(linkBudget l H Y)*(denomPrefix {s | p*s ∈ S} X).card^q ∧
    ∀ b ∈ displayOffsets p W,
      (exactNegativePartners (displayPool S p X) R q b).card ≤ linkBudget l H Y := by
  constructor
  · exact signedDisplays_card_le_rows hu hpos R hR p H q X W _ hp hq hqH.le hW
      (scaled_word_link_bound hu hpos R hR p H l X Y hp hl hY hX hprof)
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    have hcpos : 0 < c := hW.trans_le (Finset.mem_Icc.mp hc).1
    apply card_exactNegativePartners_le hu hpos R hR p H q (p*c) l (p*X) Y hqH
      (Nat.mul_pos hp hcpos) ⟨c,rfl⟩ hl hY hX hprof
    intro s hs
    obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hm,hle⟩ := mem_denomPrefix.mp hu'
    exact ⟨hm,⟨u,rfl⟩,Nat.mul_le_mul_left _ hle⟩

end OMA.CoinSignedRows489584

#print axioms OMA.CoinSignedRows489584.signedDisplays_card_le_rows
#print axioms OMA.CoinSignedRows489584.signedDisplays_and_row_cap
