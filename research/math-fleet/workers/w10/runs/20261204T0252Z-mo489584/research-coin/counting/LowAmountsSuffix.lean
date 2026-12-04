/- Append after ConditionalClassification and WordSandwichSuffix. -/
namespace OMA.CoinAmountCount489584

open OMA.S_mo_489584 OMA.CoinAnalytic489584
open scoped Classical

/-- Possible sums of at most q letters from A, including repetition. -/
def shortTotals (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | q+1 => ((insert 0 A) ×ˢ (shortTotals A q)).image (fun z => z.1+z.2)

theorem card_shortTotals (A : Finset ℕ) (q : ℕ) :
    (shortTotals A q).card ≤ (A.card+1)^q := by
  induction q with
  | zero => simp [shortTotals]
  | succ q ih =>
    have hins : (insert 0 A).card ≤ A.card+1 := by
      by_cases hm : 0 ∈ A <;> simp [hm]
    calc
      _ ≤ ((insert 0 A) ×ˢ shortTotals A q).card := Finset.card_image_le
      _ = (insert 0 A).card*(shortTotals A q).card := Finset.card_product _ _
      _ ≤ (A.card+1)*(A.card+1)^q := Nat.mul_le_mul hins ih
      _ = _ := by rw [pow_succ, Nat.mul_comm]

theorem mem_shortTotals (A : Finset ℕ) (M : Multiset ℕ)
    (hm : ∀ s ∈ M, s ∈ A) (q : ℕ) (hq : M.card ≤ q) : M.sum ∈ shortTotals A q := by
  have hzero (k : ℕ) : 0 ∈ shortTotals A k := by
    induction k with
    | zero => simp [shortTotals]
    | succ k ih =>
      exact Finset.mem_image.mpr ⟨(0,0),
        Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, ih⟩, rfl⟩
  induction M using Multiset.induction_on generalizing q with
  | empty => simpa using hzero q
  | cons a U ih =>
    cases q with
    | zero => simp at hq
    | succ q =>
      have ha := hm a (Multiset.mem_cons_self _ _)
      have hu (z : ℕ) (hz : z ∈ U) := hm z (Multiset.mem_cons.mpr (Or.inr hz))
      have hc : U.card ≤ q := by simpa using hq
      exact Finset.mem_image.mpr ⟨(a,U.sum),
        Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem ha, ih hu q hc⟩,
        (Multiset.sum_cons _ _).symm⟩

/-- Original-value alphabet for payments of pn, n≤X. Every exceptional
denomination occurs below A. A divided denomination is bounded by X itself. -/
noncomputable def paymentAlphabet (S : Set ℕ) (p A X : ℕ) : Finset ℕ :=
  Finset.range A ∪ (denomPrefix {s | p*s ∈ S} X).image (p*·)

theorem card_paymentAlphabet (S : Set ℕ) (p A X : ℕ) :
    (paymentAlphabet S p A X).card ≤ A + (denomPrefix {s | p*s ∈ S} X).card := by
  calc
    _ ≤ (Finset.range A).card+((denomPrefix {s | p*s ∈ S} X).image (p*·)).card :=
      Finset.card_union_le _ _
    _ ≤ _ := by
      rw [Finset.card_range]
      exact Nat.add_le_add_left (Finset.card_image_le
        (s := denomPrefix {s | p*s ∈ S} X) (f := (p*·))) A

theorem mem_paymentAlphabet {S : Set ℕ} {p A X n : ℕ} (hp : 0 < p)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s) (hn : n ≤ X) (M : Multiset ℕ) (hM : IsRep S (p*n) M)
    (s : ℕ) (hs : s ∈ M) : s ∈ paymentAlphabet S p A X := by
  by_cases ha : s < A
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr ha)
  · have hsS := hM.1 s hs
    obtain ⟨z, hz⟩ := hdiv s hsS (by omega)
    have hle : p*z ≤ p*n := by
      rw [← hz, ← hM.2]
      exact Multiset.le_sum_of_mem hs
    have hzX : z ≤ X := (Nat.le_of_mul_le_mul_left hle hp).trans hn
    have hzS : p*z ∈ S := by rw [← hz]; exact hsS
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨z, mem_denomPrefix.mpr ⟨hzS, hzX⟩, hz.symm⟩)

private theorem card_of_scaled_cover (p : ℕ) (hp : 0 < p) (Z T : Finset ℕ)
    (hcover : ∀ n ∈ Z, p*n ∈ T) : Z.card ≤ T.card := by
  have hi : Function.Injective (p*·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he
  calc
    _ = (Z.image (p*·)).card := (Finset.card_image_of_injective _ hi).symm
    _ ≤ _ := Finset.card_le_card (by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      exact hcover n hn)

/-- Cardinality of all low original ranks in the scaled interval. -/
theorem card_low_amounts {S : Set ℕ} (p A X q : ℕ) (hp : 0 < p)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s) (R : ℕ → Multiset ℕ)
    (hR : ∀ z, IsRep S z (R z)) :
    ((Finset.range (X+1)).filter (fun n => (R (p*n)).card ≤ q)).card ≤
      (A + (denomPrefix {s | p*s ∈ S} X).card + 1)^q := by
  let W := paymentAlphabet S p A X
  apply le_trans (b := (shortTotals W q).card)
  · apply card_of_scaled_cover p hp
    intro n hn
    obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hn
    have hX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    rw [← (hR (p*n)).2]
    exact mem_shortTotals W (R (p*n)) (mem_paymentAlphabet hp hdiv hX _ (hR _) ) q hc
  · exact (card_shortTotals W q).trans (Nat.pow_le_pow_left
      (Nat.add_le_add_right (card_paymentAlphabet S p A X) 1) q)

/-- One exceptional coin costs one slot. Remaining original coins may still
be mixed and may repeat. -/
theorem card_mixed_amounts {S : Set ℕ} (p A X q : ℕ) (hp : 0 < p)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s) (R : ℕ → Multiset ℕ)
    (hR : ∀ z, IsRep S z (R z)) :
    ((Finset.range (X+1)).filter (fun n =>
      (R (p*n)).card ≤ q+1 ∧ ∃ s ∈ R (p*n), ¬p ∣ s)).card ≤
      A*(A+(denomPrefix {s | p*s ∈ S} X).card+1)^q := by
  classical
  let W := paymentAlphabet S p A X
  let Z := ((Finset.range A) ×ˢ shortTotals W q).image (fun z => z.1+z.2)
  apply le_trans (b := Z.card)
  · apply card_of_scaled_cover p hp
    intro n hn
    obtain ⟨hx, hc, s, hmem, hbad⟩ := Finset.mem_filter.mp hn
    have hX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hsA : s < A := by
      by_contra! hge
      exact hbad (hdiv s ((hR _).1 s hmem) hge)
    obtain ⟨U, he⟩ := Multiset.exists_cons_of_mem hmem
    have halph := mem_paymentAlphabet hp hdiv hX _ (hR (p*n))
    have hU (v : ℕ) (hv : v ∈ U) : v ∈ W := by
      apply halph v
      rw [he]
      exact Multiset.mem_cons.mpr (Or.inr hv)
    have hcard : U.card ≤ q := by simpa [he] using hc
    have hsum := (hR (p*n)).2
    rw [he, Multiset.sum_cons] at hsum
    exact Finset.mem_image.mpr ⟨(s,U.sum), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hsA, mem_shortTotals W U hU q hcard⟩, hsum⟩
  · calc
      _ ≤ ((Finset.range A) ×ˢ shortTotals W q).card := Finset.card_image_le
      _ = A*(shortTotals W q).card := by simp
      _ ≤ _ := Nat.mul_le_mul_left A ((card_shortTotals W q).trans (Nat.pow_le_pow_left
        (Nat.add_le_add_right (card_paymentAlphabet S p A X) 1) q))

end OMA.CoinAmountCount489584

#print axioms OMA.CoinAmountCount489584.card_shortTotals
#print axioms OMA.CoinAmountCount489584.mem_shortTotals
#print axioms OMA.CoinAmountCount489584.card_low_amounts
#print axioms OMA.CoinAmountCount489584.card_mixed_amounts
