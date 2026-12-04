/- Append after LowAmountsSuffix. -/
namespace OMA.CoinAmountCount489584

open OMA.S_mo_489584 OMA.CoinAnalytic489584
open scoped Classical

theorem repeated_of_not_nodup (M : Multiset ℕ) (h : ¬M.Nodup) :
    ∃ s U, M = s ::ₘ s ::ₘ U := by
  induction M using Multiset.induction_on with
  | empty => simp at h
  | cons a U ih =>
    by_cases hm : a ∈ U
    · obtain ⟨V, he⟩ := Multiset.exists_cons_of_mem hm
      exact ⟨a,V,congrArg (fun s => a ::ₘ s) he⟩
    · have hbad : ¬U.Nodup := fun hU => h (Multiset.nodup_cons.mpr ⟨hm,hU⟩)
      obtain ⟨s,V,rfl⟩ := ih hbad
      refine ⟨s,a ::ₘ V, ?_⟩
      calc
        _ = s ::ₘ a ::ₘ s ::ₘ V := Multiset.cons_swap _ _ _
        _ = _ := congrArg (fun W => s ::ₘ W) (Multiset.cons_swap _ _ _)

/-- A repeated coin uses two slots but gives only one freely chosen label. -/
theorem card_repeated_amounts {S : Set ℕ} (p A X q : ℕ) (hp : 0 < p)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s) (R : ℕ → Multiset ℕ)
    (hR : ∀ z, IsRep S z (R z)) :
    ((Finset.range (X+1)).filter (fun n =>
      (R (p*n)).card ≤ q+2 ∧ ∃ s U, R (p*n) = s ::ₘ s ::ₘ U)).card ≤
      (A+(denomPrefix {s | p*s ∈ S} X).card+1)^(q+1) := by
  classical
  let W := paymentAlphabet S p A X
  let M := A+(denomPrefix {s | p*s ∈ S} X).card+1
  let Z := (W ×ˢ shortTotals W q).image (fun z => z.1+(z.1+z.2))
  apply le_trans (b := Z.card)
  · apply card_of_scaled_cover p hp
    intro n hn
    obtain ⟨hx,hc,s,U,he⟩ := Finset.mem_filter.mp hn
    have hX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have halph := mem_paymentAlphabet hp hdiv hX _ (hR (p*n))
    have hs : s ∈ W := halph s (he ▸ Multiset.mem_cons_self _ _)
    have hU (v : ℕ) (hv : v ∈ U) : v ∈ W := by
      apply halph v
      rw [he]
      exact Multiset.mem_cons.mpr (Or.inr (Multiset.mem_cons.mpr (Or.inr hv)))
    have hcard : U.card ≤ q := by
      rw [he, Multiset.card_cons, Multiset.card_cons] at hc
      omega
    have hsum := (hR (p*n)).2
    rw [he, Multiset.sum_cons, Multiset.sum_cons] at hsum
    exact Finset.mem_image.mpr ⟨(s,U.sum),
      Finset.mem_product.mpr ⟨hs, mem_shortTotals W U hU q hcard⟩, hsum⟩
  · have hWM : W.card+1 ≤ M := Nat.add_le_add_right (card_paymentAlphabet S p A X) 1
    calc
      _ ≤ (W ×ˢ shortTotals W q).card := Finset.card_image_le
      _ = W.card*(shortTotals W q).card := Finset.card_product _ _
      _ ≤ M*M^q := Nat.mul_le_mul (by omega)
        ((card_shortTotals W q).trans (Nat.pow_le_pow_left hWM q))
      _ = _ := by rw [pow_succ, Nat.mul_comm]

end OMA.CoinAmountCount489584

#print axioms OMA.CoinAmountCount489584.repeated_of_not_nodup
#print axioms OMA.CoinAmountCount489584.card_repeated_amounts
