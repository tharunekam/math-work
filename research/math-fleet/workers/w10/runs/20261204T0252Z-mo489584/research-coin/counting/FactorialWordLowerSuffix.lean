/- Append after NormalWordsSuffix and the original amount-count estimates. -/
namespace OMA.CoinNormalCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinAnalytic489584
open OMA.CoinPermutation489584 OMA.CoinAmountCount489584

/-- All but a controlled number of totals have a pure, square-free shortest
payment of maximal eventual length. Each such total contributes exactly H!
ordered words to the same cumulative count used by the analytic argument. -/
theorem factorial_word_lower {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p q A N X : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s)
    (htail : ∀ n ≥ N, (R (p*n)).card ≤ q+1) :
    (q+1).factorial*X ≤ (orderedPrefix {s | p*s ∈ S} (q+1) X).card +
      (q+1).factorial*(N+(A+2)*(A+(denomPrefix {s | p*s ∈ S} X).card+1)^q) := by
  classical
  let V := A+(denomPrefix {s | p*s ∈ S} X).card+1
  let U := Finset.range (X+1)
  let E₀ := Finset.range N
  let E₁ := U.filter (fun n => (R (p*n)).card ≤ q)
  let E₂ := U.filter (fun n => (R (p*n)).card ≤ q+1 ∧
    ∃ s ∈ R (p*n), ¬p ∣ s)
  let E₃ := U.filter (fun n => (R (p*n)).card ≤ q+1 ∧
    ∃ s T, R (p*n) = s ::ₘ s ::ₘ T)
  let E := E₀ ∪ E₁ ∪ E₂ ∪ E₃
  let G := U \ E
  let F := orderedPrefix {s | p*s ∈ S} (q+1) X
  have h₁ : E₁.card ≤ V^q :=
    card_low_amounts p A X q hp hdiv R (fun n => (hR n).1)
  have h₂ : E₂.card ≤ A*V^q :=
    card_mixed_amounts p A X q hp hdiv R (fun n => (hR n).1)
  have h₃ : E₃.card ≤ V^q := by
    have h := card_repeated_amounts p A X (q-1) hp hdiv R (fun n => (hR n).1)
    have he : q-1+2 = q+1 := by omega
    have hf : q-1+1 = q := by omega
    simpa only [he,hf] using h
  have hE : E.card ≤ N+(A+2)*V^q := calc
    E.card ≤ (E₀ ∪ E₁ ∪ E₂).card+E₃.card := Finset.card_union_le _ _
    _ ≤ (E₀ ∪ E₁).card+E₂.card+E₃.card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (E₀.card+E₁.card)+E₂.card+E₃.card :=
      Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ ≤ (N+V^q)+A*V^q+V^q := by
      have h₀ : E₀.card = N := Finset.card_range N
      rw [h₀]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h₁ N) h₂) h₃
    _ = N+(A+2)*V^q := by ring
  have hgood (n : ℕ) (hn : n ∈ G) :
      (wordFiber S p (q+1) X n).card = (q+1).factorial := by
    obtain ⟨hnU,hnE⟩ := Finset.mem_sdiff.mp hn
    have hnX : n ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hnU)
    have hnN : N ≤ n := by
      by_contra! hlt
      apply hnE
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_range.mpr hlt)))
    have hmax := htail n hnN
    have hnotlow : ¬(R (p*n)).card ≤ q := by
      intro hc
      apply hnE
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnU,hc⟩)))
    have hcard : (R (p*n)).card = q+1 := by omega
    have hpure : ∀ a ∈ R (p*n), p ∣ a := by
      intro a ha
      by_contra hd
      apply hnE
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hnU,hmax,a,ha,hd⟩))
    have hnd : (R (p*n)).Nodup := by
      by_contra hbad
      obtain ⟨a,T,he⟩ := repeated_of_not_nodup (R (p*n)) hbad
      apply hnE
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hnU,hmax,a,T,he⟩)
    exact normal_fiber_card_eq hu R hR hp hnX hcard hnd hpure
  have htotal : (∑ n ∈ U, (wordFiber S p (q+1) X n).card) = F.card := by
    apply word_sum_fiber_total F (fun w => ∑ i, w i) X
    intro w hw
    exact (mem_orderedPrefix.mp hw).2
  have hG : (q+1).factorial*G.card ≤ F.card := calc
    _ = ∑ _n ∈ G, (q+1).factorial := by simp [Nat.mul_comm]
    _ = ∑ n ∈ G, (wordFiber S p (q+1) X n).card :=
      Finset.sum_congr rfl (fun n hn => (hgood n hn).symm)
    _ ≤ ∑ n ∈ U, (wordFiber S p (q+1) X n).card :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => Nat.zero_le _)
    _ = F.card := htotal
  have hcover : U ⊆ G ∪ E := by
    intro n hn
    by_cases he : n ∈ E
    · exact Finset.mem_union_right _ he
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hn,he⟩)
  have hcard : X+1 ≤ G.card+E.card := by
    calc
      X+1 = U.card := (Finset.card_range _).symm
      _ ≤ (G ∪ E).card := Finset.card_le_card hcover
      _ ≤ G.card+E.card := Finset.card_union_le _ _
  have hcount : X ≤ G.card+(N+(A+2)*V^q) := by omega
  calc
    (q+1).factorial*X ≤ (q+1).factorial*(G.card+(N+(A+2)*V^q)) :=
      Nat.mul_le_mul_left _ hcount
    _ = (q+1).factorial*G.card+(q+1).factorial*(N+(A+2)*V^q) := by ring
    _ ≤ F.card+(q+1).factorial*(N+(A+2)*V^q) := Nat.add_le_add_right hG _

end OMA.CoinNormalCount489584

#print axioms OMA.CoinNormalCount489584.factorial_word_lower
