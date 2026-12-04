/- Append after NormalWordsSuffix, CriticalWordCountSuffix and ScaledWordLinksSuffix. -/
namespace OMA.CoinWordCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinAnalytic489584
open OMA.CoinNormalCount489584 OMA.CoinPermutation489584

theorem card_normal_orderedPrefix_le {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p H X : ℕ) (hp : 0 < p) :
    ((orderedPrefix {s | p*s ∈ S} H X).filter
      (fun w => (R (p*∑ i, w i)).card = H)).card ≤ H.factorial*(X+1) := by
  classical
  let F := (orderedPrefix {s | p*s ∈ S} H X).filter
    (fun w => (R (p*∑ i, w i)).card = H)
  let val := fun w : Fin H → ℕ => ∑ i, w i
  have hcap (w : Fin H → ℕ) (hw : w ∈ F) : val w ≤ X :=
    (mem_orderedPrefix.mp (Finset.mem_filter.mp hw).1).2
  have hsmall (n : ℕ) : (F.filter (fun w => val w = n)).card ≤ H.factorial := by
    let T := F.filter (fun w => val w = n)
    rcases Finset.eq_empty_or_nonempty T with hz | ⟨w,hw⟩
    · simpa only [show F.filter (fun w => val w = n) = ∅ from hz, Finset.card_empty]
        using Nat.zero_le H.factorial
    · obtain ⟨hF,hsum⟩ := Finset.mem_filter.mp hw
      have hr : (R (p*val w)).card = H := (Finset.mem_filter.mp hF).2
      rw [hsum] at hr
      apply le_trans (b := (wordFiber S p H X n).card)
      · apply Finset.card_le_card
        intro v hv
        obtain ⟨hV,hval⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hV).1,hval⟩
      · exact normal_fiber_card_le hu R hR hp hr
  calc
    F.card = ∑ n ∈ Finset.range (X+1), (F.filter (fun w => val w=n)).card :=
      (word_sum_fiber_total F val X hcap).symm
    _ ≤ ∑ _n ∈ Finset.range (X+1), H.factorial := Finset.sum_le_sum (fun n _ => hsmall n)
    _ = _ := by simp [Nat.mul_comm]

/-- Both critical growth and uniform first-failure bounds follow from the
original shortest payments and the extracted no-progression profile. -/
theorem original_word_growth {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p h l : ℕ) (hp : 0 < p) (hl : h+2 ≤ l)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < h+1) :
    ∃ (L : ℕ → ℕ) (CM CL : ℕ),
      (∀ X, (denomPrefix {s | p*s ∈ S} X).card^(h+1) ≤ CM*(X+1)) ∧
      (∀ X, (L X)^l ≤ CL*(X+1)) ∧
      ∀ X b : ℕ, (R (p*b)).card < h+1 →
        ((denomPrefix {s | p*s ∈ S} X).filter (fun s =>
          (R (p*(b+s))).card ≤ (R (p*b)).card)).card ≤ L X := by
  obtain ⟨L,CL,hL,hlinks⟩ := exists_uniform_word_links hu hpos R hR p (h+1) l hp
    (by omega) hprof
  let D := {s | p*s ∈ S}
  let g := fun b : ℕ => (R (p*b)).card
  have hg : g 0 = 0 := by simpa [g] using shortest_zero_card (hR 0)
  obtain ⟨CM,hM⟩ := linear_power_of_normal_bound D g h l CL (by omega) L hL hg
    (fun b a ha => scaled_rank_step R hR p b a ha) hlinks
    (fun n => card_normal_orderedPrefix_le hu R hR p (h+1) n hp)
  exact ⟨L,CM,CL,hM,hL,hlinks⟩

end OMA.CoinWordCount489584

#print axioms OMA.CoinWordCount489584.card_normal_orderedPrefix_le
#print axioms OMA.CoinWordCount489584.original_word_growth
