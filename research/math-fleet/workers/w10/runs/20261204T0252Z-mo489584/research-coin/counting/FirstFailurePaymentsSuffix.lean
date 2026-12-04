/- Append after FirstFailure, ConditionalClassification and WordSandwichSuffix. -/
namespace OMA.CoinWordCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinAnalytic489584

/-- One scaled pure coin can be appended to an original, possibly mixed,
optimal payment of pb. -/
theorem scaled_rank_step {S : Set ℕ} (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (p b a : ℕ) (ha : p*a ∈ S) :
    (R (p*(b+a))).card ≤ (R (p*b)).card+1 := by
  let T := p*a ::ₘ R (p*b)
  have hrep : IsRep S (p*(b+a)) T := by
    refine ⟨?_, ?_⟩
    · intro s hs
      rcases Multiset.mem_cons.mp hs with rfl | hm
      · exact ha
      · exact (hR _).1.1 s hm
    · change (p*a ::ₘ R (p*b)).sum = p*(b+a)
      rw [Multiset.sum_cons, (hR _).1.2, Nat.mul_add, Nat.add_comm]
  simpa only [T, Multiset.card_cons] using (hR _).2 T hrep

/-- The finite link bound bounds nonoptimal H-words in the very same
cumulative count used by the Laplace transform. -/
theorem card_nonoptimal_orderedPrefix {S : Set ℕ} (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (p X H L j : ℕ) (hj : j ≤ H)
    (hlinks : ∀ b, (R (p*b)).card < H →
      ((denomPrefix {s | p*s ∈ S} X).filter (fun a =>
        (R (p*(b+a))).card ≤ (R (p*b)).card)).card ≤ L) :
    ((orderedPrefix {s | p*s ∈ S} j X).filter (fun w =>
      (R (p*∑ i, w i)).card < j)).card ≤
      j*L*(denomPrefix {s | p*s ∈ S} X).card^(j-1) := by
  classical
  let D : Set ℕ := {s | p*s ∈ S}
  let A := denomPrefix D X
  let g := fun b : ℕ => (R (p*b)).card
  have hg : g 0 = 0 := by simpa [g] using shortest_zero_card (hR 0)
  have hstep (b a : ℕ) (ha : a ∈ A) : g (b+a) ≤ g b+1 :=
    scaled_rank_step R hR p b a (mem_denomPrefix.mp ha).1
  apply le_trans (b := ((Fintype.piFinset (fun _ : Fin j => A)).filter
    (fun w => g (∑ i, w i) < j)).card)
  · apply Finset.card_le_card
    intro w hw
    obtain ⟨hordered, hbad⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hordered).1, hbad⟩
  · exact card_nonoptimal_words A g H L j hg hj hstep hlinks

end OMA.CoinWordCount489584

#print axioms OMA.CoinWordCount489584.scaled_rank_step
#print axioms OMA.CoinWordCount489584.card_nonoptimal_orderedPrefix
