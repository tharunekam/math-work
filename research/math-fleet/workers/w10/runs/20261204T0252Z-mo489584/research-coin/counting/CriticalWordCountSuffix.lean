/- Append after FirstFailurePaymentsSuffix, WordSandwichSuffix and
IntegerWordGrowth. This uses only the upper normal-fiber bound. -/
namespace OMA.CoinWordCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinAnalytic489584
open OMA.CoinWordGrowth489584

theorem rank_le_word_length (g : ℕ → ℕ) (A : Finset ℕ)
    (hstep : ∀ b, ∀ a ∈ A, g (b+a) ≤ g b+1) (j : ℕ) (b : ℕ) (w : Fin j → ℕ)
    (hw : ∀ i, w i ∈ A) : g (b+∑ i, w i) ≤ g b+j := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    have hr := ih (b+w 0) (fun i => w i.succ) (fun i => hw i.succ)
    have hs := hstep b (w 0) (hw 0)
    rw [Fin.sum_univ_succ, ← Nat.add_assoc]
    omega

/-- Counting the unrestricted X-alphabet gives critical growth as soon as
the cumulative normal fibers at total cutoff H*X have their factorial cap. -/
theorem linear_power_of_normal_bound (D : Set ℕ) (g : ℕ → ℕ) (h l V : ℕ)
    (hl : h+1 ≤ l) (L : ℕ → ℕ) (hL : ∀ n, (L n)^l ≤ V*(n+1))
    (hg : g 0 = 0) (hstep : ∀ b, ∀ a ∈ D, g (b+a) ≤ g b+1)
    (hlinks : ∀ X b : ℕ, g b < h+1 →
      ((denomPrefix D X).filter (fun a => g (b+a) ≤ g b)).card ≤ L X)
    (hgood : ∀ n : ℕ, ((orderedPrefix D (h+1) n).filter (fun w =>
      g (∑ i, w i) = h+1)).card ≤ (h+1).factorial*(n+1)) :
    ∃ C : ℕ, ∀ X, (denomPrefix D X).card^(h+1) ≤ C*(X+1) := by
  classical
  let H := h+1
  apply critical_power_linear h l (H.factorial*(H+1)) V hl
    (fun n => (denomPrefix D n).card) L ?_ hL
  intro X
  let A := denomPrefix D X
  let W := alphabetWords A H
  let bad := W.filter (fun w => g (∑ i, w i) < H)
  let good := (orderedPrefix D H (H*X)).filter (fun w => g (∑ i, w i) = H)
  have hste (b a : ℕ) (ha : a ∈ A) : g (b+a) ≤ g b+1 :=
    hstep b a (mem_denomPrefix.mp ha).1
  have hbad : bad.card ≤ H*L X*A.card^h := by
    simpa only [bad,W,alphabetWords,H,Nat.succ_sub_one] using
      card_nonoptimal_words A g (h+1) (L X) (h+1) hg le_rfl hste (hlinks X)
  have hsub : W ⊆ good ∪ bad := by
    intro w hw
    have hmem (i : Fin H) : w i ∈ A := Fintype.mem_piFinset.mp hw i
    by_cases hlow : g (∑ i, w i) < H
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,hlow⟩)
    · have hr : g (∑ i, w i) ≤ H := by
        simpa only [hg,Nat.zero_add] using rank_le_word_length g A hste H 0 w hmem
      have hX : (∑ i, w i) ≤ H*X := calc
        _ ≤ ∑ _i : Fin H, X := Finset.sum_le_sum (fun i _ => (mem_denomPrefix.mp (hmem i)).2)
        _ = _ := by simp
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨mem_orderedPrefix.mpr ⟨fun i => (mem_denomPrefix.mp (hmem i)).1,hX⟩,by omega⟩)
  have hfac : good.card ≤ H.factorial*(H+1)*(X+1) := calc
    _ ≤ H.factorial*(H*X+1) := hgood _
    _ ≤ H.factorial*((H+1)*(X+1)) :=
      Nat.mul_le_mul_left _ (by ring_nf; omega)
    _ = _ := by ring
  have hsize : W.card = A.card^H := by simp [W,alphabetWords]
  calc
    _ = W.card := hsize.symm
    _ ≤ (good ∪ bad).card := Finset.card_le_card hsub
    _ ≤ good.card+bad.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add hfac hbad

end OMA.CoinWordCount489584

#print axioms OMA.CoinWordCount489584.rank_le_word_length
#print axioms OMA.CoinWordCount489584.linear_power_of_normal_bound
