import Mathlib

namespace OMA.CoinWordCount489584

noncomputable def alphabetWords (A : Finset ℕ) (j : ℕ) : Finset (Fin j → ℕ) :=
  Fintype.piFinset (fun _ : Fin j => A)

noncomputable def failingWords (A : Finset ℕ) (g : ℕ → ℕ) (b j : ℕ) :
    Finset (Fin j → ℕ) :=
  (alphabetWords A j).filter (fun w => g (b+∑ i, w i) < g b+j)

/-- The first position where the optimal rank fails to increase costs at most
L choices. The other coordinates remain arbitrary, including repetitions. -/
theorem card_failingWords (A : Finset ℕ) (g : ℕ → ℕ) (H L : ℕ)
    (hstep : ∀ b, ∀ a ∈ A, g (b+a) ≤ g b+1)
    (hlinks : ∀ b, g b < H → (A.filter (fun a => g (b+a) ≤ g b)).card ≤ L)
    (j b : ℕ) (hheight : g b+j ≤ H) :
    (failingWords A g b j).card ≤ j*L*A.card^(j-1) := by
  classical
  induction j generalizing b with
  | zero => simp [failingWords]
  | succ j ih =>
    let B := A.filter (fun a => g (b+a) ≤ g b)
    let G := A.filter (fun a => g b < g (b+a))
    let cons (a : ℕ) (v : Fin j → ℕ) : Fin (j+1) → ℕ := Fin.cases a v
    let F (a : ℕ) := (alphabetWords A j).image (cons a)
    let J (a : ℕ) := (failingWords A g (b+a) j).image (cons a)
    have hB : B.card ≤ L := hlinks b (by omega)
    have hG : G.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hcardW : (alphabetWords A j).card = A.card^j := by
      simp [alphabetWords]
    have hsub : failingWords A g b (j+1) ⊆ B.biUnion F ∪ G.biUnion J := by
      intro w hw
      obtain ⟨hletters, hfail⟩ := Finset.mem_filter.mp hw
      have hmem (i : Fin (j+1)) : w i ∈ A := Fintype.mem_piFinset.mp hletters i
      let v := fun i : Fin j => w i.succ
      have hv : v ∈ alphabetWords A j := Fintype.mem_piFinset.mpr (fun i => hmem i.succ)
      have hcons : cons (w 0) v = w := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      by_cases hbad : g (b+w 0) ≤ g b
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨w 0, Finset.mem_filter.mpr ⟨hmem 0,hbad⟩,
            Finset.mem_image.mpr ⟨v,hv,hcons⟩⟩)
      · have hgood : g (b+w 0) = g b+1 := by
          have := hstep b (w 0) (hmem 0)
          omega
        have htotal : b+∑ i, w i = (b+w 0)+∑ i, v i := by
          rw [Fin.sum_univ_succ]
          simp only [v, Nat.add_assoc]
        rw [htotal] at hfail
        have hvbad : v ∈ failingWords A g (b+w 0) j :=
          Finset.mem_filter.mpr ⟨hv, by omega⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨w 0, Finset.mem_filter.mpr ⟨hmem 0,by omega⟩,
            Finset.mem_image.mpr ⟨v,hvbad,hcons⟩⟩)
    have hbadCount : (B.biUnion F).card ≤ L*A.card^j :=
      (Finset.card_biUnion_le_card_mul B F _ (fun _ _ =>
        Finset.card_image_le.trans hcardW.le)).trans (Nat.mul_le_mul_right _ hB)
    have hgoodCount : (G.biUnion J).card ≤ A.card*(j*L*A.card^(j-1)) := by
      apply le_trans (Finset.card_biUnion_le_card_mul G J (j*L*A.card^(j-1)) ?_)
        (Nat.mul_le_mul_right _ hG)
      intro a ha
      obtain ⟨hmem, _⟩ := Finset.mem_filter.mp ha
      have hh := hstep b a hmem
      exact Finset.card_image_le.trans (ih (b+a) (by omega))
    calc
      _ ≤ (B.biUnion F ∪ G.biUnion J).card := Finset.card_le_card hsub
      _ ≤ (B.biUnion F).card + (G.biUnion J).card := Finset.card_union_le _ _
      _ ≤ L*A.card^j + A.card*(j*L*A.card^(j-1)) := Nat.add_le_add hbadCount hgoodCount
      _ = _ := by
        cases j with
        | zero => simp
        | succ j => simp only [Nat.succ_sub_one, pow_succ]; ring

theorem card_nonoptimal_words (A : Finset ℕ) (g : ℕ → ℕ) (H L j : ℕ)
    (hz : g 0 = 0) (hj : j ≤ H)
    (hstep : ∀ b, ∀ a ∈ A, g (b+a) ≤ g b+1)
    (hlinks : ∀ b, g b < H → (A.filter (fun a => g (b+a) ≤ g b)).card ≤ L) :
    ((Fintype.piFinset (fun _ : Fin j => A)).filter
      (fun w => g (∑ i, w i) < j)).card ≤ j*L*A.card^(j-1) := by
  simpa only [failingWords, alphabetWords, hz, Nat.zero_add] using
    card_failingWords A g H L hstep hlinks j 0 (by simpa [hz] using hj)

end OMA.CoinWordCount489584

#print axioms OMA.CoinWordCount489584.card_failingWords
#print axioms OMA.CoinWordCount489584.card_nonoptimal_words
