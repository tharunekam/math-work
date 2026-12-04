import Mathlib

namespace OMA.CoinCube489584

/-- The obstruction supplied by finite-cube propagation and exclusion of low
arithmetic progressions. Every chosen block is nonempty. -/
def AvoidsEqualBlocks (E : Finset ℕ) (k : ℕ) : Prop :=
  ∀ (d : ℕ) (G : Finset (Finset ℕ)),
    (∀ J ∈ G, J ⊆ E ∧ J.Nonempty ∧ (∑ a ∈ J, a) = d) →
    (∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) → G.card < k

/-- The `l`-element subsets of `E` with the indicated exact sum. -/
def sumFiber (E : Finset ℕ) (l d : ℕ) : Finset (Finset ℕ) :=
  (E.powersetCard l).filter fun J => (∑ a ∈ J, a) = d

private theorem mem_sumFiber {E J : Finset ℕ} {l d : ℕ} :
    J ∈ sumFiber E l d ↔ (J ⊆ E ∧ J.card = l) ∧ (∑ a ∈ J, a) = d := by
  simp only [sumFiber, Finset.mem_filter, Finset.mem_powersetCard]

private theorem card_union_local {α β : Type*} [DecidableEq β] (A : Finset α)
    (f : α → Finset β) (C : ℕ) (h : ∀ x ∈ A, (f x).card ≤ C) :
    (A.biUnion f).card ≤ A.card * C := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have hmain := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hnew := h a (Finset.mem_insert_self _ _)
    calc
      ((insert a A).biUnion f).card = (f a ∪ A.biUnion f).card := by rw [Finset.biUnion_insert]
      _ ≤ (f a).card + (A.biUnion f).card := Finset.card_union_le _ _
      _ ≤ (insert a A).card * C := by rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]; omega

/-- Choose a maximal disjoint collection. Its union meets every member of the
original family. The result is also valid for an empty family. -/
private theorem exists_covering_blocks (F : Finset (Finset ℕ))
    (hn : ∀ J ∈ F, J.Nonempty) :
    ∃ G ⊆ F, (∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) ∧
      ∀ J ∈ F, ∃ x ∈ G.biUnion id, x ∈ J := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, fun _ h => h, by simp, by simp⟩
  | @insert J F hJ ih =>
    obtain ⟨G, hG, hsep, hcover⟩ := ih (fun A hA => hn A (Finset.mem_insert_of_mem hA))
    by_cases hit : ∃ x ∈ G.biUnion id, x ∈ J
    · refine ⟨G, (fun A hA => Finset.mem_insert_of_mem (hG hA)), hsep, ?_⟩
      intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA
      · exact hit
      · exact hcover A hA
    · have hdis (A : Finset ℕ) (hA : A ∈ G) : Disjoint J A := by
        apply Finset.disjoint_left.mpr
        intro x hxJ hxA
        exact hit ⟨x, Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩, hxJ⟩
      refine ⟨insert J G, Finset.insert_subset_insert J hG, ?_, ?_⟩
      · intro A hA B hB hne
        rcases Finset.mem_insert.mp hA with hAJ | hAG
        · subst A
          rcases Finset.mem_insert.mp hB with hBJ | hBG
          · exact False.elim (hne hBJ.symm)
          · exact hdis B hBG
        · rcases Finset.mem_insert.mp hB with hBJ | hBG
          · subst B
            exact (hdis A hAG).symm
          · exact hsep A hAG B hBG hne
      · intro A hA
        rcases Finset.mem_insert.mp hA with hAJ | hAF
        · subst A
          obtain ⟨x, hx⟩ := hn J (Finset.mem_insert_self _ _)
          exact ⟨x, Finset.mem_biUnion.mpr ⟨J, Finset.mem_insert_self _ _, hx⟩, hx⟩
        · obtain ⟨x, hx, hxA⟩ := hcover A hAF
          obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
          exact ⟨x, Finset.mem_biUnion.mpr ⟨B, Finset.mem_insert_of_mem hB, hxB⟩, hxA⟩

/-- No `k` disjoint nonempty equal-sum blocks gives a uniform bound for the
multiplicity of any fixed `l`-subset sum. -/
theorem sumFiber_card_le (E : Finset ℕ) (k : ℕ) (havoid : AvoidsEqualBlocks E k) :
    ∀ l d, (sumFiber E l d).card ≤ l.factorial * (k-1)^l := by
  classical
  intro l
  induction l with
  | zero =>
    intro d
    have hsub : sumFiber E 0 d ⊆ {∅} := by
      intro J hJ
      have hempty := Finset.card_eq_zero.mp (mem_sumFiber.mp hJ).1.2
      simp [hempty]
    simpa using Finset.card_le_card hsub
  | succ l ih =>
    intro d
    let F := sumFiber E (l+1) d
    have hdata (J : Finset ℕ) (hJ : J ∈ F) := mem_sumFiber.mp hJ
    have hn (J : Finset ℕ) (hJ : J ∈ F) : J.Nonempty := Finset.card_pos.mp (by
      rw [(hdata J hJ).1.2]; omega)
    obtain ⟨G, hG, hsep, hcover⟩ := exists_covering_blocks F hn
    have hGcard := havoid d G (fun J hJ =>
      ⟨(hdata J (hG hJ)).1.1, hn J (hG hJ), (hdata J (hG hJ)).2⟩) hsep
    have hGle : G.card ≤ k-1 := by omega
    let U := G.biUnion id
    have hUcard : U.card ≤ (k-1)*(l+1) := (card_union_local G id (l+1)
      (fun J hJ => (hdata J (hG hJ)).1.2.le)).trans (Nat.mul_le_mul_right _ hGle)
    let lifted := fun a : ℕ => (sumFiber E l (d-a)).image (fun T => insert a T)
    have hsub : F ⊆ U.biUnion lifted := by
      intro J hJ
      obtain ⟨a, haU, ha⟩ := hcover J hJ
      apply Finset.mem_biUnion.mpr
      refine ⟨a, haU, Finset.mem_image.mpr ⟨J.erase a, ?_, Finset.insert_erase ha⟩⟩
      have hcard := Finset.card_erase_of_mem ha
      obtain ⟨⟨hJE, hJcard⟩, hsum⟩ := hdata J hJ
      have he := Finset.sum_erase_add J (fun x : ℕ => x) ha
      exact mem_sumFiber.mpr ⟨⟨(Finset.erase_subset _ _).trans hJE, by omega⟩, by omega⟩
    have hlift (a : ℕ) : (lifted a).card ≤ l.factorial * (k-1)^l :=
      Finset.card_image_le.trans (ih (d-a))
    calc
      (sumFiber E (l+1) d).card ≤ (U.biUnion lifted).card := Finset.card_le_card hsub
      _ ≤ U.card * (l.factorial * (k-1)^l) := card_union_local U lifted _ (fun a _ => hlift a)
      _ ≤ ((k-1)*(l+1)) * (l.factorial * (k-1)^l) := Nat.mul_le_mul_right _ hUcard
      _ = (l+1).factorial * (k-1)^(l+1) := by rw [Nat.factorial_succ, pow_succ]; ring

/-- Integer-power form of the uniform bad-partner bound. The exponent `l` is
arbitrary; the constant depends only on `l` and the forbidden multiplicity. -/
theorem pow_card_sub_le_of_avoids_eq_blocks (E : Finset ℕ) (k l X : ℕ)
    (havoid : AvoidsEqualBlocks E k) (hX : ∀ a ∈ E, a ≤ X) :
    (E.card+1-l)^l ≤ l.factorial * ((l*X+1) * (l.factorial * (k-1)^l)) := by
  classical
  have hsub : E.powersetCard l ⊆ (Finset.range (l*X+1)).biUnion (sumFiber E l) := by
    intro J hJ
    obtain ⟨hJE, hc⟩ := Finset.mem_powersetCard.mp hJ
    have hsum : (∑ a ∈ J, a) ≤ l*X := by
      calc
        (∑ a ∈ J, a) ≤ ∑ _a ∈ J, X := Finset.sum_le_sum (fun a ha => hX a (hJE ha))
        _ = l*X := by simp [hc]
    exact Finset.mem_biUnion.mpr ⟨∑ a ∈ J, a, Finset.mem_range.mpr (by omega),
      mem_sumFiber.mpr ⟨⟨hJE, hc⟩, rfl⟩⟩
  have hcard := (Finset.card_le_card hsub).trans (card_union_local _ _ _
    (fun d _ => sumFiber_card_le E k havoid l d))
  rw [Finset.card_powersetCard, Finset.card_range] at hcard
  calc
    (E.card+1-l)^l ≤ E.card.descFactorial l := Nat.pow_sub_le_descFactorial E.card l
    _ = l.factorial * E.card.choose l := Nat.descFactorial_eq_factorial_mul_choose E.card l
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

end OMA.CoinCube489584

#check OMA.CoinCube489584.sumFiber_card_le
#print axioms OMA.CoinCube489584.sumFiber_card_le
#check OMA.CoinCube489584.pow_card_sub_le_of_avoids_eq_blocks
#print axioms OMA.CoinCube489584.pow_card_sub_le_of_avoids_eq_blocks
