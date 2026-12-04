/- Append after the assembled finite count core. -/
namespace OMA.CoinCube489584

open OMA.S_mo_489584

/-- The lower shadow at a specified protected label belongs to the counted
layer. The successor rule is needed only on the actual nonempty subfaces. -/
theorem actual_protected_shadow_mem {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsRep S n (R n) ∧
      ∀ T : Multiset ℕ, IsRep S n T → (R n).card ≤ T.card)
    (initial : Finset ℕ) (next : ℕ → Finset ℕ) (E : Finset ℕ) (b q i : ℕ)
    (hb : 0 < b) (hi : i ∈ E)
    (hdata : ∀ s ∈ E, s ∈ S ∧ b < s ∧ (R (s-b)).card = q ∧ s-b ∈ initial)
    (hallow : ∀ J ⊆ E, J.Nonempty → (R ((∑ x ∈ J, x)-b)).card ≤ q →
      ∀ s ∈ E, (R (((∑ x ∈ J, x)-b)+s)).card ≤ (R ((∑ x ∈ J, x)-b)).card →
        s ∈ next ((∑ x ∈ J, x)-b)) :
    ((∑ x ∈ E, x)-b, E.erase i) ∈ pathLayer initial next (E.card-1) := by
  classical
  have hlow := low_signed_cube_of_low_singletons hu b q hb E (fun s hs => (hdata s hs).1)
    (fun s hs => ⟨(hdata s hs).2.1.le, R _, (hR _).1, (hdata s hs).2.2.1.le⟩)
  have hcap (J : Finset ℕ) (hJ : J ⊆ E) (hn : J.Nonempty) :
      (R ((∑ a ∈ J, a)-b)).card ≤ q := by
    obtain ⟨T,hT,hc⟩ := hlow J hJ hn
    exact ((hR _).2 T hT).trans hc
  apply protected_shadow_mem_pathLayer initial next (fun J => (∑ a ∈ J, a)-b) E i hi
  · simpa using (hdata i hi).2.2.2
  · intro J hJ hiJ hn
    obtain ⟨s, hs, hcmp⟩ := exists_protected_deletion hu R hR b q i (hdata i hi).2.1.le J hiJ hn
      (fun a ha => (hdata a (hJ ha)).1) (fun a ha => hb.trans (hdata a (hJ ha)).2.1)
      (hdata i hi).2.2.1 (hcap J hJ ⟨i,hiJ⟩)
    obtain ⟨hsi, hsJ⟩ := Finset.mem_erase.mp hs
    have hi' : i ∈ J.erase s := Finset.mem_erase.mpr ⟨Ne.symm hsi, hiJ⟩
    have hsub : J.erase s ⊆ E := (Finset.erase_subset _ _).trans hJ
    have hpos := (hdata i hi).2.1
    have hsmall := Finset.sum_erase_add (J.erase s) (fun a : ℕ => a) hi'
    have he := Finset.sum_erase_add J (fun a : ℕ => a) hsJ
    have hval : (∑ a ∈ J, a)-b = ((∑ a ∈ J.erase s, a)-b)+s := by omega
    refine ⟨s,hs,?_,hval⟩
    apply hallow (J.erase s) hsub ⟨i,hi'⟩ (hcap (J.erase s) hsub ⟨i,hi'⟩) s (hJ hsJ)
    rw [← hval]
    exact hcmp

/-- The finite endpoint of the negative-offset argument. The ground labels and
all optimal ranks are genuine denominations and ranks in the original system.
`debit c` is the magnitude of the negative offset of the cube `c`. -/
theorem actual_negative_cube_count {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsRep S n (R n) ∧
      ∀ V : Multiset ℕ, IsRep S n V → (R n).card ≤ V.card)
    (initial : Finset ℕ) (next : ℕ → Finset ℕ) (L q k B T X : ℕ)
    (C : Finset (ℕ × Finset ℕ)) (debit : ℕ × Finset ℕ → ℕ)
    (hk : 1 ≤ k) (hkB : k ≤ B) (hBn : B ≤ (T+1)*(X+1))
    (hT : ∀ c ∈ C, c.1 ≤ T) (hX : ∀ c ∈ C, ∀ s ∈ c.2, s ≤ X)
    (hsize : ∀ c ∈ C, c.2.card = k) (hrich : B^k ≤ C.card)
    (hnext : ∀ y, (next y).card ≤ L)
    (hbase : ∀ c ∈ C, 0 < debit c ∧ c.1 = (∑ a ∈ c.2, a)-debit c)
    (hdata : ∀ c ∈ C, ∀ s ∈ c.2,
      s ∈ S ∧ debit c < s ∧ (R (s-debit c)).card = q ∧ s-debit c ∈ initial)
    (hallow : ∀ c ∈ C, ∀ J ⊆ c.2, J.Nonempty → (R ((∑ x ∈ J, x)-debit c)).card ≤ q →
      ∀ s ∈ c.2, (R (((∑ x ∈ J, x)-debit c)+s)).card ≤ (R ((∑ x ∈ J, x)-debit c)).card →
        s ∈ next ((∑ x ∈ J, x)-debit c)) :
    (B+1-(k-1))^(k-1) ≤ (k-1).factorial * (initial.card * L^(k-1)) := by
  let P := pathLayer initial next (k-1)
  have hw (c : ℕ × Finset ℕ) (hc : c ∈ C) (s : ℕ) (hs : s ∈ c.2) :
      ∃ w ∈ P, (Prod.fst w) = c.1 ∧ (Prod.snd w) = c.2.erase s := by
    have hmem := actual_protected_shadow_mem hu R hR initial next c.2 (debit c) q s
      (hbase c hc).1 hs (hdata c hc) (hallow c hc)
    rw [← (hbase c hc).2, hsize c hc] at hmem
    exact ⟨(c.1,c.2.erase s), hmem, rfl, rfl⟩
  have hshadow := nat_pow_le_factorial_mul_paths C P Prod.fst Prod.snd hk hkB hBn hT hX
    hsize hrich hw
  exact hshadow.trans (Nat.mul_le_mul_left _ (card_pathLayer_le initial next L hnext (k-1)))

end OMA.CoinCube489584

#check OMA.CoinCube489584.actual_protected_shadow_mem
#print axioms OMA.CoinCube489584.actual_protected_shadow_mem
#check OMA.CoinCube489584.actual_negative_cube_count
#print axioms OMA.CoinCube489584.actual_negative_cube_count
