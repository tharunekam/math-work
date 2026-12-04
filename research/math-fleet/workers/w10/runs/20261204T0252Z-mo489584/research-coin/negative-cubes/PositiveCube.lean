/- Append after the canonical IsRep, UniqueSSR and CoinCube489584.Low. -/
namespace OMA.CoinCube489584

open OMA.S_mo_489584

private theorem positive_val_sum (J : Finset ℕ) : J.val.sum = ∑ a ∈ J, a := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.sum_cons, Finset.sum_insert ha, ih]

/-- At a nonnegative base of rank at least `q`, low singleton shifts generate
low shifts on every nonempty subset. The base need not itself have rank `q`. -/
theorem low_positive_cube_of_low_singletons {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ s ∈ S, 0 < s) (v q : ℕ) (hbase : ∀ T : Multiset ℕ, IsRep S v T → q ≤ T.card)
    (E : Finset ℕ) (hE : ∀ s ∈ E, s ∈ S) (hsingle : ∀ s ∈ E, Low S q (v+s)) :
    ∀ J ⊆ E, J.Nonempty → Low S q (v+(∑ a ∈ J, a)) := by
  classical
  suffices h : ∀ n : ℕ, ∀ J : Finset ℕ, J.card = n → J ⊆ E → J.Nonempty →
      Low S q (v+(∑ a ∈ J, a)) by
    intro J hJ hn
    exact h J.card J rfl hJ hn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J hm hJ hn
    by_cases hone : J.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hone
      simpa using hsingle a (hJ (by simp))
    · have hJpos := Finset.card_pos.mpr hn
      have hpays (a : ℕ) (ha : a ∈ J) : ∃ T : Multiset ℕ,
          IsRep S (v+(∑ x ∈ J, x)) T ∧ T.card ≤ q+1 ∧ a ∈ T := by
        have hecard := Finset.card_erase_of_mem ha
        obtain ⟨U, hU, hc⟩ := ih (J.erase a).card (by omega) (J.erase a) rfl
          ((Finset.erase_subset _ _).trans hJ) (Finset.card_pos.mp (by omega))
        have he := Finset.sum_erase_add J (fun x : ℕ => x) ha
        refine ⟨a ::ₘ U, ⟨?_, ?_⟩, ?_, Multiset.mem_cons_self _ _⟩
        · intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hmem
          · exact hE _ (hJ ha)
          · exact hU.1 x hmem
        · rw [Multiset.sum_cons, hU.2]
          omega
        · simp only [Multiset.card_cons]
          omega
      obtain ⟨a, ha⟩ := hn
      have haPos := hp a (hE a (hJ ha))
      have herase := Finset.sum_erase_add J (fun x : ℕ => x) ha
      obtain ⟨M, hM, hmin, huniq⟩ := hu (v+(∑ x ∈ J, x)) (by omega)
      by_cases hmSmall : M.card ≤ q
      · exact ⟨M,hM,hmSmall⟩
      · obtain ⟨T, hT, hc, _⟩ := hpays a ha
        have hupper := (hmin T hT).trans hc
        have hsub : J.val ≤ M := (Multiset.le_iff_subset J.nodup).2 (by
          intro s hs
          obtain ⟨V,hV,hcard,hmem⟩ := hpays s hs
          have hle := hmin V hV
          have heq := huniq V hV (by omega)
          exact heq ▸ hmem)
        obtain ⟨V,hV⟩ := Multiset.le_iff_exists_add.mp hsub
        have htotal := hM.2
        rw [hV, Multiset.sum_add, positive_val_sum] at htotal
        have hrep : IsRep S v V := by
          constructor
          · intro x hx
            apply hM.1 x
            rw [hV]
            exact Multiset.mem_add.mpr (Or.inr hx)
          · omega
        have hlow := hbase V hrep
        rw [hV, Multiset.card_add] at hupper
        change J.card + V.card ≤ q+1 at hupper
        omega

end OMA.CoinCube489584

#check OMA.CoinCube489584.low_positive_cube_of_low_singletons
#print axioms OMA.CoinCube489584.low_positive_cube_of_low_singletons
