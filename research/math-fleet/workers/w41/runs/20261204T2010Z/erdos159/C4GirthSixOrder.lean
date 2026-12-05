import C4PentagonSphereCounting

/-! An order bound for graphs of girth at least six. -/

namespace Erdos159Research

open SimpleGraph Finset

universe u
variable {V : Type u}

/-- Greedily delete the closed neighborhood of a vertex of internal degree at most D. -/
theorem independent_subset_of_hereditary_degree
    (G : SimpleGraph V) (D : ℕ) (S : Finset V)
    (hs : ∀ T : Finset V, T ⊆ S → T.Nonempty →
      ∃ v ∈ T, (neighborsInFinset G T v).card ≤ D) :
    ∃ I : Finset V, I ⊆ S ∧ G.IsIndepSet I ∧ S.card ≤ (D+1) * I.card := by
  classical
  by_cases ht : S = ∅
  · subst S
    exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  obtain ⟨v, hv, hd⟩ := hs S (fun _ h => h) (Finset.nonempty_iff_ne_empty.mpr ht)
  let B := insert v (neighborsInFinset G S v)
  let R := S \ B
  have hvB : v ∈ B := Finset.mem_insert_self _ _
  have hvR : v ∉ R := fun h => (Finset.mem_sdiff.mp h).2 hvB
  have hRS : R ⊆ S := Finset.sdiff_subset
  have hlt : R.card < S.card :=
    Finset.card_lt_card ((Finset.ssubset_iff_subset_ne).mpr
      ⟨hRS, fun e => hvR (e ▸ hv)⟩)
  have hr : ∀ T : Finset V, T ⊆ R → T.Nonempty →
      ∃ x ∈ T, (neighborsInFinset G T x).card ≤ D :=
    fun T hTR hT => hs T (hTR.trans hRS) hT
  obtain ⟨I, hIR, hi, hc⟩ := independent_subset_of_hereditary_degree G D R hr
  have hvI : v ∉ I := fun h => hvR (hIR h)
  have hanti : ∀ w ∈ I, ¬ G.Adj v w := by
    intro w hw h
    exact (Finset.mem_sdiff.mp (hIR hw)).2
      (Finset.mem_insert_of_mem ((mem_neighborsInFinset G).mpr ⟨hRS (hIR hw), h⟩))
  have hnew : G.IsIndepSet (insert v I : Finset V) := by
    intro a ha c hc' hac
    rcases Finset.mem_insert.mp ha with hav | haI
    · rcases Finset.mem_insert.mp hc' with hcv | hcI
      · exact (hac (hav.trans hcv.symm)).elim
      · rw [hav]
        exact hanti c hcI
    · rcases Finset.mem_insert.mp hc' with hcv | hcI
      · rw [hcv]
        exact fun h => hanti a haI h.symm
      · exact hi haI hcI hac
  refine ⟨insert v I, Finset.insert_subset hv (hIR.trans hRS), hnew, ?_⟩
  have hB : B.card ≤ D+1 := (Finset.card_insert_le _ _).trans (by omega)
  have hsplit : S.card ≤ R.card + B.card := Finset.card_le_card_sdiff_add_card
  rw [Finset.card_insert_of_notMem hvI, Nat.mul_succ]
  omega
termination_by S.card
decreasing_by exact hlt

/-- An upper bound on every independent subset gives a uniform order estimate. -/
theorem girth_six_finset_order_bound (G : SimpleGraph V) (S : Finset V) (a : ℕ)
    (h3 : G.CliqueFree 3) (h4 : ¬ (cycleGraph 4).IsContained G)
    (h5 : ¬ (cycleGraph 5).IsContained G)
    (hα : ∀ T : Finset V, T ⊆ S → G.IsIndepSet T → T.card ≤ a) :
    S.card ≤ a * (Nat.sqrt a + 2) := by
  obtain ⟨I, hI, hi, hc⟩ := independent_subset_of_hereditary_degree G (Nat.sqrt a+1) S
    (fun T hTS hT => exists_low_degree_of_no_three_four_five_cycles G T a hT h3 h4 h5
      (fun K hKT hind => hα K (hKT.trans hTS) hind))
  have hcard := hα I hI hi
  calc
    S.card ≤ (Nat.sqrt a + 1 + 1) * I.card := hc
    _ ≤ (Nat.sqrt a + 2) * a := Nat.mul_le_mul_left _ hcard
    _ = a * (Nat.sqrt a + 2) := Nat.mul_comm _ _

theorem square_le_nine_cube_of_sqrt_bound {m a : ℕ}
    (h : m ≤ a * (Nat.sqrt a + 2)) : m^2 ≤ 9 * a^3 := by
  by_cases az : a = 0
  · subst a
    have hm : m = 0 := by simpa using h
    simp [hm]
  have hs : Nat.sqrt a ≤ a := Nat.sqrt_le_self _
  have hs2 := Nat.sqrt_le a
  have ha1 : 1 ≤ a := by omega
  have hb : (Nat.sqrt a + 2)^2 ≤ 9*a := by nlinarith only [hs2, hs, ha1]
  calc
    m^2 ≤ (a*(Nat.sqrt a+2))^2 := Nat.pow_le_pow_left h 2
    _ = a^2*(Nat.sqrt a+2)^2 := by ring
    _ ≤ a^2*(9*a) := Nat.mul_le_mul_left _ hb
    _ = 9*a^3 := by ring

/-- A triangle-free finite graph with no four- or five-cycle has order O(α^(3/2)). -/
theorem girth_six_order_sq_le_nine_cube [Fintype V] (G : SimpleGraph V)
    (h3 : G.CliqueFree 3) (h4 : ¬ (cycleGraph 4).IsContained G)
    (h5 : ¬ (cycleGraph 5).IsContained G) :
    (Fintype.card V)^2 ≤ 9 * G.indepNum^3 := by
  classical
  obtain ⟨I, hI⟩ := SimpleGraph.maximumIndepSet_exists (G := G)
  have hcard := SimpleGraph.maximumIndepSet_card_eq_indepNum (G := G) I hI
  apply square_le_nine_cube_of_sqrt_bound
  have h := girth_six_finset_order_bound G Finset.univ G.indepNum h3 h4 h5
    (fun K _ hK => (hI.maximum K hK).trans_eq hcard)
  simpa only [Finset.card_univ] using h

end Erdos159Research
