import W390OrderedEdits
import W390Selection
import W390PivotCount

namespace W390CleanRepair

open W390Representatives

/-- A bounded-size partition with small raw table error and sufficiently many
representatives per block yields the repair required by the registered removal statement. -/
theorem repair_of_balanced_table {n : ℕ} (hn : 6 ≤ n) (η : ℝ) (hη : 0 < η)
    (G : Finset (Finset (Fin n))) (hG : G ⊆ Finset.univ.powersetCard 3)
    (hfree : ¬ G.ContainsCompleteHypergraph 3 4)
    {I : Type*} [Fintype I] [DecidableEq I] (c : Fin n → I)
    (s M : ℕ) (hs : 0 < s) (hmin : ∀ i, s ≤ Fintype.card (Fiber c i))
    (hmax : ∀ i, Fintype.card (Fiber c i) ≤ M) (table : I → I → I → ℝ)
    (hbad : 4 * ((W390.singleFour G).card : ℝ) < (s : ℝ)^4)
    (herror : 2 * originalTableError c (edgeValue G) table + 3 * (n : ℝ)^2 * (M : ℝ) <
      (η/4) * (n : ℝ)^3) :
    ∃ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 ∧
      ¬ H.ContainsCompleteHypergraph 3 4 ∧
      (∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1) ∧
      (((G \ H).card : ℝ) + ((H \ G).card : ℝ)) ≤ η * (n.choose 3 : ℝ) := by
  classical
  let R : ℝ := Fintype.card (Choice c)
  let B : ℝ := (badChoices c (W390Clone.violations G)).card
  let T : ℝ := ((η / 2) * (n : ℝ)^3) / 6
  let f := fun (r : Choice c) (x : Fin n) => value r (c x)
  let cost := fun r : Choice c => ((G \ W390Clone.pull (f r) G).card : ℝ) +
    ((W390Clone.pull (f r) G \ G).card : ℝ)
  have hpos : ∀ i, 0 < Fintype.card (Fiber c i) := fun i => hs.trans_le (hmin i)
  have rpos : 0 < R := by
    change 0 < (Fintype.card (Choice c) : ℝ)
    exact_mod_cast card_choice_pos c hpos
  have spos : (0 : ℝ) < s := by exact_mod_cast hs
  have sspos := pow_pos spos 4
  have bprob : B / R ≤ ((W390.singleFour G).card : ℝ) / (s : ℝ)^4 := by
    dsimp only [B, R]
    rw [W390Packing.violations_eq_singleFour G hG hfree]
    exact badChoices_probability_le c (W390.singleFour G)
      (fun _ h => (W390.mem_singleFour.mp h).1) s hs hmin
  have quarter : ((W390.singleFour G).card : ℝ) / (s : ℝ)^4 < 1/4 := by
    apply (div_lt_iff₀ sspos).mpr
    linarith only [hbad]
  have bsmall := (div_lt_iff₀ rpos).mp (bprob.trans_lt quarter)
  have good : R/2 ≤ R-B := by linarith only [bsmall, rpos]
  have mean : (∑ r : Choice c, cost r) / R ≤
      (2 * originalTableError c (edgeValue G) table + 3 * (n : ℝ)^2 * (M : ℝ)) / 6 := by
    simpa only [cost, f, R, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_assoc] using mean_edit_bound c hpos M hmax G hG table
  have smallmean : (∑ r : Choice c, cost r) / R < T/2 := by
    dsimp only [T]
    linarith only [mean, herror]
  have smalltotal := (div_lt_iff₀ rpos).mp smallmean
  have tnonneg : 0 ≤ T := by dsimp only [T]; positivity
  have budget : (∑ r : Choice c, cost r) < (R-B)*T := by
    calc
      _ < (T/2)*R := smalltotal
      _ = (R/2)*T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right good tnonneg
  have selected_mem (r : Choice c) (v : Fin n) : f r v ∈ selected r :=
    Finset.mem_image_of_mem (value r) (Finset.mem_univ (c v))
  obtain ⟨H, hH, clean, cheap⟩ := W390Selection.select_clean_pullback c G hG f selected_mem T budget
  refine ⟨H, hH, clean.1, clean.2, ?_⟩
  have ordered : 6 * (((G \ H).card + (H \ G).card : ℕ) : ℝ) ≤ (η/2) * (n : ℝ)^3 := by
    rw [Nat.cast_add]
    dsimp only [T] at cheap
    linarith only [cheap]
  simpa only [Nat.cast_add] using W390Selection.ordered_error_to_edits n
    ((G \ H).card + (H \ G).card) hn η hη.le ordered

end W390CleanRepair
