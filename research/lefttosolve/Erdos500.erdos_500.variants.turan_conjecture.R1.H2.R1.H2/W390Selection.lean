import W390Representatives
import W390SparseRepair

/-! Selecting a clean pullback under a strict upper bound on mean edit cost. -/

namespace W390Selection

open W390Representatives

/-- A finite mean bound permits excluding a specified collection of failed draws. -/
theorem exists_outside_with_cost_lt {R : Type*} [Fintype R] [DecidableEq R]
    (bad : Finset R) (cost : R → ℝ) (hcost : ∀ r, 0 ≤ cost r) (t : ℝ)
    (hbudget : ∑ r, cost r <
      ((Fintype.card R : ℝ) - (bad.card : ℝ)) * t) :
    ∃ r, r ∉ bad ∧ cost r < t := by
  classical
  let good := Finset.univ \ bad
  have count : good.card + bad.card = Fintype.card R := by
    simpa only [good, Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
  have realCount : (good.card : ℝ) + (bad.card : ℝ) = Fintype.card R := by
    exact_mod_cast count
  by_contra hnone
  have hlower : ∀ r ∈ good, t ≤ cost r := by
    intro r hr
    exact le_of_not_gt (fun h => hnone ⟨r, (Finset.mem_sdiff.mp hr).2, h⟩)
  have hsum : (good.card : ℝ) * t ≤ ∑ r ∈ good, cost r := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum hlower : (∑ _r ∈ good, t) ≤ ∑ r ∈ good, cost r)
  have hfull : ∑ r ∈ good, cost r ≤ ∑ r, cost r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
      (fun r _ _ => hcost r)
  rw [← eq_sub_of_add_eq realCount] at hbudget
  exact (not_lt_of_ge (hsum.trans hfull)) hbudget

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- A representative sample succeeds if and only if its induced graph is clean. -/
theorem clean_sample_iff (c : V → I) (G : Finset (Finset V)) (r : Choice c) :
    W390Clone.CleanOn G (selected r) ↔ r ∉ badChoices c (W390Clone.violations G) := by
  constructor
  · intro h hc
    obtain ⟨S, hbad, hsub⟩ := (mem_badChoices c _ r).mp hc
    obtain ⟨hfour, hone | hall⟩ := (W390Clone.mem_violations G S).mp hbad
    · exact (h S hsub hfour).1 hone
    · exact (h S hsub hfour).2 hall
  · intro hr S hsub hfour
    have hviol : S ∉ W390Clone.violations G := fun hv =>
      hr ((mem_badChoices c _ r).mpr ⟨S, hv, hsub⟩)
    exact ⟨fun h => hviol ((W390Clone.mem_violations G S).mpr ⟨hfour, Or.inl h⟩),
      fun h => hviol ((W390Clone.mem_violations G S).mpr ⟨hfour, Or.inr h⟩)⟩

/-- The sampling criterion allows arbitrary assignment of discarded vertices to selected
representatives, provided the cost estimate accounts for that assignment. -/
theorem select_clean_pullback (c : V → I) (G : Finset (Finset V))
    (hG : G ⊆ Finset.univ.powersetCard 3)
    (map : Choice c → V → V) (hmap : ∀ r v, map r v ∈ selected r)
    (budget : ℝ)
    (hbudget : (∑ r : Choice c, (((G \ W390Clone.pull (map r) G).card : ℝ) +
      ((W390Clone.pull (map r) G \ G).card : ℝ))) <
      ((Fintype.card (Choice c) : ℝ) -
        ((badChoices c (W390Clone.violations G)).card : ℝ)) * budget) :
    ∃ H : Finset (Finset V), H ⊆ Finset.univ.powersetCard 3 ∧
      W390Structure.Clean H ∧
      ((G \ H).card : ℝ) + ((H \ G).card : ℝ) < budget := by
  classical
  let cost (r : Choice c) : ℝ := ((G \ W390Clone.pull (map r) G).card : ℝ) +
    ((W390Clone.pull (map r) G \ G).card : ℝ)
  obtain ⟨r, safe, cheap⟩ := exists_outside_with_cost_lt
    (badChoices c (W390Clone.violations G)) cost (fun _ => by dsimp [cost]; positivity)
    budget hbudget
  have clean := W390Clone.pull_clean (map r) G hG (selected r) (hmap r)
    ((clean_sample_iff c G r).mpr safe)
  have uniform := W390Clone.pull_uniform (map r) G
  exact ⟨_, uniform, (W390Clone.cleanOn_univ_iff _ uniform).mp clean, cheap⟩

/-- Conversion from an ordered triple error estimate to a fraction of unordered triples. -/
theorem ordered_error_to_edits (n edits : ℕ) (hn : 6 ≤ n) (η : ℝ) (hη : 0 ≤ η)
    (h : 6 * (edits : ℝ) ≤ (η / 2) * (n : ℝ)^3) :
    (edits : ℝ) ≤ η * (n.choose 3 : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have hchoose : (m + 4) * ((m + 5) * ((m + 6) * 1)) = 6 * (m + 6).choose 3 :=
    Nat.descFactorial_eq_factorial_mul_choose (m + 6) 3
  have hr := congrArg (fun j : ℕ => (j : ℝ)) hchoose
  push_cast at hr h ⊢
  have hb : ((m : ℝ) + 6)^3 ≤ 12 * ((m + 6).choose 3 : ℝ) := by
    nlinarith only [hr, show 0 ≤ (m : ℝ)^3 by positivity,
      show 0 ≤ (m : ℝ)^2 by positivity, show 0 ≤ (m : ℝ) by positivity]
  nlinarith only [h, mul_le_mul_of_nonneg_left hb hη]

end W390Selection
