import W390WeightedBlowup

/-! A weighted edit lower bound from a forced disagreement on a heavy triple. -/

namespace W390HeavyTransfer

open W390Representatives W390WeightedTransversals W390WeightedBlowup W390Clone

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- One sufficiently costly disagreement in every clean base graph forces
the same edit lower bound for every clean repair upstairs. -/
theorem lower_of_forced_edit (c : V → I) (hpos : ∀ i, 0 < Fintype.card (Fiber c i))
    (A : Finset (Finset I)) (hA : A ⊆ Finset.univ.powersetCard 3) (L : ℕ)
    (force : ∀ B : Finset (Finset I), B ⊆ Finset.univ.powersetCard 3 → CleanOn B Finset.univ →
      ∃ e ∈ edits A B, L ≤ weight c e)
    (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3) (hc : CleanOn G Finset.univ) :
    L ≤ (edits (pull c A) G).card := by
  apply clean_repair_lower c hpos A G hA hG hc
  intro B hB hclean
  obtain ⟨e, he, hw⟩ := force B hB hclean
  exact hw.trans (Finset.single_le_sum (f := weight c) (fun _ _ => Nat.zero_le _) he)

/-- Each heavy label contributes a factor M and each other label a factor q. -/
omit [Fintype I] [DecidableEq V] in
theorem weight_by_class (c : V → I) (heavy e : Finset I) (q M : ℕ)
    (sizes : ∀ i, Fintype.card (Fiber c i) = if i ∈ heavy then M else q) :
    weight c e = M^(e ∩ heavy).card * q^(e \ heavy).card := by
  classical
  have fh : e.filter (fun i => i ∈ heavy) = e ∩ heavy := by ext i; simp
  have fl : e.filter (fun i => i ∉ heavy) = e \ heavy := by ext i; simp
  have split := Finset.prod_filter_mul_prod_filter_not e (fun i => i ∈ heavy)
    (fun i => Fintype.card (Fiber c i))
  rw [fh, fl] at split
  have high : (∏ i ∈ e ∩ heavy, Fintype.card (Fiber c i)) = M^(e ∩ heavy).card := by
    calc
      _ = ∏ _i ∈ e ∩ heavy, M := Finset.prod_congr rfl
        (fun i hi => (sizes i).trans (if_pos (Finset.mem_inter.mp hi).2))
      _ = _ := by simp
  have low : (∏ i ∈ e \ heavy, Fintype.card (Fiber c i)) = q^(e \ heavy).card := by
    calc
      _ = ∏ _i ∈ e \ heavy, q := Finset.prod_congr rfl
        (fun i hi => (sizes i).trans (if_neg (Finset.mem_sdiff.mp hi).2))
      _ = _ := by simp
  exact split.symm.trans (congrArg₂ (· * ·) high low)

omit [Fintype I] [DecidableEq V] in
theorem one_light_two_heavy (c : V → I) (heavy e : Finset I) (q M : ℕ)
    (sizes : ∀ i, Fintype.card (Fiber c i) = if i ∈ heavy then M else q)
    (h₃ : e.card = 3) (h₂ : (e ∩ heavy).card = 2) : weight c e = q*M^2 := by
  have split := Finset.card_inter_add_card_sdiff e heavy
  have light : (e \ heavy).card = 1 := by omega
  rw [weight_by_class c heavy e q M sizes, h₂, light, pow_one, Nat.mul_comm]

omit [Fintype I] [DecidableEq V] in
theorem three_heavy (c : V → I) (heavy e : Finset I) (q M : ℕ)
    (sizes : ∀ i, Fintype.card (Fiber c i) = if i ∈ heavy then M else q)
    (h₃ : e.card = 3) (hh : (e ∩ heavy).card = 3) : weight c e = M^3 := by
  have split := Finset.card_inter_add_card_sdiff e heavy
  have light : (e \ heavy).card = 0 := by omega
  rw [weight_by_class c heavy e q M sizes, hh, light, pow_zero, mul_one]

private theorem edit_card {A B : Finset (Finset I)} (hA : A ⊆ Finset.univ.powersetCard 3)
    (hB : B ⊆ Finset.univ.powersetCard 3) {e : Finset I} (he : e ∈ edits A B) : e.card = 3 := by
  rcases Finset.mem_union.mp he with h | h
  · exact (Finset.mem_powersetCard.mp (hA (Finset.mem_sdiff.mp h).1)).2
  · exact (Finset.mem_powersetCard.mp (hB (Finset.mem_sdiff.mp h).1)).2

/-- A finite certificate forcing two or three heavy labels in some edited
triple gives qM² as an absolute edit lower bound on the blowup. -/
theorem two_heavy_lower (c : V → I) (heavy : Finset I) (q M : ℕ) (hq : 0 < q) (hqM : q ≤ M)
    (sizes : ∀ i, Fintype.card (Fiber c i) = if i ∈ heavy then M else q)
    (A : Finset (Finset I)) (hA : A ⊆ Finset.univ.powersetCard 3)
    (force : ∀ B : Finset (Finset I), B ⊆ Finset.univ.powersetCard 3 → CleanOn B Finset.univ →
      ∃ e ∈ edits A B, 2 ≤ (e ∩ heavy).card)
    (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3) (hc : CleanOn G Finset.univ) :
    q*M^2 ≤ (edits (pull c A) G).card := by
  have positive (i) : 0 < Fintype.card (Fiber c i) := by rw [sizes]; split <;> omega
  apply lower_of_forced_edit c positive A hA (q*M^2) _ G hG hc
  intro B hB clean
  obtain ⟨e, he, hh⟩ := force B hB clean
  have h₃ := edit_card hA hB he
  have parts := Finset.card_inter_add_card_sdiff e heavy
  refine ⟨e, he, ?_⟩
  rcases (show (e ∩ heavy).card = 2 ∨ (e ∩ heavy).card = 3 by omega) with two | three
  · exact (one_light_two_heavy c heavy e q M sizes h₃ two).ge
  · rw [three_heavy c heavy e q M sizes h₃ three]
    calc
      q*M^2 ≤ M*M^2 := Nat.mul_le_mul_right _ hqM
      _ = M^3 := by ring

/-- Equivalent certificate phrased using the at most one light label in the
edited triple, for a base witness that explicitly lists its light classes. -/
theorem at_most_one_light_lower (c : V → I) (light : Finset I) (q M : ℕ)
    (hq : 0 < q) (hqM : q ≤ M)
    (sizes : ∀ i, Fintype.card (Fiber c i) = if i ∈ light then q else M)
    (A : Finset (Finset I)) (hA : A ⊆ Finset.univ.powersetCard 3)
    (force : ∀ B : Finset (Finset I), B ⊆ Finset.univ.powersetCard 3 → CleanOn B Finset.univ →
      ∃ e ∈ edits A B, (e ∩ light).card ≤ 1)
    (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3) (hc : CleanOn G Finset.univ) :
    q*M^2 ≤ (edits (pull c A) G).card := by
  let heavy := Finset.univ \ light
  have heavy_sizes (i) : Fintype.card (Fiber c i) = if i ∈ heavy then M else q := by
    by_cases hi : i ∈ light <;> simp [sizes, heavy, hi]
  apply two_heavy_lower c heavy q M hq hqM heavy_sizes A hA _ G hG hc
  intro B hB clean
  obtain ⟨e, he, hl⟩ := force B hB clean
  have h₃ := edit_card hA hB he
  have split := Finset.card_inter_add_card_sdiff e light
  have eq : e ∩ heavy = e \ light := by ext i; simp [heavy]
  refine ⟨e, he, ?_⟩
  rw [eq]
  omega

end W390HeavyTransfer
