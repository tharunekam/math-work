import W390UnequalAttainment

/-! A quantitative large-ratio lower bound using the first gap and five local quartets. -/
namespace W390UnequalFallback

open W390AnchoredWitness W390WeightedBoundary W390UnequalAttainment
open W390WeightedBlowup W390UnequalWeights W390Representatives W390Clone

private theorem unchanged_mem {A : Type*} [DecidableEq A] (G H : Finset A) (t : A)
    (h : t ∉ edits G H) : t ∈ H ↔ t ∈ G := by
  constructor
  · intro ht
    by_contra hg
    exact h (Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨ht, hg⟩)))
  · intro ht
    by_contra hh
    exact h (Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨ht, hh⟩)))

private theorem inconsistent :
    ∀ a b c d : Fin 2, (a : ℕ) + b + c + d ≠ 1 →
      (a : ℕ) + 0 + 0 + 1 ≠ 1 → (b : ℕ) + 1 + 1 + 1 ≠ 4 →
      (c : ℕ) + 1 + 1 + 1 ≠ 4 → (d : ℕ) + 0 + 0 + 0 ≠ 1 → False := by decide +kernel

/-- The eleven relevant faces meeting exactly one heavy vertex all cost at least
92230920. If preserved, four separate quartets force the fifth to have one edge. -/
theorem secondary_floor (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hc : W390Structure.Clean H) : 92230920 ≤ layerCost H 1 := by
  by_contra short
  have fixed (a b c : Vertex) (one : (triple a b c ∩ heavy).card = 1)
      (large : 92230920 ≤ boundaryWeight (triple a b c)) :
      (W390FaceLaw.bit H a b c : ℕ) = (W390FaceLaw.bit witness a b c : ℕ) := by
    have absent : triple a b c ∉ edits witness H := by
      intro ht
      have mem : triple a b c ∈ layerEdits H 1 := Finset.mem_filter.mpr ⟨ht, one⟩
      exact short (large.trans (Finset.single_le_sum (f := boundaryWeight) (fun _ _ => Nat.zero_le _) mem))
    have agree : triple a b c ∈ H ↔ triple a b c ∈ witness :=
      unchanged_mem witness H _ absent
    change (if triple a b c ∈ H then (1 : Fin 2) else 0).val =
      (if triple a b c ∈ witness then (1 : Fin 2) else 0).val
    simp only [agree]
  have law : W390LinkVC.CleanLaw (W390FaceLaw.bit H) := W390FaceLaw.law_of_clean_samples
    H hH Finset.univ ((cleanOn_univ_iff H hH).2 hc) (fun i : Vertex => i) Finset.mem_univ
  have h014 : (W390FaceLaw.bit H 0 1 4 : ℕ) = 1 :=
    (fixed 0 1 4 (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  have h016 : (W390FaceLaw.bit H 0 1 6 : ℕ) = 0 :=
    (fixed 0 1 6 (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  have h024 : (W390FaceLaw.bit H 0 2 4 : ℕ) = 1 :=
    (fixed 0 2 4 (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  have h026 : (W390FaceLaw.bit H 0 2 6 : ℕ) = 0 :=
    (fixed 0 2 6 (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  have h034 : (W390FaceLaw.bit H 0 3 4 : ℕ) = 1 :=
    (fixed 0 3 4 (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  have h125 : (W390FaceLaw.bit H 1 2 5 : ℕ) = 0 :=
    (fixed 1 2 5 (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  have h126 : (W390FaceLaw.bit H 1 2 6 : ℕ) = 1 :=
    (fixed 1 2 6 (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  have h134 : (W390FaceLaw.bit H 1 3 4 : ℕ) = 1 :=
    (fixed 1 3 4 (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  have h135 : (W390FaceLaw.bit H 1 3 5 : ℕ) = 0 :=
    (fixed 1 3 5 (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  have h234 : (W390FaceLaw.bit H 2 3 4 : ℕ) = 1 :=
    (fixed 2 3 4 (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  have h235 : (W390FaceLaw.bit H 2 3 5 : ℕ) = 0 :=
    (fixed 2 3 5 (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  apply inconsistent _ _ _ _ (law 0 1 2 3).1
  · simpa only [h016, h026, h126] using (law 0 1 2 6).1
  · simpa only [h014, h034, h134] using (law 0 1 3 4).2
  · simpa only [h024, h034, h234] using (law 0 2 3 4).2
  · simpa only [h125, h135, h235] using (law 1 2 3 5).1

private theorem combine (H : Graph) (q M d b a e : ℕ) (hd : d ≤ layerCost H 0)
    (hb : b ≤ layerCost H 1) (ha : a ≤ layerCost H 2) (he : e ≤ layerCost H 3) :
    d*q^3 + b*(q^2*M) + a*(q*M^2) + e*M^3 ≤ layers H q M :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hd)
    (Nat.mul_le_mul_right _ hb)) (Nat.mul_le_mul_right _ ha)) (Nat.mul_le_mul_right _ he)

/-- The eight equality profiles and the primary gap suffice at every integral ratio M/q ≥235. -/
theorem base_lower (q M : ℕ) (scale : 235*q ≤ M) (H : Graph)
    (hH : H ⊆ Finset.univ.powersetCard 3) (hc : W390Structure.Clean H) :
    polynomial q M ≤ layers H q M := by
  have hd := inner_minimum H hH hc
  by_cases changed : ∃ t ∈ edits witness H, t ⊆ heavy
  · obtain ⟨t, ht, sub⟩ := changed
    have uniform : t ∈ (Finset.univ : Finset Vertex).powersetCard 3 := by
      rcases Finset.mem_union.mp ht with h | h
      · exact witness_uniform (Finset.mem_sdiff.mp h).1
      · exact hH (Finset.mem_sdiff.mp h).1
    have three := (Finset.mem_powersetCard.mp uniform).2
    have cap : t ∩ heavy = t := by
      ext i
      exact ⟨fun h => (Finset.mem_inter.mp h).1, fun h => Finset.mem_inter.mpr ⟨h,sub h⟩⟩
    have mem : t ∈ layerEdits H 3 := Finset.mem_filter.mpr ⟨ht, by rw [cap]; exact three⟩
    have least : ∀ s ∈ heavy.powersetCard 3, 6740280 ≤ boundaryWeight s := by decide +kernel
    have he : 6740280 ≤ layerCost H 3 := (least t (Finset.mem_powersetCard.mpr ⟨sub, three⟩)).trans
      (Finset.single_le_sum (f := boundaryWeight) (fun _ _ => Nat.zero_le _) mem)
    have order : q ≤ M := by omega
    have sq : q^2*M ≤ q*M^2 := calc
      q^2*M = (q*M)*q := by ring
      _ ≤ (q*M)*M := Nat.mul_le_mul_left _ order
      _ = q*M^2 := by ring
    have cube : 476526420*(q*M^2) ≤ 6740280*M^3 := calc
      _ ≤ (6740280*235)*(q*M^2) := Nat.mul_le_mul_right _ (by decide)
      _ = (6740280*M^2)*(235*q) := by ring
      _ ≤ (6740280*M^2)*M := Nat.mul_le_mul_left _ scale
      _ = _ := by ring
    calc
      polynomial q M ≤ 420681960*q^3 + 353551860*(q*M^2) + 122974560*(q*M^2) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 353551860 sq) _) _
      _ = 420681960*q^3 + 476526420*(q*M^2) := by ring
      _ ≤ 420681960*q^3 + 6740280*M^3 := Nat.add_le_add_left cube _
      _ = 420681960*q^3 + 0*(q^2*M) + 0*(q*M^2) + 6740280*M^3 := by ring
      _ ≤ _ := combine H q M _ _ _ _ hd (Nat.zero_le _) (Nat.zero_le _) he
  · have fixed : HeavyFixed H := by
      intro t _ sub
      have absent : t ∉ edits witness H := fun ht => changed ⟨t, ht, sub⟩
      exact unchanged_mem witness H t absent
    rcases boundary_cost_gap H hH hc fixed with ha | ha
    · change layerCost H 2 = 122974560 at ha
      have hb := secondary_minimum H hH hc fixed ha
      simpa only [polynomial, zero_mul, add_zero] using
        combine H q M 420681960 353551860 122974560 0 hd hb ha.ge (Nat.zero_le _)
    · change 124089408 ≤ layerCost H 2 at ha
      have absorb : 261320940*(q^2*M) ≤ 1114848*(q*M^2) := calc
        _ ≤ (1114848*235)*(q^2*M) := Nat.mul_le_mul_right _ (by decide)
        _ = (1114848*q*M)*(235*q) := by ring
        _ ≤ (1114848*q*M)*M := Nat.mul_le_mul_left _ scale
        _ = _ := by ring
      calc
        polynomial q M = (420681960*q^3 + 92230920*(q^2*M) + 122974560*(q*M^2))
            + 261320940*(q^2*M) := by unfold polynomial; ring
        _ ≤ _ := Nat.add_le_add_left absorb _
        _ = 420681960*q^3 + 92230920*(q^2*M) + 124089408*(q*M^2) + 0*M^3 := by ring
        _ ≤ _ := combine H q M _ _ _ _ hd (secondary_floor H hH hc) ha (Nat.zero_le _)

/-- Exact registered edit-distance minimum for every blowup with M ≥ 235q. -/
theorem optimum {V : Type*} [Fintype V] [DecidableEq V] (c : V → Vertex) (q M : ℕ)
    (hq : 0 < q) (scale : 235*q ≤ M)
    (sizes : ∀ i, Fintype.card (Fiber c i) = classSize baseSize heavy q M i) :
    IsLeast {n : ℕ | ∃ H : Finset (Finset V), H ⊆ Finset.univ.powersetCard 3 ∧
      W390Structure.Clean H ∧ n = (pull c witness \ H).card + (H \ pull c witness).card}
      (polynomial q M) :=
  optimum_of_base_lower c q M hq (by omega) sizes (base_lower q M scale)

end W390UnequalFallback
