import FleetHelpers.CyclicThree

namespace FleetHelpers.CyclicThree

variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]

noncomputable def accepted (s : C → C) : Finset (C × C × C) := by
  classical
  exact Finset.univ.filter (fun t => Valid s t.1 t.2.1 t.2.2)

private def badTuple (s : C → C) (t : C × Fin 4) : C × C × C :=
  if t.2 = 0 then (t.1,t.1,t.1) else if t.2 = 1 then (t.1,t.1,s t.1)
  else if t.2 = 2 then (t.1,s t.1,t.1) else (s t.1,t.1,t.1)

/-- The rejected ordered patterns are covered by four choices per color. -/
theorem pattern_count (s : C → C) :
    Fintype.card C ^ 3 ≤ (accepted s).card + 4 * Fintype.card C := by
  classical
  let B := (Finset.univ : Finset (C × Fin 4)).image (badTuple s)
  have cover : (Finset.univ : Finset (C × C × C)) ⊆ accepted s ∪ B := by
    rintro ⟨a,b,c⟩ _
    by_cases h : Valid s a b c
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    apply Finset.mem_union_right
    have bad := Classical.not_not.mp h
    rcases bad with h | h | h | h
    · exact Finset.mem_image.mpr ⟨(a,0),Finset.mem_univ _,by simp [badTuple,h.1,h.2]⟩
    · exact Finset.mem_image.mpr ⟨(a,1),Finset.mem_univ _,by simp [badTuple,h.1,h.2]⟩
    · exact Finset.mem_image.mpr ⟨(a,2),Finset.mem_univ _,by simp [badTuple,h.1,h.2]⟩
    · exact Finset.mem_image.mpr ⟨(b,3),Finset.mem_univ _,by simp [badTuple,h.1,h.2]⟩
  have small : B.card ≤ 4 * Fintype.card C := by
    exact Finset.card_image_le.trans (by simp [Nat.mul_comm])
  calc
    _ = (Finset.univ : Finset (C × C × C)).card := by simp [pow_succ, Nat.mul_assoc]
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left small _

private def splitColors (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (V → C) ≃ (C × C × C) × ({v : V // v ≠ a ∧ v ≠ b ∧ v ≠ c} → C) where
  toFun χ := ((χ a, χ b, χ c), fun v => χ v.1)
  invFun t v := if ha : v = a then t.1.1 else if hb : v = b then t.1.2.1
    else if hc : v = c then t.1.2.2 else t.2 ⟨v, ha, hb, hc⟩
  left_inv χ := by
    funext v
    by_cases ha : v = a <;> by_cases hb : v = b <;> by_cases hc : v = c <;> simp_all
  right_inv t := by
    rcases t with ⟨⟨A, B, C⟩, rest⟩
    apply Prod.ext
    · simp [Ne.symm hab, Ne.symm hac, Ne.symm hbc]
    · funext v
      simp [v.property.1, v.property.2.1, v.property.2.2]


omit [DecidableEq C] in
theorem colorings_containing (s : C → C) (e : Finset V) (he : e.card = 3) :
    Fintype.card C ^ 3 *
      ((Finset.univ : Finset (V → C)).filter (fun χ => e ∈ edges s χ)).card =
        (accepted s).card * Fintype.card (V → C) := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp he
  let R := {v : V // v ≠ a ∧ v ≠ b ∧ v ≠ c} → C
  let E : (V → C) ≃ (C × C × C) × R := splitColors a b c hab hac hbc
  let A := (Finset.univ : Finset (V → C)).filter
    (fun χ => ({a,b,c} : Finset V) ∈ edges s χ)
  have himage : A.map E.toEmbedding = accepted s ×ˢ (Finset.univ : Finset R) := by
    ext t
    constructor
    · intro h
      obtain ⟨χ,hχ,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (triple_mem s χ hab hac hbc).mp (Finset.mem_filter.mp hχ).2⟩,Finset.mem_univ _⟩
    · intro h
      refine Finset.mem_map.mpr ⟨E.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
        E.apply_symm_apply t⟩
      apply (triple_mem s (E.symm t) hab hac hbc).mpr
      change Valid s (E (E.symm t)).1.1 (E (E.symm t)).1.2.1 (E (E.symm t)).1.2.2
      rw [E.apply_symm_apply]
      exact (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
  have hcard : A.card = (accepted s).card * Fintype.card R := by
    simpa only [Finset.card_map,Finset.card_product,Finset.card_univ] using congrArg Finset.card himage
  have hsize : Fintype.card (V → C) = Fintype.card C ^ 3 * Fintype.card R := by
    simpa [pow_succ,Nat.mul_assoc] using Fintype.card_congr E
  change _ * A.card = _
  rw [hcard,hsize]
  ring

private theorem filter_card_sum {T : Type*} (z : Finset T) (p : T → Prop) [DecidablePred p] :
    (z.filter p).card = ∑ i ∈ z, (if p i then 1 else 0 : ℕ) :=
  (Finset.sum_boole (R := ℕ) p z).symm

/-- Double-counting all colorings produces a lower bound with the exact
number of accepted ordered color triples as its coefficient. -/
theorem averaged [Nonempty C] (s : Equiv.Perm C) (fixed : ∀ i, s i ≠ i) (n : ℕ) :
    (accepted s).card * n.choose 3 ≤
      Fintype.card C ^ 3 * Hypergraph.cliqueExtremalNumber n 3 (Fintype.card C+1) := by
  classical
  let T : Finset (Finset (Fin n)) := Finset.univ.powersetCard 3
  let X := Fin n → C
  let w := Fintype.card C ^ 3
  let ex := Hypergraph.cliqueExtremalNumber n 3 (Fintype.card C+1)
  have hrow (χ : X) : (edges s χ).card =
      ∑ e ∈ T, (if e ∈ edges s χ then 1 else 0 : ℕ) := by
    apply Finset.card_eq_sum_ite
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,uniform s χ e he⟩
  have hsum : (∑ χ : X, w * (edges s χ).card) =
      (accepted s).card * (n.choose 3) * Fintype.card X := by
    calc
      _ = ∑ χ : X, ∑ e ∈ T, w * (if e ∈ edges s χ then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro χ _
        rw [hrow,Finset.mul_sum]
      _ = ∑ e ∈ T, ∑ χ : X, w * (if e ∈ edges s χ then 1 else 0 : ℕ) := Finset.sum_comm
      _ = ∑ _e ∈ T, (accepted s).card * Fintype.card X := by
        apply Finset.sum_congr rfl
        intro e he
        rw [← Finset.mul_sum,← filter_card_sum]
        exact colorings_containing s e (Finset.mem_powersetCard.mp he).2
      _ = _ := by simp [T,Nat.mul_assoc,Nat.mul_comm]
  have hle : (∑ χ : X, w * (edges s χ).card) ≤ (w*ex) * Fintype.card X := by
    calc
      _ ≤ ∑ _χ : X, w*ex := Finset.sum_le_sum fun χ _ => Nat.mul_le_mul_left w (card_le s fixed n χ)
      _ = _ := by simp [Nat.mul_comm]
  rw [hsum] at hle
  by_contra hn
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hn) (Fintype.card_pos (α := X))).not_ge hle

end FleetHelpers.CyclicThree
