import Mathlib

namespace Green69Fleet

private abbrev Hues := Fin 3 × Fin 3 × Fin 3

private abbrev Colorful (p : Hues) : Prop :=
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

private theorem palette_card : Fintype.card {p : Hues // Colorful p} = 6 := by
  decide

/-- Exactly six of the 27 assignments to three distinct vertices are rainbow.
The coloring away from the three vertices is free in both counts. -/
private theorem count_rainbow_at {V : Type*} [Fintype V] [DecidableEq V]
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    9 * ((Finset.univ : Finset (V → Fin 3)).filter fun f =>
      f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c).card =
    2 * Fintype.card (V → Fin 3) := by
  classical
  let U := {v : V // v ≠ a ∧ v ≠ b ∧ v ≠ c}
  let e : (V → Fin 3) ≃ Hues × (U → Fin 3) := {
    toFun := fun f => ((f a, f b, f c), fun v => f v.1)
    invFun := fun p v =>
      if ha : v = a then p.1.1
      else if hb : v = b then p.1.2.1
      else if hc : v = c then p.1.2.2
      else p.2 ⟨v, ha, hb, hc⟩
    left_inv := by
      intro f
      funext v
      dsimp only
      split_ifs <;> simp_all
    right_inv := by
      rintro ⟨⟨i, j, k⟩, g⟩
      apply Prod.ext
      · simp [Ne.symm hab, Ne.symm hac, Ne.symm hbc]
      · funext v
        simp [v.property.1, v.property.2.1, v.property.2.2]
  }
  let good : {f : V → Fin 3 // f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c} ≃
      {p : Hues // Colorful p} × (U → Fin 3) := {
    toFun := fun f => (⟨(e f.val).1, f.property⟩, (e f.val).2)
    invFun := fun p => ⟨e.symm (p.1.val, p.2), by
      change Colorful (e (e.symm (p.1.val, p.2))).1
      rw [e.apply_symm_apply]
      exact p.1.property⟩
    left_inv := by
      intro f
      apply Subtype.ext
      exact e.symm_apply_apply f.val
    right_inv := by
      intro p
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst (e.apply_symm_apply (p.1.val, p.2))
      · change (e (e.symm (p.1.val, p.2))).2 = p.2
        rw [e.apply_symm_apply]
  }
  have all_count := Fintype.card_congr e
  have good_count := Fintype.card_congr good
  have total : Fintype.card Hues = 27 := by decide
  rw [Fintype.card_prod, total] at all_count
  rw [Fintype.card_prod, palette_card] at good_count
  rw [← Fintype.card_subtype, good_count, all_count]
  omega

/-- Some three-coloring makes at least two ninths of a finite family of
ordered triples rainbow, counting each member of the family separately. -/
theorem exists_rainbow_coloring {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (s : Finset T) (x y z : T → V)
    (h : ∀ t ∈ s, x t ≠ y t ∧ x t ≠ z t ∧ y t ≠ z t) :
    ∃ c : V → Fin 3, 2 * s.card ≤ 9 * (s.filter fun t =>
      c (x t) ≠ c (y t) ∧ c (x t) ≠ c (z t) ∧ c (y t) ≠ c (z t)).card := by
  classical
  let rainbow (c : V → Fin 3) (t : T) : Prop :=
    c (x t) ≠ c (y t) ∧ c (x t) ≠ c (z t) ∧ c (y t) ≠ c (z t)
  change ∃ c : V → Fin 3, 2 * s.card ≤ 9 * (s.filter (rainbow c)).card
  have swap : (∑ c : V → Fin 3, (s.filter (rainbow c)).card) =
      ∑ t ∈ s, ((Finset.univ : Finset (V → Fin 3)).filter fun c => rainbow c t).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have avg : (∑ c : V → Fin 3, 9 * (s.filter (rainbow c)).card) =
       ∑ _ : V → Fin 3, 2 * s.card := by
    rw [← Finset.mul_sum, swap, Finset.mul_sum]
    calc
      _ = ∑ _ ∈ s, 2 * Fintype.card (V → Fin 3) := by
        apply Finset.sum_congr rfl
        intro t ht
        obtain ⟨hxy, hxz, hyz⟩ := h t ht
        exact count_rainbow_at (x t) (y t) (z t) hxy hxz hyz
      _ = _ := by simp [Nat.mul_comm, Nat.mul_assoc]
  by_contra! hn
  have strict : (∑ c : V → Fin 3, 9 * (s.filter (rainbow c)).card) <
      ∑ _ : V → Fin 3, 2 * s.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hn c)
  exact (Nat.ne_of_lt strict) avg

end Green69Fleet
