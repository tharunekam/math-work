namespace Fleet661

/-- A single bad-profile test of bounded load on each tail has bounded total mass. -/
theorem localLoad_bad_profile_bound {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (P : Finset α) (T : Finset β) (B : Finset (α × β)) (m : ℕ)
    (hsub : B ⊆ P ×ˢ T)
    (hcap : ∀ t ∈ T, (B.filter (fun z => z.2=t)).card ≤ m) :
    B.card ≤ m*T.card := by
  have ht : ∀ z ∈ B, z.2 ∈ T := fun z hz =>
    (Finset.mem_product.mp (hsub hz)).2
  calc
    B.card = ∑ t ∈ T, (B.filter (fun z => z.2=t)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := B) (t := T) ht
    _ ≤ ∑ _t ∈ T, m := Finset.sum_le_sum hcap
    _ = m*T.card := by simp [Nat.mul_comm]

/-- Assigning each bad profile to one bad test bounds their union by the sum of loads. -/
theorem localLoad_union_budget {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (B : Finset α) (T : Finset β) (f : α → β) (m : β → ℕ)
    (hf : ∀ z ∈ B, f z ∈ T)
    (hcap : ∀ t ∈ T, (B.filter (fun z => f z=t)).card ≤ m t) :
    B.card ≤ ∑ t ∈ T, m t := by
  calc
    B.card = ∑ t ∈ T, (B.filter (fun z => f z=t)).card :=
      Finset.card_eq_sum_card_fiberwise (f := f) (s := B) (t := T) hf
    _ ≤ ∑ t ∈ T, m t := Finset.sum_le_sum hcap

/-- A bound on the bad profiles transfers to actual labels through clean injectivity. -/
theorem localLoad_clean_palette_lower {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (P : Finset α) (f : α → β) (good : α → Prop) [DecidablePred good]
    (M : ℕ) (hbad : (P.filter (fun a => ¬ good a)).card ≤ M)
    (hinj : Set.InjOn f ((P.filter good : Finset α) : Set α)) :
    P.card ≤ (P.image f).card + M := by
  have h := Finset.card_filter_add_card_filter_not (s := P) good
  have hgood := multiblock_clean_profile_lower P (P.filter good) f
    (Finset.filter_subset good P) hinj
  omega

/-- At a forced target prime, two exceptional indicators never sum to zero
unless both vanish, since the residue characteristic is odd. -/
theorem forcedDirty_indicator_sum {K : Type*} [Field K]
    (u x y : K) (hu : u ≠ 0) (h2 : (2 : K) ≠ 0)
    (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) :
    u*(x+y)=0 ↔ x=0 ∧ y=0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [hu, h2, one_add_one_eq_two]

end Fleet661
