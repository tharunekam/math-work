namespace Fleet661

/-- A shared nonzero residue and equality of norm products force the conjugate
residues to coincide; a nonzero common multiplier then cancels. -/
theorem strong_tail_collision_cancel {K : Type*} [Field K]
    (t g u v s : K) (ht : t≠0) (hg : g≠0)
    (h : t*(g*u+s)=t*(g*v+s)) : u=v := by
  have he := mul_left_cancel₀ ht h
  have hm : g*u=g*v := by linear_combination he
  exact mul_left_cancel₀ hg hm

/-- Counting attained clean profiles by their tails; distinct clean profiles
inject into the full label set. -/
theorem strong_tail_clean_palette_bound {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : Finset α) (T : Finset β) (C : Finset (α × β))
    (f : α × β → γ) (m : ℕ)
    (hsub : C ⊆ E ×ˢ T)
    (hgood : ∀ t ∈ T, m ≤ (C.filter (fun z => z.2=t)).card)
    (hinj : Set.InjOn f (C : Set (α × β))) :
    m*T.card ≤ ((E ×ˢ T).image f).card := by
  have hT : ∀ z ∈ C, z.2 ∈ T := fun z hz =>
    (Finset.mem_product.mp (hsub hz)).2
  calc
    m*T.card = ∑ _t ∈ T, m := by simp [Nat.mul_comm]
    _ ≤ ∑ t ∈ T, (C.filter (fun z => z.2=t)).card :=
      Finset.sum_le_sum hgood
    _ = C.card := (Finset.card_eq_sum_card_fiberwise
      (f := Prod.snd) (s := C) (t := T) hT).symm
    _ ≤ ((E ×ˢ T).image f).card :=
      multiblock_clean_profile_lower (E ×ˢ T) C f hsub hinj

end Fleet661
