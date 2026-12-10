namespace Fleet661

/-- Coordinatewise one-hot sums recover the unordered pair, with multiplicities. -/
theorem clustered_oneHot_pair {α : Type*} [DecidableEq α] (a b c d : α)
    (h : ∀ x : α, (if x = a then 1 else 0 : ℕ) + (if x = b then 1 else 0) =
      (if x = c then 1 else 0) + (if x = d then 1 else 0)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hac : a = c
  · subst c
    left
    refine ⟨rfl, ?_⟩
    by_contra hbd
    have hh := h b
    simp [hbd] at hh <;> omega
  · have had : a = d := by
      by_contra hn
      have hh := h a
      simp [hac, hn] at hh <;> omega
    subst d
    right
    refine ⟨rfl, ?_⟩
    by_contra hbc
    have hh := h b
    simp [hbc] at hh <;> omega

/-- A bound on actual profile multiplicity gives an attained-label lower bound. -/
theorem clustered_profile_capacity {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (f : α → β) (M : ℕ)
    (hcap : ∀ y ∈ P.image f, (P.filter (fun x => f x = y)).card ≤ M) :
    P.card ≤ (P.image f).card * M := by
  have h := localLoad_union_budget P (P.image f) f (fun _ => M)
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩) hcap
  simpa using h

end Fleet661
