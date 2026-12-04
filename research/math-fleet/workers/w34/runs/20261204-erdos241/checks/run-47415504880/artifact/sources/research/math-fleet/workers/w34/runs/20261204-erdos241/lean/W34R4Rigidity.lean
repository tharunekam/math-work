import W34R4Interval

namespace W34R4Rigidity

open W34Signed W34R4Interval

theorem eq_of_card_one
    {ι : Type*} {s : Finset ι} (hs : s.card = 1)
    {p q : ι} (hp : p ∈ s) (hq : q ∈ s) : p = q := by
  obtain ⟨z, hz, hunique⟩ := Finset.card_eq_one_iff_existsUnique.mp hs
  exact (hunique p hp).trans (hunique q hq).symm

theorem alpha_one_neg_diag
    {A : Finset ℕ} {t : ℤ} {a b c d : ℕ}
    (hquad : ((a, b), (c, d)) ∈ quadFiber A t)
    (hone : alpha A t a = 1) :
    c = d := by
  have heq : ((a, b), (c, d)) = swapNeg ((a, b), (c, d)) :=
    eq_of_card_one
      (s := (quadFiber A t).filter (fun p : Quad => p.1.1 = a))
      hone
      (Finset.mem_filter.mpr ⟨hquad, rfl⟩)
      (Finset.mem_filter.mpr ⟨swapNeg_mem hquad, rfl⟩)
  exact congrArg (fun p : Quad => p.2.1) heq

theorem beta_one_pos_diag
    {A : Finset ℕ} {t : ℤ} {a b c d : ℕ}
    (hquad : ((a, b), (c, d)) ∈ quadFiber A t)
    (hone : beta A t c = 1) :
    a = b := by
  have heq : ((a, b), (c, d)) = swapPos ((a, b), (c, d)) :=
    eq_of_card_one
      (s := (quadFiber A t).filter (fun p : Quad => p.2.1 = c))
      hone
      (Finset.mem_filter.mpr ⟨hquad, rfl⟩)
      (Finset.mem_filter.mpr ⟨swapPos_mem hquad, rfl⟩)
  exact congrArg (fun p : Quad => p.1.1) heq

/-- Equal negative entries make the first-coordinate fiber a singleton. -/
theorem alpha_one_of_neg_diag
    {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A)
    {a b c : ℕ} (hquad : ((a, b), (c, c)) ∈ quadFiber A t) :
    alpha A t a = 1 := by
  rcases mem_quadFiber.mp hquad with ⟨ha, hb, hc, _, hval⟩
  dsimp only at hval
  have hout := W34SignedFiber.sub_not_mem_cast_of_not_mem_difference ha ht
  have hanchor :
      ((c, c), b) ∈ W34SignedFiber.tripleFiber A ((a : ℤ) - t) := by
    apply W34SignedFiber.mem_tripleFiber.mpr
    exact ⟨hc, hc, hb, by dsimp only; omega⟩
  have hsub := W34SignedFiber.tripleFiber_subset_pair hB3 hout hanchor
  have hfilter :
      (quadFiber A t).filter (fun p : Quad => p.1.1 = a) =
        {((a, b), (c, c))} := by
    apply le_antisymm
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpF, hfirst⟩
      rcases mem_quadFiber.mp hpF with ⟨hpa, hpb, hpc, hpd, hpval⟩
      have htrip :
          (p.2, p.1.2) ∈ W34SignedFiber.tripleFiber A ((a : ℤ) - t) := by
        apply W34SignedFiber.mem_tripleFiber.mpr
        exact ⟨hpc, hpd, hpb, by dsimp only; omega⟩
      have hsame : (p.2, p.1.2) = ((c, c), b) := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, or_self] using hsub htrip
      apply Finset.mem_singleton.mpr
      apply Prod.ext
      · apply Prod.ext
        · exact hfirst
        · exact congrArg (fun v : (ℕ × ℕ) × ℕ => v.2) hsame
      · exact congrArg (fun v : (ℕ × ℕ) × ℕ => v.1) hsame
    · intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact Finset.mem_filter.mpr ⟨hquad, rfl⟩
  change ((quadFiber A t).filter (fun p : Quad => p.1.1 = a)).card = 1
  rw [hfilter]
  simp

/-- Equal positive entries make the third-coordinate fiber a singleton. -/
theorem beta_one_of_pos_diag
    {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A)
    {a c d : ℕ} (hquad : ((a, a), (c, d)) ∈ quadFiber A t) :
    beta A t c = 1 := by
  rcases mem_quadFiber.mp hquad with ⟨ha, _, hc, hd, hval⟩
  dsimp only at hval
  have hout := W34SignedFiber.add_not_mem_cast_of_not_mem_difference hc ht
  have hanchor :
      ((a, a), d) ∈ W34SignedFiber.tripleFiber A ((c : ℤ) + t) := by
    apply W34SignedFiber.mem_tripleFiber.mpr
    exact ⟨ha, ha, hd, by dsimp only; omega⟩
  have hsub := W34SignedFiber.tripleFiber_subset_pair hB3 hout hanchor
  have hfilter :
      (quadFiber A t).filter (fun p : Quad => p.2.1 = c) =
        {((a, a), (c, d))} := by
    apply le_antisymm
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpF, hthird⟩
      rcases mem_quadFiber.mp hpF with ⟨hpa, hpb, hpc, hpd, hpval⟩
      have htrip :
          (p.1, p.2.2) ∈ W34SignedFiber.tripleFiber A ((c : ℤ) + t) := by
        apply W34SignedFiber.mem_tripleFiber.mpr
        exact ⟨hpa, hpb, hpd, by dsimp only; omega⟩
      have hsame : (p.1, p.2.2) = ((a, a), d) := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, or_self] using hsub htrip
      apply Finset.mem_singleton.mpr
      apply Prod.ext
      · exact congrArg (fun v : (ℕ × ℕ) × ℕ => v.1) hsame
      · apply Prod.ext
        · exact hthird
        · exact congrArg (fun v : (ℕ × ℕ) × ℕ => v.2) hsame
    · intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact Finset.mem_filter.mpr ⟨hquad, rfl⟩
  change ((quadFiber A t).filter (fun p : Quad => p.2.1 = c)).card = 1
  rw [hfilter]
  simp

/-- Singleton first-coordinate mass propagates to the other positive entry. -/
theorem alpha_one_propagates
    {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A)
    {a b c d : ℕ} (hquad : ((a, b), (c, d)) ∈ quadFiber A t)
    (hone : alpha A t a = 1) :
    alpha A t b = 1 := by
  have hcd := alpha_one_neg_diag hquad hone
  cases hcd
  exact alpha_one_of_neg_diag hB3 ht (swapPos_mem hquad)

end W34R4Rigidity
