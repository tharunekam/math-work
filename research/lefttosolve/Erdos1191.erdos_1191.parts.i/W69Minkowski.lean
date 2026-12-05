import W69Circuit

/-! # A sharp bound for a nonsingleton Sidon output of a Minkowski circuit -/

namespace W69Minkowski

open scoped Pointwise

private theorem sidon_of_translate {A B : Set ℕ} (hs : IsSidon B) (t : ℕ)
    (h : ∀ x ∈ A, x + t ∈ B) : IsSidon A := by
  intro a ha b hb c hc d hd he
  have eqn : (a+t) + (c+t) = (b+t) + (d+t) := by omega
  rcases hs _ (h _ ha) _ (h _ hb) _ (h _ hc) _ (h _ hd) eqn with
    ⟨hab, hcd⟩ | ⟨had, hcb⟩
  · exact Or.inl ⟨Nat.add_right_cancel hab, Nat.add_right_cancel hcd⟩
  · exact Or.inr ⟨Nat.add_right_cancel had, Nat.add_right_cancel hcb⟩

/-- Each alternative in a trimmed circuit adds two arbitrary child supports.
The destination is the union over its alternatives. Every gate is productive
and leads to the root; singletons need no incoming alternatives. A Sidon
output of size at least two has at most as many values as alternatives. -/
theorem ncard_le_alternatives {Vertex Alt : Type*} (rules : Finset Alt)
    (L R V : Alt → Vertex) (rank : Vertex → ℕ) (S : Vertex → Set ℕ)
    (root : Vertex) (hs : IsSidon (S root)) (hm : ¬ (S root).Subsingleton)
    (hne : ∀ g, (S g).Nonempty)
    (hmax : ∀ g, rank g ≤ rank root)
    (hrank : ∀ r ∈ rules, rank (L r) < rank (V r) ∧ rank (R r) < rank (V r))
    (hused : ∀ g, g ≠ root → ∃ r ∈ rules, g = L r ∨ g = R r)
    (hadd : ∀ r ∈ rules, ∀ x ∈ S (L r), ∀ y ∈ S (R r), x+y ∈ S (V r))
    (hcover : ∀ g, ¬ (S g).Subsingleton → ∀ z ∈ S g,
      ∃ r ∈ rules, V r = g ∧ ∃ x ∈ S (L r), ∃ y ∈ S (R r), x+y = z) :
    (S root).Finite ∧ (S root).ncard ≤ rules.card := by
  classical
  let pick (g : Vertex) := (hne g).choose
  have hpick (g : Vertex) : pick g ∈ S g := (hne g).choose_spec
  have inheritSidon : ∀ n g, rank root - rank g = n → IsSidon (S g) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro g hn
      by_cases hroot : g = root
      · simpa only [hroot] using hs
      · obtain ⟨r, hr, hrel⟩ := hused g hroot
        have hlt : rank g < rank (V r) := by
          rcases hrel with h | h
          · simpa only [h] using (hrank r hr).1
          · simpa only [h] using (hrank r hr).2
        have hle := hmax (V r)
        have hpar := ih (rank root - rank (V r)) (by omega) (V r) rfl
        rcases hrel with h | h
        · subst g
          exact sidon_of_translate hpar (pick (R r))
            (fun x hx => hadd r hr x hx _ (hpick _))
        · subst g
          apply sidon_of_translate hpar (pick (L r))
          intro y hy
          simpa only [Nat.add_comm] using hadd r hr _ (hpick _) y hy
  have thin (r : Alt) (hr : r ∈ rules) :
      (S (L r)).Subsingleton ∨ (S (R r)).Subsingleton := by
    apply W69Rectangle.minkowski_factor_subsingleton (inheritSidon _ (V r) rfl)
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact hadd r hr x hx y hy
  let src (r : Alt) := if (S (L r)).Subsingleton then R r else L r
  let shift (r : Alt) := if (S (L r)).Subsingleton then pick (L r) else pick (R r)
  apply W69Circuit.ncard_le_wires rules src V shift rank S root hs hm
  · intro r hr
    by_cases hL : (S (L r)).Subsingleton
    · simpa only [src, if_pos hL] using (hrank r hr).2
    · simpa only [src, if_neg hL] using (hrank r hr).1
  · intro r hr y hy
    by_cases hL : (S (L r)).Subsingleton
    · simp only [src, if_pos hL] at hy
      simpa only [shift, if_pos hL, Nat.add_comm] using hadd r hr _ (hpick _) y hy
    · simp only [src, if_neg hL] at hy
      simpa only [shift, if_neg hL] using hadd r hr y hy _ (hpick _)
  · intro g hg z hz
    obtain ⟨r, hr, hd, x, hx, y, hy, he⟩ := hcover g hg z hz
    refine ⟨r, hr, hd, ?_⟩
    by_cases hL : (S (L r)).Subsingleton
    · simp only [src, shift, if_pos hL]
      exact ⟨y, hy, by rw [← hL hx (hpick _), Nat.add_comm, he]⟩
    · have hR := (thin r hr).resolve_left hL
      simp only [src, shift, if_neg hL]
      exact ⟨x, hx, by rw [← hR hy (hpick _), he]⟩

end W69Minkowski
