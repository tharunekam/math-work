import FormalConjecturesUtil

/-! Extension of an existing Sidon prefix and bounded choices of lifts. -/

namespace W96SidonExtension

/-- Two mixed sums determine their endpoints if the two sets share no positive difference. -/
theorem mixed_sum_inj {F T : Set ℕ}
    (separate : ∀ a ∈ F, ∀ b ∈ F, ∀ x ∈ T, ∀ y ∈ T,
      a < b → x < y → b - a ≠ y - x)
    {a b x y : ℕ} (ha : a ∈ F) (hb : b ∈ F) (hx : x ∈ T) (hy : y ∈ T)
    (he : a + x = b + y) : a = b ∧ x = y := by
  rcases lt_trichotomy a b with h | h | h
  · exfalso
    exact separate a ha b hb y hy x hx h (by omega) (by omega)
  · exact ⟨h, by omega⟩
  · exfalso
    exact separate b hb a ha x hx y hy h (by omega) (by omega)

/-- An unchanged Sidon prefix may be extended by a new Sidon window when
its positive differences avoid the old ones and the three sum ranges are separated. -/
theorem sidon_union_window {F T : Set ℕ} {S U W : ℕ}
    (hF : IsSidon F) (hT : IsSidon T)
    (hOld : ∀ x ∈ F, x ≤ S) (hNew : ∀ x ∈ T, U ≤ x ∧ x ≤ U + W)
    (hFF : 2 * S < U) (hFT : S + W < U)
    (separate : ∀ a ∈ F, ∀ b ∈ F, ∀ x ∈ T, ∀ y ∈ T,
      a < b → x < y → b - a ≠ y - x) :
    IsSidon (F ∪ T) := by
  intro a ha b hb c hc d hd he
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd
  all_goals
    first
    | exact hF a ha b hb c hc d hd he
    | exact hT a ha b hb c hc d hd he
    | (obtain ⟨e₁, e₂⟩ := mixed_sum_inj separate ha hb hc hd (by omega); omega)
    | (obtain ⟨e₁, e₂⟩ := mixed_sum_inj separate ha hd hc hb (by omega); omega)
    | (obtain ⟨e₁, e₂⟩ := mixed_sum_inj separate hc hb ha hd (by omega); omega)
    | (obtain ⟨e₁, e₂⟩ := mixed_sum_inj separate hc hd ha hb (by omega); omega)
    | first | have aUpper := hOld a ha | obtain ⟨aLower, aUpper⟩ := hNew a ha
      first | have bUpper := hOld b hb | obtain ⟨bLower, bUpper⟩ := hNew b hb
      first | have cUpper := hOld c hc | obtain ⟨cLower, cUpper⟩ := hNew c hc
      first | have dUpper := hOld d hd | obtain ⟨dLower, dUpper⟩ := hNew d hd
      omega

/-- A finite ordering with fewer earlier neighbors than lift choices admits a
simultaneous assignment. Every earlier chosen value may forbid one later value. -/
theorem assign_lift_lists {α : Type*} [DecidableEq α] [Inhabited α]
    (pool : ℕ → Finset α) (neighbors : ℕ → Finset ℕ)
    (forbidden : ℕ → ℕ → α → α)
    (earlier : ∀ j, ∀ i ∈ neighbors j, i < j)
    (room : ∀ j, (neighbors j).card < (pool j).card) (n : ℕ) :
    ∃ f : ℕ → α, ∀ j < n, f j ∈ pool j ∧
      ∀ i ∈ neighbors j, f j ≠ forbidden i j (f i) := by
  classical
  induction n with
  | zero => exact ⟨fun _ => default, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    obtain ⟨f, hprev⟩ := ih
    let blocked := (neighbors n).image (fun i => forbidden i n (f i))
    have hsize : blocked.card < (pool n).card :=
      lt_of_le_of_lt Finset.card_image_le (room n)
    have available : ∃ x ∈ pool n, x ∉ blocked := by
      by_contra! no
      exact (not_le_of_gt hsize) (Finset.card_le_card (fun z hz => no z hz))
    obtain ⟨x, hx, hfree⟩ := available
    let g : ℕ → α := fun j => if j = n then x else f j
    refine ⟨g, ?_⟩
    intro j hj
    by_cases h : j = n
    · subst j
      refine ⟨by simpa [g] using hx, ?_⟩
      intro i hi hbad
      have hin : i ≠ n := ne_of_lt (earlier n i hi)
      have hxb : x = forbidden i n (f i) := by simpa [g, hin] using hbad
      apply hfree
      rw [hxb]
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    · have hjn : j < n := by omega
      refine ⟨by simpa [g, h] using (hprev j hjn).1, ?_⟩
      intro i hi
      have hin : i ≠ n := ne_of_lt (lt_trans (earlier j i hi) hjn)
      simpa [g, h, hin] using (hprev j hjn).2 i hi

end W96SidonExtension
