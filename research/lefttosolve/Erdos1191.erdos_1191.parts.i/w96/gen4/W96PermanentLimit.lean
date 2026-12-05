import FormalConjecturesUtil

/-! Passing from successive finite insertions and tail deletions to a perfect difference set. -/

namespace W96PermanentLimit

/-- The final marks are those ever inserted or never removed from the tail. -/
def survivors (H T : ℕ → Set ℕ) : Set ℕ :=
  {x | (∃ i, x ∈ H i) ∨ ∀ i, x ∈ T i}

private theorem eventually_mem {H T : ℕ → Set ℕ} (increase : Monotone H)
    {x : ℕ} (hx : x ∈ survivors H T) : ∃ i, ∀ j ≥ i, x ∈ H j ∪ T j := by
  rcases hx with ⟨i, hi⟩ | ht
  · exact ⟨i,fun _ hij => Or.inl (increase hij hi)⟩
  · exact ⟨0,fun j _ => Or.inr (ht j)⟩

/-- Eventual membership in all later unions characterizes membership in the
final set, even though the unions themselves need not be monotone. -/
theorem mem_survivors_iff {H T : ℕ → Set ℕ} (increase : Monotone H) (decrease : Antitone T)
    (x : ℕ) : x ∈ survivors H T ↔ ∃ i, ∀ j ≥ i, x ∈ H j ∪ T j := by
  refine ⟨eventually_mem increase, ?_⟩
  rintro ⟨i, hi⟩
  by_cases h : ∃ j, x ∈ H j
  · exact Or.inl h
  · right
    intro j
    rcases hi (max i j) (le_max_left _ _) with hH | hT
    · exact (h ⟨_,hH⟩).elim
    · exact decrease (le_max_right i j) hT

/-- Every finite Sidon equation in the final set appears at a common stage. -/
theorem sidon_survivors {H T : ℕ → Set ℕ} (increase : Monotone H)
    (stages : ∀ i, IsSidon (H i ∪ T i)) : IsSidon (survivors H T) := by
  intro a ha b hb c hc d hd eqn
  obtain ⟨i, hi⟩ := eventually_mem increase ha
  obtain ⟨j, hj⟩ := eventually_mem increase hb
  obtain ⟨k, hk⟩ := eventually_mem increase hc
  obtain ⟨l, hl⟩ := eventually_mem increase hd
  let n := i+j+k+l
  exact stages n a (hi n (by dsimp [n]; omega)) b (hj n (by dsimp [n]; omega))
    c (hk n (by dsimp [n]; omega)) d (hl n (by dsimp [n]; omega)) eqn

/-- A positive difference has at most one lower endpoint in a Sidon set. -/
theorem unique_lower {A : Set ℕ} (hA : IsSidon A) {g a b : ℕ} (hg : 0 < g)
    (ha : a ∈ A) (ha' : a+g ∈ A) (hb : b ∈ A) (hb' : b+g ∈ A) : a = b := by
  have diff : a+(b+g) = b+(a+g) := by omega
  rcases hA a ha b hb (b+g) hb' (a+g) ha' diff with h | h <;> omega

/-- If each positive gap eventually has a fixed pair of recorded endpoints
present at every later stage, the final set represents every such gap uniquely. -/
theorem perfect_survivors {H T : ℕ → Set ℕ} (increase : Monotone H) (decrease : Antitone T)
    (stages : ∀ i, IsSidon (H i ∪ T i))
    (recorded : ∀ g : ℕ, 0 < g → ∃ a i, ∀ j ≥ i, a ∈ H j ∪ T j ∧ a+g ∈ H j ∪ T j) :
    IsSidon (survivors H T) ∧ ∀ g : ℕ, 0 < g →
      ∃! a, a ∈ survivors H T ∧ a+g ∈ survivors H T := by
  have hs := sidon_survivors increase stages
  refine ⟨hs, ?_⟩
  intro g hg
  obtain ⟨a, i, hi⟩ := recorded g hg
  have ha := (mem_survivors_iff increase decrease a).mpr ⟨i, fun j hij => (hi j hij).1⟩
  have ha' := (mem_survivors_iff increase decrease (a+g)).mpr ⟨i, fun j hij => (hi j hij).2⟩
  exact ⟨a, ⟨ha,ha'⟩, fun b hb => unique_lower hs hg hb.1 hb.2 ha ha'⟩

end W96PermanentLimit
