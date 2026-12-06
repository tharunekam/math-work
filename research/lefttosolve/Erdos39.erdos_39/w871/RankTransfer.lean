import RulerBlocks

namespace Erdos39.RankTransfer

/-- Number of marks allocated to earlier scales. -/
def firstIndex (k : ℕ → ℕ) (j : ℕ) : ℕ := (Finset.range j).sum k

theorem firstIndex_succ (k : ℕ → ℕ) (j : ℕ) :
    firstIndex k (j + 1) = firstIndex k j + k j := Finset.sum_range_succ k j

private theorem firstIndex_mono (k : ℕ → ℕ) : Monotone (firstIndex k) := by
  intro i j
  induction j with
  | zero =>
    intro hij
    have hi : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    intro hij
    by_cases hi : i = j + 1
    · subst i
      exact le_rfl
    · have hprev := ih (show i ≤ j by omega)
      rw [firstIndex_succ]
      omega

private theorem unique_gaps {f : ℕ → ℕ} (hf : StrictMono f)
    (hS : IsSidon (Set.range f)) (p : ℕ) : Ruler.UniqueGaps f p := by
  intro x y u v hx hy hu hv hxy huv he
  have hs : f x + f v = f u + f y := by omega
  rcases hS _ ⟨x, rfl⟩ _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _ ⟨y, rfl⟩ hs with h | h
  · exact ⟨hf.injective h.1, hf.injective h.2.symm⟩
  · exact False.elim ((ne_of_gt hxy) h.1)

def blocks (f k : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  Ruler.block f (firstIndex k j) (k j) (2 ^ j)

def BlockSpec (B : ℕ → Finset ℕ) (k : ℕ → ℕ) : Prop :=
  (∀ j, B j ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) ∧
    (B j).card = k j ∧ IsSidon (B j : Set ℕ)) ∧
  ∀ i j, i < j → ∀ a ∈ B i, ∀ b ∈ B i, ∀ u ∈ B j, ∀ v ∈ B j,
    b < a → v < u → a - b ≠ u - v

/-- Span version. Empty blocks have no endpoint condition. -/
theorem transfer_of_spans {f k : ℕ → ℕ} (hf : StrictMono f)
    (hS : IsSidon (Set.range f))
    (hspan : ∀ j, 0 < k j →
      f (firstIndex k j + (k j - 1)) - f (firstIndex k j) < 2 ^ j) :
    BlockSpec (blocks f k) k := by
  constructor
  · intro j
    have hs : f (firstIndex k j + (k j - 1)) - f (firstIndex k j) < 2 ^ j := by
      by_cases h : 0 < k j
      · exact hspan j h
      · have hz : k j = 0 := by omega
        simp [hz] <;> positivity
    obtain ⟨hin, hcard, _, hsidon⟩ :=
      Ruler.dyadic_block_certificate hf (unique_gaps hf hS (firstIndex k j + k j))
        (firstIndex k j) (k j) j (k j) (le_refl _) hs (le_refl _)
    exact ⟨hin, hcard, hsidon⟩
  · intro i j hij a ha b hb u hu v hv hab huv
    have hindex := firstIndex_mono k (show i + 1 ≤ j by omega)
    rw [firstIndex_succ] at hindex
    exact Ruler.ordered_blocks_gap_ne hf (unique_gaps hf hS (firstIndex k j + k j))
      hindex (le_refl _) ha hb hu hv hab huv

/-- A bound on the final absolute source mark suffices, without a lower bound on f 0. -/
theorem transfer_of_rank {f k : ℕ → ℕ} (hf : StrictMono f)
    (hS : IsSidon (Set.range f))
    (hrank : ∀ j, 0 < k j → f (firstIndex k (j + 1) - 1) < 2 ^ j) :
    BlockSpec (blocks f k) k := by
  apply transfer_of_spans hf hS
  intro j hj
  have hlast := hrank j hj
  rw [firstIndex_succ] at hlast
  have hidx : firstIndex k j + k j - 1 = firstIndex k j + (k j - 1) := by omega
  rw [hidx] at hlast
  omega

/-- The number of distinct positive marks at most N. -/
noncomputable def countThrough (f : ℕ → ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun x => x ∈ Set.range f)).card

private theorem mark_le_of_count {f : ℕ → ℕ} (hf : StrictMono f) {r N : ℕ}
    (h : r < countThrough f N) : f r ≤ N := by
  classical
  by_contra hn
  let S := (Finset.Icc 1 N).filter (fun x => x ∈ Set.range f)
  have hsub : S ⊆ (Finset.range r).image f := by
    intro x hx
    obtain ⟨hxN, i, rfl⟩ := Finset.mem_filter.mp hx
    have hiN := (Finset.mem_Icc.mp hxN).2
    have hi : i < r := by
      by_contra hi'
      have hle := hf.monotone (show r ≤ i by omega)
      omega
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range] at hcard
  change r < S.card at h
  omega

/-- Apply a cumulative counting-function lower bound directly to an increasing
sequence of positive Sidon numbers. Indices from all earlier scales are charged. -/
theorem transfer_of_countThrough {f k : ℕ → ℕ} (hf : StrictMono f)
    (hpos : 0 < f 0) (hS : IsSidon (Set.range f))
    (hcount : ∀ j, firstIndex k (j + 1) ≤ countThrough f (2 ^ j)) :
    BlockSpec (blocks f k) k := by
  apply transfer_of_spans hf hS
  intro j hj
  have hc := hcount j
  rw [firstIndex_succ] at hc
  have hr : firstIndex k j + (k j - 1) < countThrough f (2 ^ j) := by omega
  have hlast := mark_le_of_count hf hr
  have hfirst := hf.monotone (Nat.zero_le (firstIndex k j))
  omega

end Erdos39.RankTransfer
