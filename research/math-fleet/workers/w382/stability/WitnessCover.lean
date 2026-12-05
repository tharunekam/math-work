import WindowPacking

namespace Erdos142Interval90.Stability

def Excluded (k : ℕ) (yes : Finset ℕ) (x : ℕ) : Prop :=
  ∀ T : Finset ℕ, (T : Set ℕ).IsAPOfLengthFree 4 → (original \ T).card ≤ k →
    yes ⊆ T → x ∉ T

theorem rule {k x : ℕ} {yes clause : Finset ℕ} (bad : Impossible k clause ∅)
    (h : clause ⊆ insert x yes) : Excluded k yes x := by
  intro T free size present entry
  apply bad T free (h.trans (Finset.insert_subset_iff.mpr ⟨entry,present⟩))
  simpa using size

def Bans (k : ℕ) (yes : Finset ℕ) (entries : List ℕ) : Prop :=
  ∀ x ∈ entries, Excluded k yes x

theorem bans_nil (k : ℕ) (yes : Finset ℕ) : Bans k yes [] := by
  intro x h
  exact (List.not_mem_nil h).elim

theorem bans_cons {k x : ℕ} {yes : Finset ℕ} {xs : List ℕ}
    (one : Excluded k yes x) (more : Bans k yes xs) : Bans k yes (x::xs) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | rest
  · exact one
  · exact more t rest

def OutsideBound (k b : ℕ) (yes no : Finset ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 90 → (T : Set ℕ).IsAPOfLengthFree 4 →
    (original \ T).card ≤ k → yes ⊆ T → (∀ x ∈ no, x ∉ T) → (T \ original).card ≤ b

theorem tip {k b : ℕ} {yes no : Finset ℕ} {entries : List ℕ} (exclusions : Bans k yes entries)
    (enough : ((Finset.Icc 1 90 \ original) \ (no ∪ entries.toFinset)).card ≤ b) :
    OutsideBound k b yes no := by
  intro T within free size present absent
  apply (Finset.card_le_card ?_).trans enough
  intro x hx
  obtain ⟨hxT,hxW⟩ := Finset.mem_sdiff.mp hx
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨within hxT,hxW⟩,?_⟩
  intro eliminated
  rcases Finset.mem_union.mp eliminated with old | fresh
  · exact absent x old hxT
  · exact exclusions x (List.mem_toFinset.mp fresh) T free size present hxT

theorem cut {k b : ℕ} {clause yes no : Finset ℕ} (bad : Impossible k clause ∅)
    (h : clause ⊆ yes) : OutsideBound k b yes no := by
  intro T _ free size present _
  exact (bad T free (h.trans present) (by simpa using size)).elim

theorem decide_site {k b x : ℕ} {yes no : Finset ℕ}
    (on : OutsideBound k b (insert x yes) no) (off : OutsideBound k b yes (insert x no)) :
    OutsideBound k b yes no := by
  intro T within free size present absent
  by_cases hx : x ∈ T
  · exact on T within free size (Finset.insert_subset_iff.mpr ⟨hx,present⟩) absent
  · apply off T within free size present
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | old
    · exact hx
    · exact absent y old

theorem balance (T : Finset ℕ) :
    (T \ original).card + 40 = (original \ T).card + T.card := by
  rw [← original_card, Finset.card_sdiff_add_card, Finset.card_sdiff_add_card, Finset.union_comm]

theorem original_of_size {T : Finset ℕ} (small : (T \ original).card = 0) (large : 40 ≤ T.card) :
    T = original := by
  apply Finset.eq_of_subset_of_card_le _ (by simpa only [original_card] using large)
  intro t ht
  by_contra missing
  have pos := Finset.card_pos.mpr (show (T \ original).Nonempty from
    ⟨t,Finset.mem_sdiff.mpr ⟨ht,missing⟩⟩)
  omega

end Erdos142Interval90.Stability
