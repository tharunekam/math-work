import Mathlib
def IsSidon {α : Type*} [Add α] (A : Set α) : Prop :=
  ∀ (i₁ : α), i₁ ∈ A → ∀ (j₁ : α), j₁ ∈ A →
  ∀ (i₂ : α), i₂ ∈ A → ∀ (j₂ : α), j₂ ∈ A →
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace SidonWindows

variable {n : ℕ}

/-- A pair of indices straddles the chosen cut. -/
def Cross (t i j : Fin n) : Prop := i < t ∧ t ≤ j

instance (t i j : Fin n) : Decidable (Cross t i j) :=
  inferInstanceAs (Decidable (i < t ∧ t ≤ j))

/-- Translate the suffix after a cut, using integer subtraction. -/
def shorten (x : Fin n → ℤ) (t : Fin n) (s : ℤ) (i : Fin n) : ℤ :=
  if i < t then x i else x i - s

def UniqueDiff (x : Fin n → ℤ) : Prop :=
  ∀ i j u v : Fin n, i < j → u < v →
    x j - x i = x v - x u → i = u ∧ j = v

def crossPairs (t : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ Cross t p.1 p.2

def withinPairs (t : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ ¬ Cross t p.1 p.2

/-- Every entry is the sole shift at which a particular cross pair
and a particular internal pair have equal labels. -/
def forbidden (x : Fin n → ℤ) (t : Fin n) : Finset ℤ :=
  ((crossPairs t).product (withinPairs t)).image fun p =>
    (x p.1.2 - x p.1.1) - (x p.2.2 - x p.2.1)

theorem mem_forbidden_iff (x : Fin n → ℤ) (t : Fin n) (s : ℤ) :
    s ∈ forbidden x t ↔ ∃ i j u v : Fin n, i < j ∧ u < v ∧
      Cross t i j ∧ ¬ Cross t u v ∧ s = (x j - x i) - (x v - x u) := by
  constructor
  · intro h
    obtain ⟨⟨⟨i,j⟩,⟨u,v⟩⟩, hp, he⟩ := Finset.mem_image.mp h
    obtain ⟨hc, hw⟩ := Finset.mem_product.mp hp
    obtain ⟨hij, hcross⟩ := (Finset.mem_filter.mp hc).2
    obtain ⟨huv, hwithin⟩ := (Finset.mem_filter.mp hw).2
    exact ⟨i, j, u, v, hij, huv, hcross, hwithin, he.symm⟩
  · rintro ⟨i, j, u, v, hij, huv, hc, hw, he⟩
    apply Finset.mem_image.mpr
    refine ⟨((i,j),(u,v)), Finset.mem_product.mpr ⟨?_, ?_⟩, he.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hc⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hw⟩

theorem card_forbidden_le (x : Fin n → ℤ) (t : Fin n) :
    (forbidden x t).card ≤ (crossPairs t).card * (withinPairs t).card := by
  calc
    (forbidden x t).card ≤ ((crossPairs t).product (withinPairs t)).card :=
      Finset.card_image_le
    _ = _ := by simp

theorem shorten_difference (x : Fin n → ℤ) (t : Fin n) (s : ℤ)
    {i j : Fin n} (hij : i < j) :
    shorten x t s j - shorten x t s i =
      if Cross t i j then (x j - x i) - s else x j - x i := by
  unfold shorten Cross
  split_ifs <;> omega

/-- An exact finite test for the effect of shortening one gap. -/
theorem shorten_unique_iff (x : Fin n → ℤ) (t : Fin n) (s : ℤ)
    (hx : UniqueDiff x) :
    UniqueDiff (shorten x t s) ↔ s ∉ forbidden x t := by
  constructor
  · intro h hm
    obtain ⟨i, j, u, v, hij, huv, hc, hw, hs⟩ := (mem_forbidden_iff x t s).mp hm
    have he : shorten x t s j - shorten x t s i =
        shorten x t s v - shorten x t s u := by
      rw [shorten_difference x t s hij, shorten_difference x t s huv]
      simp [hc, hw]
      omega
    obtain ⟨ei, ej⟩ := h i j u v hij huv he
    subst u
    subst v
    exact hw hc
  · intro h i j u v hij huv he
    rw [shorten_difference x t s hij, shorten_difference x t s huv] at he
    by_cases hc : Cross t i j
    · by_cases hd : Cross t u v
      · simp [hc, hd] at he
        exact hx i j u v hij huv (by omega)
      · simp [hc, hd] at he
        exact (h ((mem_forbidden_iff x t s).mpr
          ⟨i, j, u, v, hij, huv, hc, hd, by omega⟩)).elim
    · by_cases hd : Cross t u v
      · simp [hc, hd] at he
        exact (h ((mem_forbidden_iff x t s).mpr
          ⟨u, v, i, j, huv, hij, hd, hc, by omega⟩)).elim
      · simp [hc, hd] at he
        exact hx i j u v hij huv he

theorem strictlyIncreasing_shorten (x : Fin n → ℤ) (t : Fin n) (s : ℤ)
    (hm : StrictMono x) (hgap : ∀ i j, Cross t i j → s < x j - x i) :
    StrictMono (shorten x t s) := by
  intro i j hij
  have hh : 0 < shorten x t s j - shorten x t s i := by
    rw [shorten_difference x t s hij]
    split_ifs with hc
    · have := hgap i j hc
      omega
    · have := hm hij
      omega
  omega

/-- Every nonnegative shortening preserves each original upper rank bound. -/
theorem shorten_le (x : Fin n → ℤ) (t : Fin n) {s : ℤ} (hs : 0 ≤ s)
    (i : Fin n) : shorten x t s i ≤ x i := by
  unfold shorten
  split <;> omega

theorem rank_caps (x cap : Fin n → ℤ) (t : Fin n) {s : ℤ} (hs : 0 ≤ s)
    (hc : ∀ i, x i ≤ cap i) (i : Fin n) : shorten x t s i ≤ cap i :=
  (shorten_le x t hs i).trans (hc i)

/-- Relates the ordered-difference criterion to the stock, sum-based predicate. -/
theorem range_isSidon_iff_unique (x : Fin n → ℤ) (hm : StrictMono x) :
    IsSidon (Set.range x) ↔ UniqueDiff x := by
  constructor
  · intro h i j u v hij huv he
    have hh : x j + x u = x v + x i := by omega
    rcases h (x j) ⟨j, rfl⟩ (x v) ⟨v, rfl⟩ (x u) ⟨u, rfl⟩ (x i) ⟨i, rfl⟩ hh
      with hpair | hpair
    · exact ⟨hm.injective hpair.2.symm, hm.injective hpair.1⟩
    · exact ((ne_of_gt (hm hij)) hpair.1).elim
  · intro h a ha b hb c hc d hd he
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    obtain ⟨k, rfl⟩ := hc
    obtain ⟨l, rfl⟩ := hd
    rcases lt_trichotomy i j with hij | hij | hji
    · have hstr := hm hij
      have hlk : l < k := by
        by_contra! hkl
        have := hm.monotone hkl
        omega
      obtain ⟨hil, hjk⟩ := h i j l k hij hlk (by omega)
      exact Or.inr ⟨congrArg x hil, congrArg x hjk.symm⟩
    · subst j
      exact Or.inl ⟨rfl, by omega⟩
    · have hstr := hm hji
      have hkl : k < l := by
        by_contra! hlk
        have := hm.monotone hlk
        omega
      obtain ⟨hjk, hil⟩ := h j i k l hji hkl (by omega)
      exact Or.inr ⟨congrArg x hil, congrArg x hjk.symm⟩

theorem shorten_isSidon_iff (x : Fin n → ℤ) (t : Fin n) (s : ℤ)
    (hm : StrictMono x) (hs : IsSidon (Set.range x))
    (hgap : ∀ i j, Cross t i j → s < x j - x i) :
    IsSidon (Set.range (shorten x t s)) ↔ s ∉ forbidden x t := by
  rw [range_isSidon_iff_unique _ (strictlyIncreasing_shorten x t s hm hgap)]
  exact shorten_unique_iff x t s ((range_isSidon_iff_unique x hm).mp hs)

theorem exists_safe_shift (x : Fin n → ℤ) (t : Fin n) (choices : Finset ℤ)
    (hsize : (crossPairs t).card * (withinPairs t).card < choices.card) :
    ∃ s ∈ choices, s ∉ forbidden x t := by
  by_contra! h
  have hsub : choices ⊆ forbidden x t := fun s hs => h s hs
  exact (not_le_of_gt hsize) ((Finset.card_le_card hsub).trans (card_forbidden_le x t))

/-- For consecutive indices, the smallest crossing difference is the gap itself. -/
theorem below_cross_of_below_gap (x : Fin n → ℤ) (lo t : Fin n)
    (hadj : lo.val + 1 = t.val) (hm : StrictMono x) {s : ℤ}
    (hs : s < x t - x lo) (i j : Fin n) (hc : Cross t i j) :
    s < x j - x i := by
  have hi : i ≤ lo := by
    have hi' : i.val < t.val := hc.1
    change i.val ≤ lo.val
    omega
  have hleft := hm.monotone hi
  have hright := hm.monotone hc.2
  omega

/-- More candidate shifts than potential collisions guarantee a strictly
shorter suffix satisfying the same rank bounds and the stock Sidon predicate. -/
theorem exists_feasible_shortening (x cap : Fin n → ℤ) (lo t : Fin n)
    (hadj : lo.val + 1 = t.val) (hm : StrictMono x) (hsid : IsSidon (Set.range x))
    (hcap : ∀ i, x i ≤ cap i) (choices : Finset ℤ)
    (hsize : (crossPairs t).card * (withinPairs t).card < choices.card)
    (hb : ∀ s ∈ choices, 0 < s ∧ s < x t - x lo) :
    ∃ s ∈ choices, 0 < s ∧ StrictMono (shorten x t s) ∧
      IsSidon (Set.range (shorten x t s)) ∧ ∀ i, shorten x t s i ≤ cap i := by
  obtain ⟨s, hs, hn⟩ := exists_safe_shift x t choices hsize
  obtain ⟨hspos, hsmall⟩ := hb s hs
  have hg := below_cross_of_below_gap x lo t hadj hm hsmall
  exact ⟨s, hs, hspos, strictlyIncreasing_shorten x t s hm hg,
    (shorten_isSidon_iff x t s hm hsid hg).mpr hn,
    rank_caps x cap t hspos.le hcap⟩

end SidonWindows

#eval Lean.versionString
#print axioms SidonWindows.mem_forbidden_iff
#print axioms SidonWindows.card_forbidden_le
#print axioms SidonWindows.shorten_difference
#print axioms SidonWindows.shorten_unique_iff
#print axioms SidonWindows.strictlyIncreasing_shorten
#print axioms SidonWindows.shorten_le
#print axioms SidonWindows.rank_caps
#print axioms SidonWindows.range_isSidon_iff_unique
#print axioms SidonWindows.shorten_isSidon_iff
#print axioms SidonWindows.exists_safe_shift
#print axioms SidonWindows.below_cross_of_below_gap
#print axioms SidonWindows.exists_feasible_shortening
