import RankLexObstruction

namespace RankExchangeObstruction

open RankPrefixStabilization

/-- Insert x at rank t and remove the mark previously at rank r. -/
def replaceLater (a : ℕ → ℕ) (t r x i : ℕ) : ℕ :=
  if i < t then a i else if i = t then x else if i ≤ r then a (i-1) else a i

private theorem exchange_mono {a : ℕ → ℕ} (ha : StrictMono a) (t r x : ℕ)
    (left : ∀ i < t, a i < x) (right : x < a t) :
    StrictMono (replaceLater a t r x) := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases hit : i < t
  · by_cases hjt : i+1 < t
    · simpa [replaceLater, hit, hjt] using ha (Nat.lt_succ_self i)
    · have he : i+1 = t := by omega
      simpa [replaceLater, hit, he] using left i hit
  · by_cases he : i = t
    · subst i
      have h1 : ¬ t+1 < t := by omega
      have h2 : t+1 ≠ t := by omega
      by_cases hr : t+1 ≤ r
      · simpa [replaceLater, h1, h2, hr] using right
      · simpa [replaceLater, h1, h2, hr] using right.trans (ha (Nat.lt_succ_self t))
    · have hjt : ¬ i+1 < t := by omega
      have hje : i+1 ≠ t := by omega
      by_cases hir : i ≤ r
      · by_cases hjr : i+1 ≤ r
        · simpa [replaceLater, hit, he, hjt, hje, hir, hjr] using
            ha (show i-1 < i from by omega)
        · simpa [replaceLater, hit, he, hjt, hje, hir, hjr] using
            ha (show i-1 < i+1 from by omega)
      · have hjr : ¬ i+1 ≤ r := by omega
        simpa [replaceLater, hit, he, hjt, hje, hir, hjr] using ha (Nat.lt_succ_self i)

private theorem exchange_le {a : ℕ → ℕ} (ha : StrictMono a) (t r x : ℕ)
    (right : x < a t) (i : ℕ) : replaceLater a t r x i ≤ a i := by
  unfold replaceLater
  split_ifs with h he hr
  · exact le_rfl
  · simpa [he] using right.le
  · exact ha.monotone (Nat.sub_le _ _)
  · exact le_rfl

private theorem unchanged_value {a : ℕ → ℕ} {t r x i : ℕ} (hi : i ≠ t) :
    ∃ j, replaceLater a t r x i = a j := by
  unfold replaceLater
  split_ifs <;> exact ⟨_, rfl⟩

/-- At a single simultaneous minimum, every attempted insertion and single
later deletion has a collision involving the new mark. The finite horizon
depends on the insertion rank t alone, uniformly in x and the deleted rank r. -/
theorem exists_uniform_exchange_obstruction (D : ℕ) (hex : ∃ a, InfiniteRuler D a) :
    ∃ a, InfiniteRuler D a ∧ ∀ t, ∃ N ≥ t+1, ∀ H ≥ N, ∀ r ≥ t, ∀ x,
      (∀ j < t, a j < x) → x < a t →
      ∃ i j u v, i ≤ 2^H ∧ j ≤ 2^H ∧ u ≤ 2^H ∧ v ≤ 2^H ∧
        replaceLater a t r x i + replaceLater a t r x j =
          replaceLater a t r x u + replaceLater a t r x v ∧
        ¬ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) ∧
        (i = t ∨ j = t ∨ u = t ∨ v = t) := by
  classical
  obtain ⟨a, ha, minimal⟩ := RankLexObstruction.exists_simultaneous_prefix_minimum D hex
  refine ⟨a, ha, ?_⟩
  intro t
  obtain ⟨N, hN, bar⟩ := minimal (t+1)
  refine ⟨N, hN, ?_⟩
  intro H hH r _hr x left right
  let b := replaceLater a t r x
  have hmono : StrictMono b := exchange_mono ha.increasing t r x left right
  have bad : ∃ i j u v, i ≤ 2^H ∧ j ≤ 2^H ∧ u ≤ 2^H ∧ v ≤ 2^H ∧
      b i + b j = b u + b v ∧ ¬ ((i=u ∧ j=v) ∨ (i=v ∧ j=u)) := by
    by_contra no
    have good : FiniteRuler D H b := by
      refine ⟨fun _ _ hij _ => hmono hij, ?_, ?_⟩
      · intro i j u v hi hj hu hv eqn
        by_contra hne
        exact no ⟨i, j, u, v, hi, hj, hu, hv, eqn, hne⟩
      · intro k _
        exact (exchange_le ha.increasing t r x right _).trans (ha.bounded k)
    have lower := bar H hH b good t (Nat.lt_succ_self t)
      (fun j hj => by simp [b, replaceLater, hj])
    have ht : b t = x := by simp [b, replaceLater]
    omega
  obtain ⟨i,j,u,v,hi,hj,hu,hv,hs,hn⟩ := bad
  refine ⟨i,j,u,v,hi,hj,hu,hv,hs,hn,?_⟩
  by_contra no
  simp only [not_or] at no
  obtain ⟨i',hi'⟩ := unchanged_value (a := a) (r := r) (x := x) no.1
  obtain ⟨j',hj'⟩ := unchanged_value (a := a) (r := r) (x := x) no.2.1
  obtain ⟨u',hu'⟩ := unchanged_value (a := a) (r := r) (x := x) no.2.2.1
  obtain ⟨v',hv'⟩ := unchanged_value (a := a) (r := r) (x := x) no.2.2.2
  change replaceLater a t r x i + replaceLater a t r x j =
    replaceLater a t r x u + replaceLater a t r x v at hs
  rw [hi', hj', hu', hv'] at hs
  apply hn
  rcases ha.uniqueSums i' j' u' v' hs with h | h
  · exact Or.inl ⟨hmono.injective (hi'.trans ((congrArg a h.1).trans hu'.symm)),
      hmono.injective (hj'.trans ((congrArg a h.2).trans hv'.symm))⟩
  · exact Or.inr ⟨hmono.injective (hi'.trans ((congrArg a h.1).trans hv'.symm)),
      hmono.injective (hj'.trans ((congrArg a h.2).trans hu'.symm))⟩

/-- For a fixed old summand b, an insertion collision x+a=b+c
determines both a and c. This uses the uniqueness of ordered nonzero differences. -/
theorem summand_determines_collision {D : ℕ} {a : ℕ → ℕ} (ha : InfiniteRuler D a)
    {x i j k u v : ℕ} (hne : x ≠ a i)
    (h₁ : x + a j = a i + a k) (h₂ : x + a u = a i + a v) :
    j = u ∧ k = v := by
  have hs : a j + a v = a u + a k := by omega
  rcases ha.uniqueSums j v u k hs with h | h
  · exact ⟨h.1, h.2.symm⟩
  · have hj : a j = a k := congrArg a h.1
    exact (hne (by omega)).elim

end RankExchangeObstruction
