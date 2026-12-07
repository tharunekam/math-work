import RankPrefixStabilization

namespace RankLexObstruction

open RankPrefixStabilization

private abbrev Candidate (D : ℕ) := {a : ℕ → ℕ // InfiniteRuler D a}

private def ExtensionDigit {D : ℕ} (b : Candidate D) (i d : ℕ) : Prop :=
  ∃ c : Candidate D, (∀ j < i, c.val j = b.val j) ∧ c.val i = d

private theorem someDigit {D : ℕ} (b : Candidate D) (i : ℕ) :
    ∃ d, ExtensionDigit b i d := ⟨_, b, fun _ _ => rfl, rfl⟩

private noncomputable def advance {D : ℕ} (b : Candidate D) (i : ℕ) : Candidate D := by
  classical
  exact Classical.choose (Nat.find_spec (someDigit b i))

private theorem advance_agrees {D : ℕ} (b : Candidate D) (i : ℕ) :
    ∀ j < i, (advance b i).val j = b.val j := by
  classical
  exact (Classical.choose_spec (Nat.find_spec (someDigit b i))).1

private theorem advance_min {D : ℕ} (b c : Candidate D) (i : ℕ)
    (hc : ∀ j < i, c.val j = b.val j) : (advance b i).val i ≤ c.val i := by
  classical
  have hd : (advance b i).val i = Nat.find (someDigit b i) :=
    (Classical.choose_spec (Nat.find_spec (someDigit b i))).2
  rw [hd]
  exact Nat.find_min' (someDigit b i) (show ExtensionDigit b i (c.val i) from ⟨c, hc, rfl⟩)

private noncomputable def chain {D : ℕ} (b : Candidate D) : ℕ → Candidate D
  | 0 => b
  | n + 1 => advance (chain b n) n

private noncomputable def limit {D : ℕ} (b : Candidate D) (i : ℕ) : ℕ :=
  (chain b (i + 1)).val i

private theorem chain_agrees {D : ℕ} (b : Candidate D) {i n : ℕ} (hi : i < n) :
    (chain b n).val i = limit b i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i = n
    · subst i
      rfl
    · have hin : i < n := by omega
      exact (advance_agrees (chain b n) n i hin).trans (ih hin)

private theorem limit_ruler {D : ℕ} (b : Candidate D) : InfiniteRuler D (limit b) := by
  constructor
  · intro i j h
    calc
      limit b i = (chain b (j+1)).val i := (chain_agrees b (by omega)).symm
      _ < (chain b (j+1)).val j := (chain b (j+1)).property.increasing h
      _ = limit b j := chain_agrees b (by omega)
  · intro i j u v hs
    let n := i + j + u + v + 1
    have hi : i < n := by dsimp [n]; omega
    have hj : j < n := by dsimp [n]; omega
    have hu : u < n := by dsimp [n]; omega
    have hv : v < n := by dsimp [n]; omega
    apply (chain b n).property.uniqueSums i j u v
    rw [chain_agrees b hi, chain_agrees b hj, chain_agrees b hu, chain_agrees b hv]
    exact hs
  · intro k
    exact (chain b (2^k+1)).property.bounded k

private theorem limit_digit_min {D : ℕ} (b c : Candidate D) (i : ℕ)
    (hc : ∀ j < i, c.val j = limit b j) : limit b i ≤ c.val i := by
  exact advance_min (chain b i) c i (fun j hj => (hc j hj).trans (chain_agrees b hj).symm)

/-- The same infinite capped Sidon sequence minimizes every prefix.
Every sufficiently deep finite competitor whose earlier digits agree must have
its first changed digit larger, even if its entire later tail changes. -/
theorem exists_simultaneous_prefix_minimum (D : ℕ) (hex : ∃ a, InfiniteRuler D a) :
    ∃ a, InfiniteRuler D a ∧ ∀ m : ℕ, ∃ H₀ ≥ m, ∀ H ≥ H₀,
      ∀ c : ℕ → ℕ, FiniteRuler D H c →
        ∀ i < m, (∀ j < i, c j = a j) → a i ≤ c i := by
  classical
  obtain ⟨a₀, ha₀⟩ := hex
  let b : Candidate D := ⟨a₀, ha₀⟩
  refine ⟨limit b, limit_ruler b, ?_⟩
  intro m
  obtain ⟨H₀, hm, settle⟩ := projected_sets_stabilize D m
  refine ⟨H₀, hm, ?_⟩
  intro H hH c hc i hi hearly
  have hfin : FiniteExtension D H (fun j : Fin m => c j.val) :=
    ⟨c, hc, fun _ => rfl⟩
  obtain ⟨w, hw, hagree⟩ := (settle H hH _).mp hfin
  let r : Candidate D := ⟨w, hw⟩
  have h : limit b i ≤ r.val i :=
    limit_digit_min b r i (fun j hj => (hagree ⟨j, hj.trans hi⟩).trans (hearly j hj))
  exact h.trans_eq (hagree ⟨i, hi⟩)

/-- A cofinal family of valid first-digit improvements for each proposed infinite
sequence obstructs the existence of any infinite sequence at that coefficient. -/
theorem cofinal_improvement_obstructs (D : ℕ)
    (improve : ∀ a : ℕ → ℕ, InfiniteRuler D a →
      ∃ m : ℕ, ∀ N : ℕ, ∃ H ≥ N, ∃ c : ℕ → ℕ, FiniteRuler D H c ∧
        ∃ i < m, (∀ j < i, c j = a j) ∧ c i < a i) :
    ¬ ∃ a, InfiniteRuler D a := by
  intro hex
  obtain ⟨a, ha, minimal⟩ := exists_simultaneous_prefix_minimum D hex
  obtain ⟨m, himp⟩ := improve a ha
  obtain ⟨N, _, bar⟩ := minimal m
  obtain ⟨H, hH, c, hc, i, hi, he, hlt⟩ := himp N
  exact (not_lt_of_ge (bar H hH c hc i hi he)) hlt

end RankLexObstruction
