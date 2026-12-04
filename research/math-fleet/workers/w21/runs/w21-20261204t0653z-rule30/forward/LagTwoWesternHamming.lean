import FormalConjectures.Other.Rule30

/-!
# Western differences between singleton rows two ticks apart

A black tail on a moving left diagonal gives a white-to-black vertical
change two positions to its west. Unboundedly many such diagonals give
arbitrarily many simultaneous changes at strictly negative sites.
The prior result about black diagonals appears as an explicit hypothesis.
-/
namespace MathFleetW21Rule30

private theorem western_pair_of_black_diagonal {j N t : ℕ}
    (black : ∀ u : ℕ, N ≤ u → Rule30.state u ((j : ℤ) - (u : ℤ)) = true)
    (ht : N ≤ t) :
    Rule30.state t ((j : ℤ) - (t : ℤ) - 2) = false ∧
    Rule30.state (t+2) ((j : ℤ) - (t : ℤ) - 2) = true := by
  have next := black (t+1) (by omega)
  rw [Rule30.state_succ] at next
  unfold Rule30.step at next
  rw [show (j : ℤ) - ((t+1 : ℕ) : ℤ) - 1 = (j : ℤ) - (t : ℤ) - 2 by omega,
      show (j : ℤ) - ((t+1 : ℕ) : ℤ) + 1 = (j : ℤ) - (t : ℤ) by omega,
      black t ht] at next
  constructor
  · cases hw : Rule30.state t ((j : ℤ) - (t : ℤ) - 2) with
    | false => rfl
    | true => simp [hw] at next
  · rw [show (j : ℤ) - (t : ℤ) - 2 = (j : ℤ) - ((t+2 : ℕ) : ℤ) by omega]
    exact black (t+2) (by omega)

private theorem choose_black_diagonals
    (unbounded : ∀ K : ℕ, ∃ j ≥ K, ∃ N : ℕ, ∀ t ≥ N,
      Rule30.state t ((j : ℤ) - (t : ℤ)) = true) (M : ℕ) :
    ∃ N : ℕ, ∃ depths : Finset ℕ, depths.card = M ∧
      ∀ j ∈ depths, 2 ≤ j ∧ j < N ∧
        ∀ t ≥ N, Rule30.state t ((j : ℤ) - (t : ℤ)) = true := by
  induction M with
  | zero => exact ⟨0, ∅, by simp, by simp⟩
  | succ M ih =>
    obtain ⟨N, depths, hc, had⟩ := ih
    obtain ⟨j, hj, T, hblack⟩ := unbounded (N+2)
    have fresh : j ∉ depths := by
      intro h
      have hlt := (had j h).2.1
      omega
    let U := max (max N T) (j+1)
    have hNU : N ≤ U := (Nat.le_max_left N T).trans (Nat.le_max_left _ _)
    have hTU : T ≤ U := (Nat.le_max_right N T).trans (Nat.le_max_left _ _)
    have hjU : j < U := lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_max_right _ _)
    refine ⟨U, insert j depths, by simp [fresh, hc], ?_⟩
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hold
    · exact ⟨by omega, hjU, fun t ht => hblack t (hTU.trans ht)⟩
    · obtain ⟨hd2, hdN, hprev⟩ := had d hold
      exact ⟨hd2, lt_of_lt_of_le hdN hNU, fun t ht => hprev t (hNU.trans ht)⟩

/-- For each prescribed count, all sufficiently late pairs of rows two
ticks apart have that many distinct white-to-black changes west of zero. -/
theorem lag_two_western_hamming_of_unbounded_black_diagonals
    (unbounded : ∀ K : ℕ, ∃ j ≥ K, ∃ N : ℕ, ∀ t ≥ N,
      Rule30.state t ((j : ℤ) - (t : ℤ)) = true) (M : ℕ) :
    ∃ N : ℕ, ∀ t ≥ N, ∃ sites : Finset ℤ, sites.card = M ∧
      ∀ p ∈ sites, p < 0 ∧ Rule30.state t p = false ∧
        Rule30.state (t+2) p = true := by
  obtain ⟨N, depths, hcard, hdepth⟩ := choose_black_diagonals unbounded M
  refine ⟨N, ?_⟩
  intro t ht
  let site : ℕ → ℤ := fun j => (j : ℤ) - (t : ℤ) - 2
  have injective : Function.Injective site := by
    intro a b h
    dsimp [site] at h
    omega
  refine ⟨depths.image site, (Finset.card_image_of_injective _ injective).trans hcard, ?_⟩
  intro p hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨_, hjN, black⟩ := hdepth j hj
  exact ⟨by dsimp [site]; omega, western_pair_of_black_diagonal black ht⟩

end MathFleetW21Rule30
