import FormalConjecturesUtil

/-! One increasing sequence of delays for countably many divergent counting functions. -/

namespace W96DiagonalDelay

open Filter

/-- The index assigned to cutoff x freezes x at stage k(x) and has a quartic
reserve at x for each of countably many gauges, eventually for each gauge. -/
theorem diagonal_delay (W : ℕ → ℕ → ℕ) (diverges : ∀ i, Tendsto (W i) atTop atTop) :
    ∃ delay k : ℕ → ℕ, Monotone delay ∧ Tendsto k atTop atTop ∧
      (∀ x, x ≤ delay (k x+1)) ∧ ∀ i, ∀ᶠ x in atTop, (k x+1)^4 ≤ W i x := by
  classical
  have envelope (q j : ℕ) : ∃ L, ∀ x ≥ L, ∀ i ≤ j, q ≤ W i x := by
    induction j with
    | zero =>
      obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp (diverges 0)) q)
      refine ⟨L,fun x hx i hi => ?_⟩
      have he : i = 0 := by omega
      simpa only [he] using hL x hx
    | succ j ih =>
      obtain ⟨L,hL⟩ := ih
      obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp (diverges (j+1))) q)
      refine ⟨max L M,fun x hx i hi => ?_⟩
      by_cases h : i ≤ j
      · exact hL x ((le_max_left _ _).trans hx) i h
      · have he : i = j+1 := by omega
        exact he.symm ▸ hM x ((le_max_right _ _).trans hx)
  let threshold (n : ℕ) := Classical.choose (envelope ((n+1)^4) n)
  have lower (n x : ℕ) (hx : threshold n ≤ x) (i : ℕ) (hi : i ≤ n) : (n+1)^4 ≤ W i x :=
    Classical.choose_spec (envelope ((n+1)^4) n) x hx i hi
  let delay : ℕ → ℕ := Nat.rec (threshold 0) (fun n d => max (max (n+1) (threshold (n+1))) (d+1))
  have mono : Monotone delay := by
    apply monotone_nat_of_le_succ
    intro n
    change delay n ≤ max (max (n+1) (threshold (n+1))) (delay n+1)
    exact (Nat.le_succ _).trans (le_max_right _ _)
  have dominates (n : ℕ) : threshold n ≤ delay n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact (le_max_right _ _).trans (le_max_left _ _)
  have reaches (x : ℕ) : ∃ j, x ≤ delay (j+1) := by
    refine ⟨x,?_⟩
    exact (Nat.le_succ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  let k (x : ℕ) := Nat.find (reaches x)
  have freezes (x : ℕ) : x ≤ delay (k x+1) := Nat.find_spec (reaches x)
  have grows : Tendsto k atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.eventually_ge_atTop (delay (b+1)+1)] with x hx
    by_contra! h
    have hbound := mono (show k x+1 ≤ b+1 by omega)
    have hf := freezes x
    omega
  refine ⟨delay,k,mono,grows,freezes,fun i => ?_⟩
  filter_upwards [(Filter.tendsto_atTop.mp grows) (i+1)] with x hx
  have hlow : delay (k x) < x := by
    by_contra! bad
    have he : k x-1+1 = k x := by omega
    have earlier : x ≤ delay (k x-1+1) := by simpa only [he] using bad
    have absurd : k x ≤ k x-1 := Nat.find_min' (reaches x) earlier
    omega
  exact lower (k x) x ((dominates _).trans hlow.le) i (by omega)

end W96DiagonalDelay
