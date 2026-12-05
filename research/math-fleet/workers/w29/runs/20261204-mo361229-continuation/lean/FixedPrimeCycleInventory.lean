import Init

namespace ProfiniteDomain.FrobeniusSplitting

/-- Frobenius cycles of length d contribute d fixed points to the m-th power precisely when d divides m. -/
def fixedPointPrefix (multiplicity : Nat → Nat) (power : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => fixedPointPrefix multiplicity power k +
      if k + 1 ∣ power then (k + 1) * multiplicity (k + 1) else 0

def fixedPointTrace (multiplicity : Nat → Nat) (power : Nat) : Nat :=
  fixedPointPrefix multiplicity power power

private theorem prefix_congr (f g : Nat → Nat) (m : Nat) :
    ∀ k, (∀ j, 0 < j → j ≤ k → f j = g j) →
      fixedPointPrefix f m k = fixedPointPrefix g m k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [fixedPointPrefix]
    rw [prefix_congr f g m k (fun j hj hjk => h j hj (Nat.le_trans hjk (Nat.le_succ k))),
      h (k + 1) (Nat.zero_lt_succ k) (Nat.le_refl _)]

/-- The fixed-point counts of all positive powers determine every cycle multiplicity. -/
theorem multiplicity_eq_of_trace_eq (f g : Nat → Nat)
    (h : ∀ m, 0 < m → fixedPointTrace f m = fixedPointTrace g m) :
    ∀ n, 0 < n → f n = g n := by
  intro n
  refine Nat.strongRecOn n ?_
  intro j ih
  cases j with
  | zero =>
    intro hzero
    exact (Nat.not_lt_zero _ hzero).elim
  | succ k =>
    intro hpos
    have lower := prefix_congr f g (k + 1) k
      (fun i hi hik => ih i (Nat.lt_succ_of_le hik) hi)
    have same := h (k + 1) hpos
    simp only [fixedPointTrace, fixedPointPrefix, Nat.dvd_refl, if_true] at same
    rw [lower] at same
    exact Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel same)


/-- Bounded supports give the actual Frobenius traces a common period on positive powers. -/
private theorem prefix_period (f : Nat → Nat) (L : Nat) :
    ∀ D, (∀ j, 0 < j → j ≤ D → j ∣ L) → ∀ m,
      fixedPointPrefix f (m + L) D = fixedPointPrefix f m D
  | 0, _, _ => rfl
  | D + 1, hd, m => by
    simp only [fixedPointPrefix]
    rw [prefix_period f L D (fun j hj hjD => hd j hj (Nat.le_trans hjD (Nat.le_succ D))) m]
    have hdiv := Nat.dvd_add_iff_left (m := m) (hd (D + 1) (Nat.zero_lt_succ _) (Nat.le_refl _))
    by_cases hm : D + 1 ∣ m
    · simp only [if_pos hm, if_pos (hdiv.mp hm)]
    · have hn : ¬ D + 1 ∣ m + L := fun h => hm (hdiv.mpr h)
      simp only [if_neg hm, if_neg hn]

private theorem prefix_stable_above_support (f : Nat → Nat) (D : Nat)
    (hs : ∀ j, D < j → f j = 0) (m : Nat) :
    ∀ k, D ≤ k → fixedPointPrefix f m k = fixedPointPrefix f m D := by
  intro k
  induction k with
  | zero =>
    intro hk
    have := Nat.eq_zero_of_le_zero hk
    subst D
    rfl
  | succ k ih =>
    intro hk
    rcases Nat.lt_or_eq_of_le hk with hlt | he
    · have hle : D ≤ k := Nat.le_of_succ_le_succ hlt
      simp [fixedPointPrefix, hs (k + 1) hlt, ih hle]
    · subst D
      rfl

private theorem prefix_stable_above_power (f : Nat → Nat) {m : Nat} (hm : 0 < m) :
    ∀ k, m ≤ k → fixedPointPrefix f m k = fixedPointTrace f m := by
  intro k
  induction k with
  | zero =>
    intro hk
    have he := Nat.eq_zero_of_le_zero hk
    subst m
    exact (Nat.not_lt_zero _ hm).elim
  | succ k ih =>
    intro hk
    rcases Nat.lt_or_eq_of_le hk with hlt | he
    · have hle : m ≤ k := Nat.le_of_succ_le_succ hlt
      have hn : ¬ k + 1 ∣ m := fun hd =>
        (Nat.not_lt_of_ge (Nat.le_of_dvd hm hd)) hlt
      simp [fixedPointPrefix, hn, ih hle]
    · subst m
      rfl

private theorem trace_eq_bounded_prefix (f : Nat → Nat) (D : Nat)
    (hs : ∀ j, D < j → f j = 0) (m : Nat) (hm : 0 < m) :
    fixedPointTrace f m = fixedPointPrefix f m D := by
  rcases Nat.le_total m D with h | h
  · exact (prefix_stable_above_power f hm D h).symm
  · exact prefix_stable_above_support f D hs m m h

theorem trace_period_of_bounded_support (f : Nat → Nat) (D L : Nat)
    (hs : ∀ j, D < j → f j = 0) (hL : ∀ j, 0 < j → j ≤ D → j ∣ L) (k : Nat) :
    fixedPointTrace f ((k + L) + 1) = fixedPointTrace f (k + 1) := by
  calc
    fixedPointTrace f ((k + L) + 1) = fixedPointPrefix f ((k + L) + 1) D :=
      trace_eq_bounded_prefix f D hs _ (Nat.zero_lt_succ _)
    _ = fixedPointPrefix f ((k + 1) + L) D :=
      congrArg (fun n => fixedPointPrefix f n D) (Nat.add_right_comm k L 1)
    _ = fixedPointPrefix f (k + 1) D := prefix_period f L D hL (k + 1)
    _ = fixedPointTrace f (k + 1) := (trace_eq_bounded_prefix f D hs _ (Nat.zero_lt_succ _)).symm

private theorem period_add_multiple (f : Nat → Nat) (L : Nat)
    (h : ∀ m, f (m + L) = f m) (k : Nat) :
    ∀ n, f (k + n * L) = f k
  | 0 => by simp
  | n + 1 => by
    rw [Nat.succ_mul, ← Nat.add_assoc, h, period_add_multiple f L h k n]

/-- Eventual equality at a fixed prime recovers every Frobenius residue class. -/
theorem periodic_eq_of_eventual_eq (f g : Nat → Nat) {L N : Nat} (hL : 0 < L)
    (hf : ∀ k, f (k + L) = f k) (hg : ∀ k, g (k + L) = g k)
    (hN : ∀ m, N ≤ m → f m = g m) (k : Nat) : f k = g k := by
  have hmul : N ≤ N * L := Nat.le_mul_of_pos_right N hL
  have hlarge : N ≤ k + N * L := Nat.le_trans hmul (Nat.le_add_left _ _)
  exact (period_add_multiple f L hf k N).symm.trans
    ((hN _ hlarge).trans (period_add_multiple g L hg k N))


/-- At one prime, separated integer approximations to the same observations
recover both cycle inventories. Index k denotes the positive power k+1. -/
theorem multiplicity_eq_of_common_observations {α : Type} (f g : Nat → Nat)
    (observed : Nat → α) (near : α → Nat → Prop) {L N : Nat} (hL : 0 < L)
    (hf : ∀ k, fixedPointTrace f ((k + L) + 1) = fixedPointTrace f (k + 1))
    (hg : ∀ k, fixedPointTrace g ((k + L) + 1) = fixedPointTrace g (k + 1))
    (separated : ∀ x i j, near x i → near x j → i = j)
    (accurate : ∀ k, N ≤ k →
      near (observed k) (fixedPointTrace f (k + 1)) ∧
      near (observed k) (fixedPointTrace g (k + 1))) :
    ∀ d, 0 < d → f d = g d := by
  apply multiplicity_eq_of_trace_eq f g
  intro m hm
  cases m with
  | zero => exact (Nat.not_lt_zero _ hm).elim
  | succ k =>
    apply periodic_eq_of_eventual_eq (N := N) (fun k => fixedPointTrace f (k + 1))
      (fun k => fixedPointTrace g (k + 1)) hL hf hg ?_ k
    intro j hj
    obtain ⟨a, b⟩ := accurate j hj
    exact separated _ _ _ a b

end ProfiniteDomain.FrobeniusSplitting

#print axioms ProfiniteDomain.FrobeniusSplitting.multiplicity_eq_of_trace_eq
#print axioms ProfiniteDomain.FrobeniusSplitting.periodic_eq_of_eventual_eq
#print axioms ProfiniteDomain.FrobeniusSplitting.multiplicity_eq_of_common_observations
#print axioms ProfiniteDomain.FrobeniusSplitting.trace_period_of_bounded_support
