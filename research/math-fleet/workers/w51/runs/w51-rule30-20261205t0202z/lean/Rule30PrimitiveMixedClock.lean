import Rule30MixedClock

/-! # Primitive periods of the two-motif clock family

Choose the second motif at exactly the block indices divisible by n and put
nine whites after every motif. A black triple at offsets 0, 1 and 4 occurs
exactly at the starts of those distinguished blocks.
-/

namespace W51.MixedClock.Primitive

def distinguished (n b : ℕ) : Bool := decide (b % n = 0)

def clock (n t : ℕ) : Bool := symbol (distinguished n (t / 14)) (t % 14)

private def marked (n t : ℕ) : Prop :=
  clock n t = true ∧ clock n (t + 1) = true ∧ clock n (t + 4) = true

private theorem support {m : Bool} {j : ℕ} (hit : symbol m j = true) : j ≤ 4 := by
  by_contra! large
  obtain ⟨v, hv⟩ : ∃ v : ℕ, j = v + 5 := ⟨j - 5, by omega⟩
  subst j
  change false = true at hit
  contradiction

private theorem marked_iff_coords (n t : ℕ) : marked n t ↔ t % 14 = 0 ∧ (t / 14) % n = 0 := by
  constructor
  · rintro ⟨h₀, h₁, h₄⟩
    have a : t % 14 ≤ 4 := support h₀
    have b : (t + 4) % 14 ≤ 4 := support h₄
    have hmod : t % 14 = 0 := by omega
    refine ⟨hmod, ?_⟩
    have hm : (t + 1) % 14 = 1 := by omega
    have hd : (t + 1) / 14 = t / 14 := by omega
    unfold clock at h₁
    rw [hm, hd] at h₁
    change decide ((t / 14) % n = 0) = true at h₁
    exact of_decide_eq_true h₁
  · rintro ⟨hmod, hb⟩
    have h₁ : (t + 1) % 14 = 1 := by omega
    have h₄ : (t + 4) % 14 = 4 := by omega
    have hd : (t + 1) / 14 = t / 14 := by omega
    simp [marked, clock, hmod, h₁, h₄, hd, distinguished, hb, symbol]

/-- The distinguished block begins exactly at the multiples of 14n. -/
theorem marked_iff_dvd (n t : ℕ) :
    (clock n t = true ∧ clock n (t + 1) = true ∧ clock n (t + 4) = true) ↔ 14 * n ∣ t := by
  change marked n t ↔ _
  rw [marked_iff_coords]
  constructor
  · rintro ⟨hm, hd⟩
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hd
    refine ⟨k, ?_⟩
    calc
      t = t % 14 + 14 * (t / 14) := (Nat.mod_add_div t 14).symm
      _ = 14 * n * k := by rw [hm, hk]; simp [Nat.mul_assoc]
  · rintro ⟨k, hk⟩
    have ht : t = 14 * (n * k) := hk.trans (Nat.mul_assoc _ _ _)
    rw [ht]
    have d : 14 * (n * k) / 14 = n * k := by omega
    refine ⟨by omega, ?_⟩
    rw [d]
    exact Nat.mod_eq_zero_of_dvd (show n ∣ n * k from ⟨k, rfl⟩)

theorem period_14_mul (n t : ℕ) : clock n (t + 14 * n) = clock n t := by
  have hm : (t + 14 * n) % 14 = t % 14 := by omega
  have hd : (t + 14 * n) / 14 = t / 14 + n := by omega
  simp [clock, distinguished, hm, hd]

/-- Every eventual period is a multiple of 14n, at every onset. -/
theorem divides_eventual_period (n : ℕ) (hn : 0 < n) (N p : ℕ)
    (hp : ∀ t, N ≤ t → clock n (t + p) = clock n t) : 14 * n ∣ p := by
  let t := N * (14 * n)
  have late : N ≤ t := Nat.le_mul_of_pos_right N (by omega : 0 < 14 * n)
  have ht : 14 * n ∣ t := ⟨N, Nat.mul_comm _ _⟩
  obtain ⟨h₀, h₁, h₄⟩ := (marked_iff_dvd n t).mpr ht
  have h₀' := (hp t late).trans h₀
  have h₁' : clock n (t + p + 1) = true := by
    rw [show t + p + 1 = (t + 1) + p by omega]
    exact (hp _ (by omega)).trans h₁
  have h₄' : clock n (t + p + 4) = true := by
    rw [show t + p + 4 = (t + 4) + p by omega]
    exact (hp _ (by omega)).trans h₄
  have hsum := (marked_iff_dvd n (t + p)).mp ⟨h₀', h₁', h₄'⟩
  have hdiff := Nat.dvd_sub hsum ht
  simpa only [show t + p - t = p by omega] using hdiff

/-- The least positive eventual period of this candidate clock is exactly 14n. -/
theorem least_eventual_period (n : ℕ) (hn : 0 < n) :
    (∀ t, clock n (t + 14 * n) = clock n t) ∧
    (∀ N p : ℕ, 0 < p → (∀ t, N ≤ t → clock n (t + p) = clock n t) → 14 * n ≤ p) :=
  ⟨period_14_mul n, fun N p hp h => Nat.le_of_dvd hp (divides_eventual_period n hn N p h)⟩

/-- The actual singleton center excludes each of these primitive clocks at every onset. -/
theorem excludes_clock (n : ℕ) (hn : 0 < n) (N : ℕ) :
    ¬ ∀ t, Rule30.centerColumn (N + t) = clock n t := by
  intro wall
  apply no_periodic_mixed_clock N n (distinguished n) hn (fun b => by simp [distinguished])
  intro b j hj
  have h := wall (14 * b + j)
  have hm : (14 * b + j) % 14 = j := by omega
  have hd : (14 * b + j) / 14 = b := by omega
  simpa only [clock, hm, hd, Nat.add_assoc] using h

end W51.MixedClock.Primitive
