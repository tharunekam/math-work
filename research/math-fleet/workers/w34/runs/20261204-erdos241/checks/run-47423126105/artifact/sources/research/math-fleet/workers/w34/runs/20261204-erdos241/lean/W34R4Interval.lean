import W34SignedFiber
import W34WeightedInterval

open scoped BigOperators

namespace W34R4Interval

open W34Signed

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def quadFiber (A : Finset ℕ) (t : ℤ) : Finset Quad :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun p : Quad =>
      (p.1.1 : ℤ) + (p.1.2 : ℤ) - (p.2.1 : ℤ) - (p.2.2 : ℤ) = t)

def r4 (A : Finset ℕ) (t : ℤ) : ℕ :=
  (quadFiber A t).card

def marginal (F : Finset Quad) (g : Quad → ℕ) (x : ℕ) : ℕ :=
  (F.filter (fun p : Quad => g p = x)).card

def alpha (A : Finset ℕ) (t : ℤ) (x : ℕ) : ℕ :=
  marginal (quadFiber A t) (fun p : Quad => p.1.1) x

def beta (A : Finset ℕ) (t : ℤ) (x : ℕ) : ℕ :=
  marginal (quadFiber A t) (fun p : Quad => p.2.1) x

theorem mem_quadFiber {A : Finset ℕ} {t : ℤ} {p : Quad} :
    p ∈ quadFiber A t ↔
      p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ p.2.1 ∈ A ∧ p.2.2 ∈ A ∧
        (p.1.1 : ℤ) + (p.1.2 : ℤ) - (p.2.1 : ℤ) - (p.2.2 : ℤ) = t := by
  simp only [quadFiber, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Summing coordinate fibers recovers the number of quadruples. -/
theorem marginal_sum
    (F : Finset Quad) (A : Finset ℕ) (g : Quad → ℕ)
    (hg : ∀ p ∈ F, g p ∈ A) :
    (∑ x ∈ A, marginal F g x) = F.card := by
  simpa only [marginal] using
    (Finset.card_eq_sum_card_fiberwise (s := F) (t := A) (f := g) hg).symm

/-- Weighting the fibers by their coordinate recovers its first moment. -/
theorem marginal_moment
    (F : Finset Quad) (A : Finset ℕ) (g : Quad → ℕ)
    (hg : ∀ p ∈ F, g p ∈ A) :
    (∑ x ∈ A, (x : ℝ) * (marginal F g x : ℝ)) =
      ∑ p ∈ F, (g p : ℝ) := by
  simpa only [Finset.sum_const, nsmul_eq_mul, marginal, mul_comm] using
    (Finset.sum_fiberwise_of_maps_to' (s := F) (t := A) (g := g) hg
      (fun x : ℕ => (x : ℝ)))

theorem alpha_sum (A : Finset ℕ) (t : ℤ) :
    (∑ x ∈ A, alpha A t x) = r4 A t := by
  unfold alpha r4
  apply marginal_sum
  intro p hp
  exact (mem_quadFiber.mp hp).1

theorem beta_sum (A : Finset ℕ) (t : ℤ) :
    (∑ x ∈ A, beta A t x) = r4 A t := by
  unfold beta r4
  apply marginal_sum
  intro p hp
  exact (mem_quadFiber.mp hp).2.2.1

theorem alpha_moment (A : Finset ℕ) (t : ℤ) :
    (∑ x ∈ A, (x : ℝ) * (alpha A t x : ℝ)) =
      ∑ p ∈ quadFiber A t, (p.1.1 : ℝ) := by
  unfold alpha
  apply marginal_moment
  intro p hp
  exact (mem_quadFiber.mp hp).1

theorem beta_moment (A : Finset ℕ) (t : ℤ) :
    (∑ x ∈ A, (x : ℝ) * (beta A t x : ℝ)) =
      ∑ p ∈ quadFiber A t, (p.2.1 : ℝ) := by
  unfold beta
  apply marginal_moment
  intro p hp
  exact (mem_quadFiber.mp hp).2.2.1

/-- Fixing the first coordinate embeds its fiber into c+d-b=x-t. -/
theorem alpha_le_two
    {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A)
    {x : ℕ} (hx : x ∈ A) :
    alpha A t x ≤ 2 := by
  change ((quadFiber A t).filter (fun p : Quad => p.1.1 = x)).card ≤ 2
  have hcard :
      ((quadFiber A t).filter (fun p : Quad => p.1.1 = x)).card ≤
        (W34SignedFiber.tripleFiber A ((x : ℤ) - t)).card := by
    refine Finset.card_le_card_of_injOn
      (fun p : Quad => (p.2, p.1.2)) ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpF, hpx⟩
      rcases mem_quadFiber.mp hpF with ⟨ha, hb, hc, hd, hval⟩
      apply W34SignedFiber.mem_tripleFiber.mpr
      exact ⟨hc, hd, hb, by dsimp only; omega⟩
    · intro p hp q hq heq
      apply Prod.ext
      · apply Prod.ext
        · exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
        · exact congrArg (fun v : (ℕ × ℕ) × ℕ => v.2) heq
      · exact congrArg (fun v : (ℕ × ℕ) × ℕ => v.1) heq
  exact hcard.trans (W34SignedFiber.card_tripleFiber_sub_le_two hB3 hx ht)

/-- Fixing the third coordinate embeds its fiber into a+b-d=x+t. -/
theorem beta_le_two
    {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A)
    {x : ℕ} (hx : x ∈ A) :
    beta A t x ≤ 2 := by
  change ((quadFiber A t).filter (fun p : Quad => p.2.1 = x)).card ≤ 2
  have hcard :
      ((quadFiber A t).filter (fun p : Quad => p.2.1 = x)).card ≤
        (W34SignedFiber.tripleFiber A ((x : ℤ) + t)).card := by
    refine Finset.card_le_card_of_injOn
      (fun p : Quad => (p.1, p.2.2)) ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpF, hpx⟩
      rcases mem_quadFiber.mp hpF with ⟨ha, hb, hc, hd, hval⟩
      apply W34SignedFiber.mem_tripleFiber.mpr
      exact ⟨ha, hb, hd, by dsimp only; omega⟩
    · intro p hp q hq heq
      apply Prod.ext
      · exact congrArg (fun v : (ℕ × ℕ) × ℕ => v.1) heq
      · apply Prod.ext
        · exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
        · exact congrArg (fun v : (ℕ × ℕ) × ℕ => v.2) heq
  exact hcard.trans (W34SignedFiber.card_tripleFiber_add_le_two hB3 hx ht)

def swapPos (p : Quad) : Quad :=
  ((p.1.2, p.1.1), p.2)

def swapNeg (p : Quad) : Quad :=
  (p.1, (p.2.2, p.2.1))

theorem swapPos_mem {A : Finset ℕ} {t : ℤ} {p : Quad}
    (hp : p ∈ quadFiber A t) :
    swapPos p ∈ quadFiber A t := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases mem_quadFiber.mp hp with ⟨ha, hb, hc, hd, hval⟩
  change ((b, a), (c, d)) ∈ quadFiber A t
  apply mem_quadFiber.mpr
  exact ⟨hb, ha, hc, hd, by dsimp only at hval ⊢; omega⟩

theorem swapNeg_mem {A : Finset ℕ} {t : ℤ} {p : Quad}
    (hp : p ∈ quadFiber A t) :
    swapNeg p ∈ quadFiber A t := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases mem_quadFiber.mp hp with ⟨ha, hb, hc, hd, hval⟩
  change ((a, b), (d, c)) ∈ quadFiber A t
  apply mem_quadFiber.mpr
  exact ⟨ha, hb, hd, hc, by dsimp only at hval ⊢; omega⟩

theorem sum_first_eq_second (A : Finset ℕ) (t : ℤ) :
    (∑ p ∈ quadFiber A t, (p.1.1 : ℝ)) =
      ∑ p ∈ quadFiber A t, (p.1.2 : ℝ) := by
  refine Finset.sum_nbij' swapPos swapPos
    (fun p hp => swapPos_mem hp) (fun p hp => swapPos_mem hp) ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    rfl
  · intro p hp
    rfl

theorem sum_third_eq_fourth (A : Finset ℕ) (t : ℤ) :
    (∑ p ∈ quadFiber A t, (p.2.1 : ℝ)) =
      ∑ p ∈ quadFiber A t, (p.2.2 : ℝ) := by
  refine Finset.sum_nbij' swapNeg swapNeg
    (fun p hp => swapNeg_mem hp) (fun p hp => swapNeg_mem hp) ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    rfl
  · intro p hp
    rfl

/-- Summing a+b-c-d=t and using both coordinate swaps. -/
theorem quad_moment_identity (A : Finset ℕ) (t : ℤ) :
    (t : ℝ) * (r4 A t : ℝ) =
      2 * ((∑ p ∈ quadFiber A t, (p.1.1 : ℝ)) -
        (∑ p ∈ quadFiber A t, (p.2.1 : ℝ))) := by
  have hpoint :
      ∀ p ∈ quadFiber A t,
        (p.1.1 : ℝ) + (p.1.2 : ℝ) - (p.2.1 : ℝ) - (p.2.2 : ℝ) =
          (t : ℝ) := by
    intro p hp
    rcases mem_quadFiber.mp hp with ⟨_, _, _, _, h⟩
    exact_mod_cast h
  have htotal :
      (∑ p ∈ quadFiber A t,
        ((p.1.1 : ℝ) + (p.1.2 : ℝ) - (p.2.1 : ℝ) - (p.2.2 : ℝ))) =
          (t : ℝ) * (r4 A t : ℝ) := by
    calc
      _ = ∑ _p ∈ quadFiber A t, (t : ℝ) :=
        Finset.sum_congr rfl hpoint
      _ = _ := by simp [r4, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib] at htotal
  have hpos := sum_first_eq_second A t
  have hneg := sum_third_eq_fourth A t
  nlinarith only [htotal, hpos, hneg]

theorem marginal_moment_identity (A : Finset ℕ) (t : ℤ) :
    (t : ℝ) * (r4 A t : ℝ) =
      2 * ((∑ x ∈ A, (x : ℝ) * (alpha A t x : ℝ)) -
        (∑ x ∈ A, (x : ℝ) * (beta A t x : ℝ))) := by
  rw [alpha_moment, beta_moment]
  exact quad_moment_identity A t

/-- An interval capacity bound for ordered four-term representations
at an integer t outside A-A. Repeated coordinates are allowed. -/
theorem r4_interval_bound
    {A : Finset ℕ} (hB3 : IsB3 A)
    {t : ℤ} (ht : t ∉ W34Difference.differenceSet A)
    (L U : ℝ)
    (hpos : ∀ x ∈ A, L ≤ (x : ℝ) ∧ (x : ℝ) ≤ U) :
    (2 * (U - L) + |(t : ℝ)|) * (r4 A t : ℝ) ≤
      4 * (A.card : ℝ) * (U - L) := by
  let p : ℕ → ℝ := fun x => (alpha A t x : ℝ) / 2
  let q : ℕ → ℝ := fun x => (beta A t x : ℝ) / 2
  have hp : ∀ x ∈ A, 0 ≤ p x ∧ p x ≤ 1 := by
    intro x hx
    have hu : (alpha A t x : ℝ) ≤ 2 := by
      exact_mod_cast (alpha_le_two hB3 ht hx)
    have hl : (0 : ℝ) ≤ (alpha A t x : ℝ) := Nat.cast_nonneg _
    dsimp [p]
    constructor <;> linarith
  have hq : ∀ x ∈ A, 0 ≤ q x ∧ q x ≤ 1 := by
    intro x hx
    have hu : (beta A t x : ℝ) ≤ 2 := by
      exact_mod_cast (beta_le_two hB3 ht hx)
    have hl : (0 : ℝ) ≤ (beta A t x : ℝ) := Nat.cast_nonneg _
    dsimp [q]
    constructor <;> linarith
  have hAlphaSum :
      (∑ x ∈ A, (alpha A t x : ℝ)) = (r4 A t : ℝ) := by
    exact_mod_cast (alpha_sum A t)
  have hBetaSum :
      (∑ x ∈ A, (beta A t x : ℝ)) = (r4 A t : ℝ) := by
    exact_mod_cast (beta_sum A t)
  have hpMass : (∑ x ∈ A, p x) = (r4 A t : ℝ) / 2 := by
    dsimp [p]
    calc
      (∑ x ∈ A, (alpha A t x : ℝ) / 2) =
          (∑ x ∈ A, (alpha A t x : ℝ)) / 2 := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      _ = _ := by rw [hAlphaSum]
  have hqMass : (∑ x ∈ A, q x) = (r4 A t : ℝ) / 2 := by
    dsimp [q]
    calc
      (∑ x ∈ A, (beta A t x : ℝ) / 2) =
          (∑ x ∈ A, (beta A t x : ℝ)) / 2 := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      _ = _ := by rw [hBetaSum]
  have hmoment :
      (∑ x ∈ A, (x : ℝ) * p x) - (∑ x ∈ A, (x : ℝ) * q x) =
        (t : ℝ) * ((r4 A t : ℝ) / 2) / 2 := by
    dsimp [p, q]
    have hAlphaHalf :
        (∑ x ∈ A, (x : ℝ) * ((alpha A t x : ℝ) / 2)) =
          (∑ x ∈ A, (x : ℝ) * (alpha A t x : ℝ)) / 2 := by
      simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    have hBetaHalf :
        (∑ x ∈ A, (x : ℝ) * ((beta A t x : ℝ) / 2)) =
          (∑ x ∈ A, (x : ℝ) * (beta A t x : ℝ)) / 2 := by
      simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    rw [hAlphaHalf, hBetaHalf]
    nlinarith only [marginal_moment_identity A t]
  have hbound :=
    W34WeightedInterval.signedMoment_mass_bound
      A (fun x : ℕ => (x : ℝ)) p q L U
      ((r4 A t : ℝ) / 2) (t : ℝ)
      hpos hp hq hpMass hqMass hmoment
  nlinarith only [hbound]

end W34R4Interval
