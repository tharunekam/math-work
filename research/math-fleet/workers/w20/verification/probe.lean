import Mathlib

open scoped BigOperators

section

open scoped BigOperators

namespace FleetGapAfter383

theorem prod_id_le_prod_succ (S : Finset ℕ) :
    (∏ s ∈ S, s) ≤ ∏ s ∈ S, (s + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact Nat.mul_le_mul (Nat.le_succ a) ih

theorem scalar_gap (P A B r : ℕ) (hP : 0 < P) (hB : 0 < B) (hBA : B ≤ A)
    (heq : (1048576 * P + 1) * (49152 * (r + 1) * A) =
      P * (51664184073 * r * B)) : 414 ≤ r := by
  have hN : 0 < P * B := Nat.mul_pos hP hB
  have hbound : P * B * (51539607552 * (r + 1)) ≤
      P * B * (51664184073 * r) := by
    calc
      P * B * (51539607552 * (r + 1)) =
          (1048576 * P) * (49152 * (r + 1) * B) := by ring
      _ ≤ (1048576 * P) * (49152 * (r + 1) * A) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBA)
      _ ≤ (1048576 * P + 1) * (49152 * (r + 1) * A) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = P * B * (51664184073 * r) := by rw [heq]; ring
  by_contra hbad
  have hr : r ≤ 413 := by omega
  have hcoeff : 51664184073 * r < 51539607552 * (r + 1) := by omega
  have hstrict := Nat.mul_lt_mul_of_pos_left hcoeff hN
  omega

theorem gap_after_383 (p : ℕ) (R : Finset ℕ) (hp : 20 ≤ p)
    (hR : ∀ r ∈ R, 0 < r) (h127 : 127 ∈ R) (h383 : 383 ∈ R)
    (heq : (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ s ∈ R, s)) :
    ∀ r ∈ R, r ≠ 127 → r ≠ 383 → 414 ≤ r := by
  classical
  intro r hr hr127 hr383
  let T : Finset ℕ := ((R.erase 127).erase 383).erase r
  let A : ℕ := ∏ s ∈ T, (s + 1)
  let B : ℕ := ∏ s ∈ T, s
  let P : ℕ := 2 ^ (p - 20)
  have h383e : 383 ∈ R.erase 127 := by simp [h383]
  have hre : r ∈ (R.erase 127).erase 383 := by simp [hr, hr127, hr383]
  have hT : T ⊆ R := by
    intro s hs
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
  have hB : 0 < B := by
    dsimp [B]
    exact Finset.prod_pos (fun s hs => hR s (hT hs))
  have hP : 0 < P := by dsimp [P]; positivity
  have hBA : B ≤ A := prod_id_le_prod_succ T
  have hL : (∏ s ∈ R, (s + 1)) = 49152 * (r + 1) * A := by
    rw [← Finset.mul_prod_erase R (fun s : ℕ => s + 1) h127,
      ← Finset.mul_prod_erase (R.erase 127) (fun s : ℕ => s + 1) h383e,
      ← Finset.mul_prod_erase ((R.erase 127).erase 383) (fun s : ℕ => s + 1) hre]
    dsimp [A, T]
    ring
  have hN : (∏ s ∈ R, s) = 48641 * r * B := by
    rw [← Finset.mul_prod_erase R (fun s : ℕ => s) h127,
      ← Finset.mul_prod_erase (R.erase 127) (fun s : ℕ => s) h383e,
      ← Finset.mul_prod_erase ((R.erase 127).erase 383) (fun s : ℕ => s) hre]
    dsimp [B, T]
    ring
  have hpow : 2 ^ p = 1048576 * P := by
    calc
      2 ^ p = 2 ^ ((p - 20) + 20) := by congr 1; omega
      _ = 2 ^ (p - 20) * 2 ^ 20 := pow_add _ _ _
      _ = 1048576 * P := by dsimp [P]; ring
  have hscalar : (1048576 * P + 1) * (49152 * (r + 1) * A) =
      P * (51664184073 * r * B) := by
    calc
      (1048576 * P + 1) * (49152 * (r + 1) * A) =
          (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) := by rw [hpow, hL]
      _ = 2 ^ (p - 20) * 1062153 * (∏ s ∈ R, s) := heq
      _ = P * (51664184073 * r * B) := by rw [hN]; dsimp [P]; ring
  exact scalar_gap P A B r hP hB hBA hscalar

end FleetGapAfter383

end

section

open scoped BigOperators

namespace FleetRefinedForest

/-- Removing a distinguished terminal costs at most C, including when the
    distinguished vertex was not terminal. -/
theorem weighted_erase_cap (E : Finset ℕ) (z : ℕ) (f : ℕ → ℚ) (C : ℚ)
    (nonneg : ∀ r ∈ E, 0 ≤ f r) (one : 1 ≤ C) (cap : f z ≤ C) :
    (∏ r ∈ E, f r) ≤ C * (∏ r ∈ E.erase z, f r) := by
  classical
  by_cases hz : z ∈ E
  · rw [← Finset.mul_prod_erase E f hz]
    exact mul_le_mul_of_nonneg_right cap
      (Finset.prod_nonneg (fun r hr => nonneg r (Finset.mem_of_mem_erase hr)))
  · have erase : E.erase z = E := by
      ext r
      constructor
      · exact Finset.mem_of_mem_erase
      · intro hr
        exact Finset.mem_erase.mpr ⟨fun eq => hz (eq ▸ hr), hr⟩
    rw [erase]
    calc
      (∏ r ∈ E, f r) = 1 * (∏ r ∈ E, f r) := by ring
      _ ≤ C * (∏ r ∈ E, f r) :=
        mul_le_mul_of_nonneg_right one (Finset.prod_nonneg nonneg)

/-- The refined charge never exceeds the original terminal charge. In particular
    this bounds the reserved large seed's charge by (z+1)/(z-1). -/
theorem refined_charge_le (r g : ℕ) (hr : 1 < r) (growth : 2 * r ≤ g + 1) :
    (((r : ℚ) + 1) / r) * (((g : ℚ) + 1) / ((g : ℚ) - 1)) ≤
      ((r : ℚ) + 1) / ((r : ℚ) - 1) := by
  have rr : (1 : ℚ) < r := by exact_mod_cast hr
  have gr : 2 * (r : ℚ) ≤ (g : ℚ) + 1 := by exact_mod_cast growth
  have gg : (1 : ℚ) < g := by linarith
  have wbound : ((g : ℚ) + 1) / ((g : ℚ) - 1) ≤ (r : ℚ) / ((r : ℚ) - 1) := by
    apply (div_le_div_iff₀ (by linarith : 0 < (g : ℚ) - 1)
      (by linarith : 0 < (r : ℚ) - 1)).mpr
    nlinarith
  calc
    (((r : ℚ) + 1) / r) * (((g : ℚ) + 1) / ((g : ℚ) - 1)) ≤
        (((r : ℚ) + 1) / r) * ((r : ℚ) / ((r : ℚ) - 1)) :=
      mul_le_mul_of_nonneg_left wbound (by positivity)
    _ = ((r : ℚ) + 1) / ((r : ℚ) - 1) := by
      have nz : (r : ℚ) ≠ 0 := by linarith
      have nz1 : (r : ℚ) - 1 ≠ 0 := by linarith
      field_simp


theorem weighted_leaf_product (T E : Finset ℕ) (sub : E ⊆ T)
    (u w : ℕ → ℚ) (positive : ∀ r ∈ T, 0 < u r)
    (available : ∀ r ∈ T, 1 ≤ w r)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i + 1)
    (unique : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T,
      r ∣ i + 1 → r ∣ j + 1 → i = j)
    (step : ∀ r ∈ T, ∀ i ∈ T, r ∣ i + 1 → u i * w i ≤ w r) :
    (∏ r ∈ T, u r) ≤ ∏ r ∈ E, (u r * w r) := by
  classical
  let I := T \ E
  let v := fun r => u r * w r
  choose! f hf using child
  have inj : Set.InjOn f (I : Set ℕ) := by
    intro i hi j hj same
    exact unique _ (hf i hi).1 _ (Finset.mem_sdiff.mp hi).1
      _ (Finset.mem_sdiff.mp hj).1 (hf i hi).2 (same ▸ (hf j hj).2)
  have inc : I.image f ⊆ T := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact (hf i hi).1
  have vpos {r : ℕ} (hr : r ∈ T) : 0 < v r :=
    mul_pos (positive r hr) (zero_lt_one.trans_le (available r hr))
  have bound (i : ℕ) (hi : i ∈ I) : v i ≤ w (f i) :=
    step _ (hf i hi).1 _ (Finset.mem_sdiff.mp hi).1 (hf i hi).2
  have paid : (∏ i ∈ I, v i) ≤ ∏ r ∈ T, w r := by
    calc
      (∏ i ∈ I, v i) ≤ ∏ i ∈ I, w (f i) :=
        Finset.prod_le_prod
          (fun i hi => (vpos (Finset.mem_sdiff.mp hi).1).le) bound
      _ = ∏ r ∈ I.image f, w r := (Finset.prod_image inj).symm
      _ ≤ ∏ r ∈ T, w r :=
        Finset.prod_le_prod_of_subset_of_one_le inc
          (fun r hr => zero_le_one.trans (available r (inc hr)))
          (fun r hr _ => available r hr)
  have identity : (∏ r ∈ T, w r) * (∏ r ∈ T, u r) = ∏ r ∈ T, v r := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun r _ => by dsimp [v]; ring)
  have unonneg : 0 ≤ ∏ r ∈ T, u r :=
    Finset.prod_nonneg (fun r hr => (positive r hr).le)
  have total := mul_le_mul_of_nonneg_right paid unonneg
  rw [identity] at total
  have split : (∏ r ∈ I, v r) * (∏ r ∈ E, v r) = ∏ r ∈ T, v r :=
    Finset.prod_sdiff sub
  rw [← split] at total
  have ipos : 0 < ∏ r ∈ I, v r :=
    Finset.prod_pos (fun r hr => vpos (Finset.mem_sdiff.mp hr).1)
  exact le_of_mul_le_mul_left total ipos

/-- A certified lower bound g(r) for the first possible prime parent gives the
    refined terminal charge ((r+1)/r) * ((g(r)+1)/(g(r)-1)). -/
theorem refined_leaf_product (T E : Finset ℕ) (sub : E ⊆ T)
    (large : ∀ r ∈ T, 1 < r)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i + 1)
    (unique : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T,
      r ∣ i + 1 → r ∣ j + 1 → i = j)
    (g : ℕ → ℕ)
    (growth : ∀ r ∈ T, 2 * r ≤ g r + 1)
    (first : ∀ r ∈ T, ∀ i ∈ T, r ∣ i + 1 → g r ≤ i) :
    (∏ r ∈ T, (((r : ℚ) + 1) / r)) ≤
      ∏ r ∈ E, ((((r : ℚ) + 1) / r) *
        (((g r : ℚ) + 1) / ((g r : ℚ) - 1))) := by
  let u := fun r : ℕ => ((r : ℚ) + 1) / r
  let w := fun r : ℕ => ((g r : ℚ) + 1) / ((g r : ℚ) - 1)
  have pos {r : ℕ} (hr : r ∈ T) : (1 : ℚ) < r := by exact_mod_cast large r hr
  have lower {r : ℕ} (hr : r ∈ T) : 2 * (r : ℚ) ≤ (g r : ℚ) + 1 := by
    exact_mod_cast growth r hr
  have gpos {r : ℕ} (hr : r ∈ T) : (1 : ℚ) < g r := by
    have := pos hr
    have := lower hr
    linarith
  have upos (r : ℕ) (hr : r ∈ T) : 0 < u r := by
    have := pos hr
    dsimp [u]
    apply div_pos <;> linarith
  have wone (r : ℕ) (hr : r ∈ T) : 1 ≤ w r := by
    have := gpos hr
    dsimp [w]
    exact (le_div_iff₀ (by linarith : 0 < (g r : ℚ) - 1)).mpr (by linarith)
  have wbound {r : ℕ} (hr : r ∈ T) : w r ≤ (r : ℚ) / ((r : ℚ) - 1) := by
    have rr := pos hr
    have gg := gpos hr
    have gr := lower hr
    dsimp [w]
    apply (div_le_div_iff₀ (by linarith : 0 < (g r : ℚ) - 1)
      (by linarith : 0 < (r : ℚ) - 1)).mpr
    nlinarith
  have step (r : ℕ) (hr : r ∈ T) (i : ℕ) (hi : i ∈ T)
      (edge : r ∣ i + 1) : u i * w i ≤ w r := by
    have ii := pos hi
    have gg := gpos hr
    have gi : (g r : ℚ) ≤ i := by exact_mod_cast first r hr i hi edge
    calc
      u i * w i ≤ u i * ((i : ℚ) / ((i : ℚ) - 1)) :=
        mul_le_mul_of_nonneg_left (wbound hi) (upos i hi).le
      _ = ((i : ℚ) + 1) / ((i : ℚ) - 1) := by
        have nz : (i : ℚ) ≠ 0 := by linarith
        have nz1 : (i : ℚ) - 1 ≠ 0 := by linarith
        dsimp [u]
        field_simp
      _ ≤ w r := by
        dsimp [w]
        apply (div_le_div_iff₀ (by linarith : 0 < (i : ℚ) - 1)
          (by linarith : 0 < (g r : ℚ) - 1)).mpr
        nlinarith
  exact weighted_leaf_product T E sub u w upos wone child unique step

end FleetRefinedForest

end

section

open scoped BigOperators

namespace FleetReservedTerminalBudget

/-- Reserving a factor of three from one specified successor is valid even when
    that successor is not terminal. The reserved vertex must be absent from E. -/
theorem reserved_terminal_budget (R E : Finset ℕ) (sub : E ⊆ R)
    (p v c z : ℕ) (hz : z ∈ R) (hzE : z ∉ E)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (pr : ∀ r ∈ R, r.Prime ∧ 3 < r)
    (terminal : ∀ x ∈ E, ∀ r ∈ R, ¬ r ∣ x + 1)
    (bal : (2 ^ p + 1) * (∏ x ∈ R, (x + 1)) =
      2 ^ (p - v) * c * (∏ r ∈ R, r)) :
    (9 * (∏ x ∈ E, (x + 1))) ∣ 2 ^ (p - v) * c := by
  classical
  have insub : insert z E ⊆ R := Finset.insert_subset hz sub
  have spend : 3 * (∏ x ∈ E, (x + 1)) ∣ ∏ x ∈ R, (x + 1) := by
    have whole := Finset.prod_dvd_prod_of_subset (insert z E) R
      (fun x : ℕ => x + 1) insub
    rw [Finset.prod_insert hzE] at whole
    exact (Nat.mul_dvd_mul reserve (dvd_refl _)).trans whole
  have div0 : (3 * (3 * (∏ x ∈ E, (x + 1)))) ∣
      (2 ^ p + 1) * (∏ x ∈ R, (x + 1)) := Nat.mul_dvd_mul seed spend
  have div : (9 * (∏ x ∈ E, (x + 1))) ∣
      (2 ^ p + 1) * (∏ x ∈ R, (x + 1)) := by
    convert div0 using 1; ring
  rw [bal] at div
  have co : (9 * (∏ x ∈ E, (x + 1))).Coprime (∏ r ∈ R, r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    have rp := (pr r hr).1
    have rt := (pr r hr).2
    have c3 : (3 : ℕ).Coprime r :=
      (Nat.coprime_primes Nat.prime_three rp).mpr (by omega)
    apply Nat.Coprime.mul_left
    · change (3 ^ 2).Coprime r
      exact c3.pow_left 2
    · apply Nat.Coprime.prod_left
      intro x hx
      exact (rp.coprime_iff_not_dvd.mpr (terminal x hx r hr)).symm
  exact co.dvd_of_dvd_mul_right div

def charge (r : ℕ) : ℚ := ((r : ℚ) + 1) / ((r : ℚ) - 1)

theorem charge_one_le {r : ℕ} (hr : 1 < r) : 1 ≤ charge r := by
  have h : (1 : ℚ) < r := by exact_mod_cast hr
  dsimp [charge]
  exact (le_div_iff₀ (by linarith : 0 < (r : ℚ) - 1)).mpr (by linarith)

theorem charge_nonneg {r : ℕ} (hr : 1 < r) : 0 ≤ charge r :=
  zero_le_one.trans (charge_one_le hr)

theorem charge_antitone {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    charge b ≤ charge a := by
  have haq : (1 : ℚ) < a := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ b := by exact_mod_cast hab
  dsimp [charge]
  apply (div_le_div_iff₀ (by linarith : 0 < (b : ℚ) - 1)
    (by linarith : 0 < (a : ℚ) - 1)).mpr
  nlinarith

/-- A seed z with 2p dividing z-1 has a negligible charge for large p. -/
theorem seed_charge_bound {p z : ℕ} (hp : 0 < p) (hz : 2 * p + 1 ≤ z) :
    charge z ≤ ((p : ℚ) + 1) / p := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hzq : 2 * (p : ℚ) + 1 ≤ z := by exact_mod_cast hz
  dsimp [charge]
  apply (div_le_div_iff₀ (by linarith : 0 < (z : ℚ) - 1) hpq).mpr
  nlinarith

/-- If at most k terminals remain beyond a cutoff, their charges admit this
    conservative upper bound. A separate integer certificate supplies k. -/
theorem charge_product_le_pow (E : Finset ℕ) (M k : ℕ) (hM : 1 < M)
    (cut : ∀ r ∈ E, M ≤ r) (card : E.card ≤ k) :
    (∏ r ∈ E, charge r) ≤ charge M ^ k := by
  calc
    (∏ r ∈ E, charge r) ≤ ∏ _r ∈ E, charge M :=
      Finset.prod_le_prod
        (fun r hr => charge_nonneg (lt_of_lt_of_le hM (cut r hr)))
        (fun r hr => charge_antitone hM (cut r hr))
    _ = charge M ^ E.card := by simp
    _ ≤ charge M ^ k := pow_le_pow_right₀ (charge_one_le hM) card

/-- Interface for a finite terminal knapsack certificate: bound the small
    terminals by B and count the remaining terminals. This lemma deliberately
    leaves the finite certificate and token-count proof as explicit hypotheses. -/
theorem charge_knapsack_bound (E : Finset ℕ) (M k : ℕ) (B : ℚ)
    (hM : 1 < M) (large : ∀ r ∈ E, 1 < r)
    (small : (∏ r ∈ E.filter (fun r => r ≤ M), charge r) ≤ B)
    (card : (E \ E.filter (fun r => r ≤ M)).card ≤ k) :
    (∏ r ∈ E, charge r) ≤ B * charge M ^ k := by
  classical
  let S := E.filter (fun r => r ≤ M)
  have sub : S ⊆ E := Finset.filter_subset _ _
  have cut : ∀ r ∈ E \ S, M ≤ r := by
    intro r hr
    obtain ⟨hrE, hrS⟩ := Finset.mem_sdiff.mp hr
    have notle : ¬ r ≤ M := by
      intro h
      exact hrS (Finset.mem_filter.mpr ⟨hrE, h⟩)
    omega
  have tail := charge_product_le_pow (E \ S) M k hM cut card
  have nonneg : 0 ≤ ∏ r ∈ S, charge r :=
    Finset.prod_nonneg (fun r hr => charge_nonneg (large r (sub hr)))
  calc
    (∏ r ∈ E, charge r) =
        (∏ r ∈ E \ S, charge r) * (∏ r ∈ S, charge r) :=
      (Finset.prod_sdiff sub).symm
    _ ≤ charge M ^ k * B :=
      mul_le_mul tail small nonneg (pow_nonneg (charge_nonneg hM) k)
    _ = B * charge M ^ k := by ring

/-- Removing z from a terminal product costs at most its single terminal charge,
    whether or not z was terminal. This avoids counting its factor three twice. -/
theorem terminal_charge_erase_le (E : Finset ℕ) (z : ℕ)
    (large : ∀ r ∈ E, 1 < r) (hz : 1 < z) :
    (∏ r ∈ E, charge r) ≤ charge z * (∏ r ∈ E.erase z, charge r) := by
  classical
  by_cases hzE : z ∈ E
  · exact le_of_eq (Finset.mul_prod_erase E charge hzE).symm
  · have erase : E.erase z = E := by
      ext r
      constructor
      · exact Finset.mem_of_mem_erase
      · intro hr
        exact Finset.mem_erase.mpr ⟨fun eq => hzE (eq ▸ hr), hr⟩
    rw [erase]
    calc
      (∏ r ∈ E, charge r) = 1 * (∏ r ∈ E, charge r) := by ring
      _ ≤ charge z * (∏ r ∈ E, charge r) :=
        mul_le_mul_of_nonneg_right (charge_one_le hz)
          (Finset.prod_nonneg (fun r hr => charge_nonneg (large r hr)))

end FleetReservedTerminalBudget

end

section

open scoped BigOperators

namespace FleetTerminalTokenCount

/-- An odd prime's total valuation in terminal successors is bounded by its
    valuation in the fixed odd numerator; powers of two contribute nothing. -/
theorem odd_prime_budget (E : Finset ℕ) (k D q : ℕ)
    (hD : D ≠ 0) (hq : q.Prime) (hq2 : q ≠ 2)
    (budget : (∏ r ∈ E, (r + 1)) ∣ 2 ^ k * D) :
    (∑ r ∈ E, (r + 1).factorization q) ≤ D.factorization q := by
  have hprod : (∏ r ∈ E, (r + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r _ => Nat.succ_ne_zero r)
  have hpow : (2 : ℕ) ^ k ≠ 0 := by positivity
  have h := (Nat.factorization_prime_le_iff_dvd hprod (mul_ne_zero hpow hD)).mpr
    budget q hq
  rw [Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero r),
    Nat.factorization_mul hpow hD, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply] at h
  simpa [Ne.symm hq2] using h

/-- A terminal using at least one odd token counts against the total token
    multiplicity, including multiplicity of three. Pure powers of two must be
    handled separately and are intentionally excluded by the `uses` hypothesis. -/
theorem card_le_odd_token_budget (E Q : Finset ℕ) (k D : ℕ)
    (hD : D ≠ 0)
    (primes : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (uses : ∀ r ∈ E, ∃ q ∈ Q, q ∣ r + 1)
    (budget : (∏ r ∈ E, (r + 1)) ∣ 2 ^ k * D) :
    E.card ≤ ∑ q ∈ Q, D.factorization q := by
  classical
  have one (r : ℕ) (hr : r ∈ E) :
      1 ≤ ∑ q ∈ Q, (r + 1).factorization q := by
    obtain ⟨q, hq, hd⟩ := uses r hr
    have lower := (primes q hq).1.factorization_pos_of_dvd
      (Nat.succ_ne_zero r) hd
    change 0 < (r + 1).factorization q at lower
    have upper : (r + 1).factorization q ≤ ∑ t ∈ Q, (r + 1).factorization t :=
      Finset.single_le_sum (fun t _ => Nat.zero_le _) hq
    exact (Nat.succ_le_of_lt lower).trans upper
  calc
    E.card = ∑ _r ∈ E, 1 := by simp
    _ ≤ ∑ r ∈ E, ∑ q ∈ Q, (r + 1).factorization q := Finset.sum_le_sum one
    _ = ∑ q ∈ Q, ∑ r ∈ E, (r + 1).factorization q := Finset.sum_comm
    _ ≤ ∑ q ∈ Q, D.factorization q := Finset.sum_le_sum (fun q hq =>
      odd_prime_budget E k D q hD (primes q hq).1 (primes q hq).2 budget)

/-- Cancel the seed's factor three and the reserved successor's factor three. -/
theorem cancel_reserved_nine (E : Finset ℕ) (k D : ℕ)
    (budget : 9 * (∏ r ∈ E, (r + 1)) ∣ 2 ^ k * (9 * D)) :
    (∏ r ∈ E, (r + 1)) ∣ 2 ^ k * D := by
  apply Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 9)
  convert budget using 1; ring

end FleetTerminalTokenCount

end

section

open scoped BigOperators

namespace FleetPureTerminalTail

theorem reciprocal_charge_loss (M : Finset ℕ) (large : ∀ r ∈ M, 1 < r) :
    1 - (∏ r ∈ M, (((r : ℚ) - 1) / (r + 1))) ≤
      ∑ r ∈ M, 2 / ((r : ℚ) + 1) := by
  classical
  revert large
  induction M using Finset.induction_on with
  | empty => intro _; simp
  | @insert a M ha ih =>
    intro large
    have a1 : (1 : ℚ) < a := by exact_mod_cast large a (Finset.mem_insert_self a M)
    have rest : ∀ r ∈ M, 1 < r := fun r hr => large r (Finset.mem_insert_of_mem hr)
    have ih' := ih rest
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    let u := ∏ r ∈ M, (((r : ℚ) - 1) / (r + 1))
    have hu : u ≤ 1 := Finset.prod_le_one
      (fun r hr => by
        have rr : (1 : ℚ) < r := by exact_mod_cast rest r hr
        apply div_nonneg <;> linarith)
      (fun r _ => (div_le_one (by positivity)).mpr (by linarith))
    have rel : ((a : ℚ) - 1) / (a + 1) = 1 - 2 / (a + 1) := by
      field_simp; ring
    change 1 - ((a : ℚ) - 1) / (a + 1) * u ≤ _
    change 1 - u ≤ _ at ih'
    rw [rel]
    have pos : 0 ≤ 2 / ((a : ℚ) + 1) := by positivity
    nlinarith [mul_nonneg pos (sub_nonneg.mpr hu)]

/-- The exponent map is injective because its power determines r+1. Thus even
    allowing every integer exponent gives a geometric reciprocal bound. -/
theorem pure_reciprocal_tail (M : Finset ℕ) (A : ℕ)
    (powers : ∀ r ∈ M, ∃ e : ℕ, A ≤ e ∧ r + 1 = 2 ^ e) :
    (∑ r ∈ M, 2 / ((r : ℚ) + 1)) ≤ 4 / (2 : ℚ) ^ A := by
  classical
  choose! e he using powers
  let j := fun r => e r - A
  let K := M.image j
  have form {r : ℕ} (hr : r ∈ M) : r + 1 = 2 ^ A * 2 ^ (j r) := by
    have h := (he r hr).2
    have split : e r = A + j r := by dsimp [j]; have := (he r hr).1; omega
    rwa [split, pow_add] at h
  have inj : Set.InjOn j (M : Set ℕ) := by
    intro a ha b hb same
    have f := form ha
    rw [same, ← form hb] at f
    omega
  obtain ⟨N, sub⟩ := K.exists_nat_subset_range
  have geom (n : ℕ) : ∑ x ∈ Finset.range n, (1 / (2 : ℚ) ^ x) = 2 - 2 / 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring
  have g : (∑ x ∈ K, (1 / (2 : ℚ) ^ x)) ≤ 2 := by
    have u := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun x : ℕ => 1 / (2 : ℚ) ^ x) sub (fun _ _ _ => by positivity)
    rw [geom] at u
    exact u.trans (sub_le_self _ (by positivity))
  have ident : (∑ r ∈ M, 2 / ((r : ℚ) + 1)) =
      (2 / (2 : ℚ) ^ A) * (∑ x ∈ K, 1 / (2 : ℚ) ^ x) := by
    rw [Finset.mul_sum]
    change _ = ∑ x ∈ M.image j, (2 / (2 : ℚ) ^ A) * (1 / (2 : ℚ) ^ x)
    rw [Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro r hr
    have f : (r : ℚ) + 1 = (2 : ℚ) ^ A * 2 ^ (j r) := by exact_mod_cast form hr
    rw [f]
    ring
  rw [ident]
  calc
    (2 / (2 : ℚ) ^ A) * (∑ x ∈ K, 1 / (2 : ℚ) ^ x) ≤
        (2 / (2 : ℚ) ^ A) * 2 := mul_le_mul_of_nonneg_left g (by positivity)
    _ = 4 / (2 : ℚ) ^ A := by ring

/-- A universal multiplicative cap for every finite collection of pure terminal
    successors whose exponents are at least A. No primality test is needed. -/
theorem pure_charge_tail (M : Finset ℕ) (A : ℕ) (hA : 3 ≤ A)
    (powers : ∀ r ∈ M, ∃ e : ℕ, A ≤ e ∧ r + 1 = 2 ^ e) :
    (∏ r ∈ M, (((r : ℚ) + 1) / ((r : ℚ) - 1))) ≤
      (2 : ℚ) ^ A / ((2 : ℚ) ^ A - 4) := by
  have large : ∀ r ∈ M, 1 < r := by
    intro r hr
    obtain ⟨e, he, eq⟩ := powers r hr
    have lo := Nat.pow_le_pow_right (by decide : 0 < 2) (hA.trans he)
    norm_num at lo
    omega
  have loss := (reciprocal_charge_loss M large).trans (pure_reciprocal_tail M A powers)
  let P := ∏ r ∈ M, (((r : ℚ) + 1) / ((r : ℚ) - 1))
  have positive : 0 < P := by
    apply Finset.prod_pos
    intro r hr
    have rr : (1 : ℚ) < r := by exact_mod_cast large r hr
    apply div_pos <;> linarith
  have invert : (∏ r ∈ M, (((r : ℚ) - 1) / (r + 1))) * P = 1 := by
    dsimp [P]
    rw [← Finset.prod_mul_distrib]
    have each : ∀ r ∈ M,
        (((r : ℚ) - 1) / (r + 1)) * (((r : ℚ) + 1) / ((r : ℚ) - 1)) = 1 := by
      intro r hr
      have rr : (1 : ℚ) < r := by exact_mod_cast large r hr
      have nz1 : (r : ℚ) - 1 ≠ 0 := by linarith
      have nz2 : (r : ℚ) + 1 ≠ 0 := by linarith
      field_simp
    rw [Finset.prod_congr rfl each]
    simp
  have bound : (1 - 4 / (2 : ℚ) ^ A) * P ≤ 1 := by
    have lower : 1 - 4 / (2 : ℚ) ^ A ≤
        ∏ r ∈ M, (((r : ℚ) - 1) / (r + 1)) := by linarith
    have h := mul_le_mul_of_nonneg_right lower positive.le
    rwa [invert] at h
  have lo : (8 : ℚ) ≤ 2 ^ A := by
    calc
      (8 : ℚ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ A := pow_le_pow_right₀ (by norm_num) hA
  have cancel : (2 : ℚ) ^ A * (1 - 4 / (2 : ℚ) ^ A) = (2 : ℚ) ^ A - 4 := by
    field_simp
  have scaled := mul_le_mul_of_nonneg_left bound (by positivity : (0 : ℚ) ≤ 2 ^ A)
  rw [← mul_assoc, cancel, mul_one] at scaled
  apply (le_div_iff₀ (by linarith : (0 : ℚ) < 2 ^ A - 4)).mpr
  simpa only [mul_comm] using scaled

end FleetPureTerminalTail

end

section

open scoped BigOperators

namespace FleetResidualStep

/-- Remove a selected support prime while preserving the exact balance.
    The factor d is the selected successor's odd part; no approximation is used. -/
theorem erase_balance (p v a d b r : ℕ) (R : Finset ℕ)
    (hd : 0 < d) (hvp : v + a ≤ p) (hr : r ∈ R)
    (hsucc : r + 1 = 2 ^ a * d)
    (bal : (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) =
      2 ^ (p - v) * (d * b) * (∏ s ∈ R, s)) :
    (2 ^ p + 1) * (∏ s ∈ R.erase r, (s + 1)) =
      2 ^ (p - (v + a)) * (b * r) * (∏ s ∈ R.erase r, s) := by
  classical
  have exp : p - v = a + (p - (v + a)) := by omega
  rw [← Finset.mul_prod_erase R (fun s : ℕ => s + 1) hr,
    ← Finset.mul_prod_erase R (fun s : ℕ => s) hr,
    hsucc, exp, pow_add] at bal
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity : 0 < 2 ^ a) hd)
  calc
    (2 ^ a * d) * ((2 ^ p + 1) * (∏ s ∈ R.erase r, (s + 1))) =
        (2 ^ p + 1) * ((2 ^ a * d) * (∏ s ∈ R.erase r, (s + 1))) := by ring
    _ = (2 ^ a * 2 ^ (p - (v + a))) * (d * b) *
        (r * (∏ s ∈ R.erase r, s)) := bal
    _ = (2 ^ a * d) * (2 ^ (p - (v + a)) * (b * r) *
        (∏ s ∈ R.erase r, s)) := by ring

/-- A remaining prime does not divide the updated fixed numerator. -/
theorem erase_regular (R : Finset ℕ) (D d b r : ℕ)
    (hD : D = d * b) (hr : r ∈ R)
    (pr : ∀ s ∈ R, s.Prime ∧ ¬ s ∣ D) :
    ∀ s ∈ R.erase r, s.Prime ∧ ¬ s ∣ b * r := by
  intro s hs
  obtain ⟨hsr, hsR⟩ := Finset.mem_erase.mp hs
  obtain ⟨sp, snD⟩ := pr s hsR
  refine ⟨sp, ?_⟩
  intro h
  rcases sp.dvd_mul.mp h with hb | hrdiv
  · exact snD (hD.symm ▸ dvd_mul_of_dvd_right hb d)
  · exact hsr ((Nat.prime_dvd_prime_iff_eq sp (pr r hr).1).mp hrdiv)

/-- The exact rational Euler product supplied by a positive natural balance. -/
theorem ratio_identity (p v c : ℕ) (R : Finset ℕ)
    (hv : v ≤ p) (pos : ∀ r ∈ R, 0 < r)
    (bal : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - v) * c * (∏ r ∈ R, r)) :
    (∏ r ∈ R, (((r : ℚ) + 1) / r)) =
      ((2 : ℚ) ^ p / (2 ^ p + 1)) * ((c : ℚ) / 2 ^ v) := by
  have power : (2 : ℚ) ^ (p - v) * 2 ^ v = 2 ^ p := by
    rw [← pow_add, Nat.sub_add_cancel hv]
  have mass : ((2 : ℚ) ^ p + 1) * (∏ r ∈ R, ((r : ℚ) + 1)) =
      (2 : ℚ) ^ (p - v) * c * (∏ r ∈ R, (r : ℚ)) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) bal
    push_cast at h
    exact h
  have live : 0 < ∏ r ∈ R, (r : ℚ) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast pos r hr)
  rw [Finset.prod_div_distrib]
  calc
    (∏ r ∈ R, ((r : ℚ) + 1)) / (∏ r ∈ R, (r : ℚ)) =
        ((2 : ℚ) ^ (p - v) * c) / (2 ^ p + 1) := by
      apply (div_eq_div_iff live.ne' (by positivity)).mpr
      linarith only [mass]
    _ = ((2 : ℚ) ^ p / (2 ^ p + 1)) * ((c : ℚ) / 2 ^ v) := by
      rw [← power]
      field_simp

/-- A fixed rational lower bound, with its full dependence on the exponent. -/
theorem ratio_lower (K p v c : ℕ) (R : Finset ℕ)
    (hp : K < p) (hv : v ≤ p) (hc : 0 < c)
    (pos : ∀ r ∈ R, 0 < r)
    (bal : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - v) * c * (∏ r ∈ R, r)) :
    ((2 : ℚ) ^ K / (2 ^ K + 1)) * ((c : ℚ) / 2 ^ v) <
      ∏ r ∈ R, (((r : ℚ) + 1) / r) := by
  rw [ratio_identity p v c R hv pos bal]
  have powers : (2 : ℚ) ^ K < 2 ^ p := pow_lt_pow_right₀ (by norm_num) hp
  have frac : (2 : ℚ) ^ K / (2 ^ K + 1) < 2 ^ p / (2 ^ p + 1) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  exact mul_lt_mul_of_pos_right frac (by positivity)

end FleetResidualStep

end

section

open scoped BigOperators

namespace FleetOddTerminalCost

def oddCost (r : ℕ) : ℕ := (r + 1) / 2 ^ (r + 1).factorization 2

theorem oddCost_pos (r : ℕ) : 0 < oddCost r :=
  Nat.ordCompl_pos 2 (Nat.succ_ne_zero r)

theorem oddCost_dvd (r : ℕ) : oddCost r ∣ r + 1 :=
  Nat.ordCompl_dvd (r + 1) 2

theorem oddCost_coprime_two (r : ℕ) : (oddCost r).Coprime 2 :=
  (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero r)).symm

theorem oddCost_eq_one_iff (r : ℕ) : oddCost r = 1 ↔ ∃ e : ℕ, r + 1 = 2 ^ e := by
  constructor
  · intro h
    refine ⟨(r + 1).factorization 2, ?_⟩
    have eq := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
    change 2 ^ (r + 1).factorization 2 * oddCost r = r + 1 at eq
    simpa only [h, mul_one] using eq.symm
  · rintro ⟨e, he⟩
    dsimp [oddCost]
    rw [he]
    exact Nat.ordCompl_self_pow Nat.prime_two

theorem oddCost_gt_one (r : ℕ) (nonpure : ¬ ∃ e : ℕ, r + 1 = 2 ^ e) :
    1 < oddCost r := by
  have pos := oddCost_pos r
  have ne : oddCost r ≠ 1 := fun h => nonpure ((oddCost_eq_one_iff r).mp h)
  omega

/-- Successors with the same odd part are separated by a factor of at least two. -/
theorem dyadic_spacing (r0 r a b d : ℕ) (lt : r0 < r)
    (form0 : r0 + 1 = 2 ^ a * d) (form : r + 1 = 2 ^ b * d) :
    2 * r0 + 1 ≤ r := by
  have ab : a < b := by
    by_contra bad
    have ba : b ≤ a := by omega
    have powers := Nat.pow_le_pow_right (by decide : 0 < 2) ba
    have products := Nat.mul_le_mul_right d powers
    rw [← form, ← form0] at products
    omega
  have powers := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt ab)
  have twice : 2 * (r0 + 1) ≤ r + 1 := by
    calc
      2 * (r0 + 1) = 2 ^ (a + 1) * d := by rw [form0, pow_succ]; ring
      _ ≤ 2 ^ b * d := Nat.mul_le_mul_right d powers
      _ = r + 1 := form.symm
  omega

theorem same_cost_spacing (r0 r : ℕ) (lt : r0 < r)
    (same : oddCost r = oddCost r0) : 2 * r0 + 1 ≤ r := by
  apply dyadic_spacing r0 r ((r0 + 1).factorization 2)
    ((r + 1).factorization 2) (oddCost r0) lt
  · exact (Nat.ordProj_mul_ordCompl_eq_self (r0 + 1) 2).symm
  · have eq := (Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2).symm
    change r + 1 = 2 ^ (r + 1).factorization 2 * oddCost r at eq
    simpa only [same] using eq

/-- The generic charge of every later prime of a fixed odd cost is already
    bounded by the first prime's Euler factor, and hence by its refined charge. -/
theorem later_same_cost_charge_le (r0 r : ℕ) (hr0 : 1 < r0) (lt : r0 < r)
    (same : oddCost r = oddCost r0) :
    ((r : ℚ) + 1) / ((r : ℚ) - 1) ≤ ((r0 : ℚ) + 1) / r0 := by
  have gap : 2 * (r0 : ℚ) + 1 ≤ r := by exact_mod_cast same_cost_spacing r0 r lt same
  have rr0 : (1 : ℚ) < r0 := by exact_mod_cast hr0
  apply (div_le_div_iff₀ (by linarith : 0 < (r : ℚ) - 1)
    (by linarith : 0 < (r0 : ℚ))).mpr
  nlinarith

/-- Prime-free conversion of the successor divisibility budget to an odd-cost
    product budget, suitable for the scalar knapsack certificate. -/
theorem odd_cost_product_dvd (E : Finset ℕ) (k D : ℕ)
    (budget : (∏ r ∈ E, (r + 1)) ∣ 2 ^ k * D) :
    (∏ r ∈ E, oddCost r) ∣ D := by
  have co : (∏ r ∈ E, oddCost r).Coprime 2 := by
    apply Nat.Coprime.prod_left
    intro r _
    exact oddCost_coprime_two r
  have pointwise : ∀ F : Finset ℕ,
      (∏ r ∈ F, oddCost r) ∣ ∏ r ∈ F, (r + 1) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact Nat.mul_dvd_mul (oddCost_dvd a) ih
  have div : (∏ r ∈ E, oddCost r) ∣ 2 ^ k * D :=
    (pointwise E).trans budget
  exact (co.pow_right k).dvd_of_dvd_mul_left div

end FleetOddTerminalCost

end

section

open scoped BigOperators

namespace FleetPrimeTokenCount

theorem prime_product_pos (ps : List ℕ) :
    (∀ p ∈ ps, p.Prime) → 0 < ps.prod := by
  induction ps with
  | nil => intro _; simp
  | cons p ps ih =>
    intro primes
    have hp := (primes p (by simp)).pos
    have rest := ih (fun q hq => primes q (by simp [hq]))
    exact Nat.mul_pos hp rest

/-- Every nontrivial cost contributes at least one prime factor, with multiplicity. -/
theorem card_le_primeFactors_product (E : Finset ℕ) (cost : ℕ → ℕ) :
    (∀ r ∈ E, 1 < cost r) →
      E.card ≤ (∏ r ∈ E, cost r).primeFactorsList.length := by
  classical
  induction E using Finset.induction_on with
  | empty => intro _; simp
  | @insert a E ha ih =>
    intro big
    have a1 : 1 < cost a := big a (Finset.mem_insert_self a E)
    have rest : ∀ r ∈ E, 1 < cost r := fun r hr => big r (Finset.mem_insert_of_mem hr)
    have ep : 0 < ∏ r ∈ E, cost r :=
      Finset.prod_pos (fun r hr => lt_trans Nat.zero_lt_one (rest r hr))
    have ap : 0 < cost a := by omega
    have alen : 0 < (cost a).primeFactorsList.length := by
      by_contra! zero
      have nil := List.length_eq_zero_iff.mp
        (show (cost a).primeFactorsList.length = 0 by omega)
      exact ((Nat.primeFactorsList_ne_nil (cost a)).mpr a1) nil
    have split := (Nat.perm_primeFactorsList_mul ap.ne' ep.ne').length_eq
    rw [List.length_append] at split
    have er := ih rest
    have total : E.card + 1 ≤ (cost a * (∏ r ∈ E, cost r)).primeFactorsList.length := by
      omega
    simpa [ha] using total

/-- A prime-token list gives the tail cardinality bound without evaluating the
    factorization of its possibly enormous product. Repeated tokens are allowed. -/
theorem card_le_prime_token_count (E : Finset ℕ) (cost : ℕ → ℕ) (ps : List ℕ)
    (primes : ∀ p ∈ ps, p.Prime) (big : ∀ r ∈ E, 1 < cost r)
    (budget : (∏ r ∈ E, cost r) ∣ ps.prod) : E.card ≤ ps.length := by
  have nonzero : ps.prod ≠ 0 := (prime_product_pos ps primes).ne'
  have sub := Nat.primeFactorsList_sublist_of_dvd budget nonzero
  have length := (Nat.primeFactorsList_unique (n := ps.prod) rfl primes).length_eq
  calc
    E.card ≤ (∏ r ∈ E, cost r).primeFactorsList.length :=
      card_le_primeFactors_product E cost big
    _ ≤ ps.prod.primeFactorsList.length := sub.length_le
    _ = ps.length := length.symm

end FleetPrimeTokenCount

end

section

namespace FleetDivisorEnumeration

/-- All subproducts, with repeated prime tokens permitted in the input. -/
def subproducts : List ℕ → Finset ℕ
  | [] => {1}
  | p :: ps => subproducts ps ∪ (subproducts ps).image (fun d => p * d)

theorem mem_subproducts_dvd (ps : List ℕ) {d : ℕ}
    (hd : d ∈ subproducts ps) : d ∣ ps.prod := by
  induction ps generalizing d with
  | nil => simpa [subproducts] using hd
  | cons p ps ih =>
    simp only [subproducts, Finset.mem_union] at hd
    rcases hd with hd | hd
    · exact dvd_mul_of_dvd_right (ih hd) p
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mul_dvd_mul_left p (ih ha)

/-- Primality of the tokens makes the finite subproduct list complete. -/
theorem dvd_mem_subproducts (ps : List ℕ)
    (primes : ∀ p ∈ ps, p.Prime) {d : ℕ} (hd : d ∣ ps.prod) :
    d ∈ subproducts ps := by
  induction ps generalizing d with
  | nil =>
    have hd1 : d = 1 := Nat.dvd_one.mp hd
    simp [subproducts, hd1]
  | cons p ps ih =>
    have pp := primes p (by simp)
    have rest : ∀ q ∈ ps, q.Prime := fun q hq => primes q (by simp [hq])
    change d ∣ p * ps.prod at hd
    by_cases hpd : p ∣ d
    · obtain ⟨a, rfl⟩ := hpd
      have ha : a ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left pp.pos hd
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨a, ih rest ha, rfl⟩
    · have co : d.Coprime p := (pp.coprime_iff_not_dvd.mpr hpd).symm
      have smaller : d ∣ ps.prod := co.dvd_of_dvd_mul_left hd
      exact Finset.mem_union_left _ (ih rest smaller)

/-- Binary extraction independent of a particular factorization API. -/
theorem exists_two_pow_mul_odd (n : ℕ) :
    0 < n → ∃ a d : ℕ, 0 < d ∧ Odd d ∧ n = 2 ^ a * d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases even : 2 ∣ n
    · obtain ⟨m, rfl⟩ := even
      have hm : 0 < m := by omega
      have smaller : m < 2 * m := by omega
      obtain ⟨a, d, hd, odd, eq⟩ := ih m smaller hm
      refine ⟨a + 1, d, hd, odd, ?_⟩
      rw [eq, pow_succ]
      ring
    · refine ⟨0, n, hn, ?_, by simp⟩
      exact Nat.odd_iff.mpr (by omega)

/-- The odd component of a divisor of a binary multiple divides the budget. -/
theorem odd_component_dvd {a d k D n : ℕ}
    (odd : Odd d) (form : n = 2 ^ a * d) (budget : n ∣ 2 ^ k * D) : d ∣ D := by
  have dn : d ∣ n := by rw [form]; exact dvd_mul_left d (2 ^ a)
  have total : d ∣ 2 ^ k * D := dn.trans budget
  exact ((Nat.coprime_two_right.mpr odd).pow_right k).dvd_of_dvd_mul_left total

/-- A power bound makes the exponent enumeration complete. -/
theorem exponent_lt_of_bound {a d n A : ℕ} (hd : 0 < d)
    (form : n = 2 ^ a * d) (bound : n < 2 ^ A) : a < A := by
  have power : 2 ^ a ≤ n := by
    rw [form]
    exact Nat.le_mul_of_pos_right _ hd
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (power.trans_lt bound)

end FleetDivisorEnumeration

end

section

namespace FleetSuccessorCertificates

/-- A proper divisor is a kernel-checkable certificate of compositeness. -/
theorem not_prime_of_factor {n d : ℕ} (hd : 1 < d) (hdn : d < n)
    (div : d ∣ n) : ¬ n.Prime := by
  intro prime
  rcases (Nat.dvd_prime prime).mp div with one | self <;> omega

/-- Finite composite exclusions certify a lower bound for every prime parent. -/
theorem parent_lower (r K : ℕ) (rp : r.Prime) (r3 : 3 < r)
    (_K2 : 2 ≤ K)
    (excluded : ∀ k : ℕ, 2 ≤ k → k < K → Even k → ¬ (k * r - 1).Prime) :
    ∀ i : ℕ, i.Prime → 3 < i → r ∣ i + 1 → K * r ≤ i + 1 := by
  intro i ip i3 edge
  obtain ⟨k, eq⟩ := edge
  have rodd := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
  have iodd := Nat.odd_iff.mp (ip.odd_of_ne_two (by omega))
  have k2 : 2 ≤ k := by
    by_contra small
    have cases : k = 0 ∨ k = 1 := by omega
    rcases cases with rfl | rfl
    · simp at eq
    · simp at eq
      omega
  have even : Even k := by
    apply Nat.even_iff.mpr
    have mods := congrArg (fun t : ℕ => t % 2) eq
    rw [Nat.mul_mod, rodd] at mods
    omega
  by_contra bad
  have eq' : i + 1 = k * r := by simpa [Nat.mul_comm] using eq
  have kK : k < K := by
    exact Nat.lt_of_mul_lt_mul_right (show k * r < K * r by omega)
  have repr : i = k * r - 1 := by omega
  exact excluded k k2 kK even (repr ▸ ip)

end FleetSuccessorCertificates

end

section

open scoped BigOperators
open scoped Classical

namespace FleetCoarseCutoff

theorem pure_reciprocal_bound (E : Finset ℕ) (N : ℕ)
    (lower : ∀ r ∈ E, N ≤ r)
    (powers : ∀ r ∈ E, ∃ a : ℕ, r + 1 = 2 ^ a) :
    (∑ r ∈ E, 2 / ((r : ℚ) + 1)) ≤ 4 / ((N : ℚ) + 1) := by
  classical
  by_cases nonempty : E.Nonempty
  · let r0 := E.min' nonempty
    have member : r0 ∈ E := E.min'_mem nonempty
    obtain ⟨A, hA⟩ := powers r0 member
    have bounded : ∀ r ∈ E, ∃ a : ℕ, A ≤ a ∧ r + 1 = 2 ^ a := by
      intro r hr
      obtain ⟨a, ha⟩ := powers r hr
      have min : r0 ≤ r := E.min'_le r hr
      have powle : 2 ^ A ≤ 2 ^ a := by omega
      exact ⟨a, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powle, ha⟩
    have tail := FleetPureTerminalTail.pure_reciprocal_tail E A bounded
    have base : (N : ℚ) + 1 ≤ (2 : ℚ) ^ A := by
      have h : N + 1 ≤ 2 ^ A := by have := lower r0 member; omega
      exact_mod_cast h
    calc
      (∑ r ∈ E, 2 / ((r : ℚ) + 1)) ≤ 4 / (2 : ℚ) ^ A := tail
      _ ≤ 4 / ((N : ℚ) + 1) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  · have empty : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    simp only [empty, Finset.sum_empty]
    positivity

/-- A coarse charge bound used only to make the next prime range finite.
    The sharper knapsack bound is used to close leaves of the search. -/
theorem terminal_product_bound (E : Finset ℕ) (N M : ℕ)
    (cutoff : 2 * M + 3 < N)
    (lower : ∀ r ∈ E, N ≤ r)
    (card : (E.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)).card ≤ M) :
    (∏ r ∈ E, (((r : ℚ) + 1) / ((r : ℚ) - 1))) ≤
      ((N : ℚ) + 1) / ((N : ℚ) - (2 * (M : ℚ) + 3)) := by
  classical
  let P := E.filter (fun r => ∃ a : ℕ, r + 1 = 2 ^ a)
  let Q := E \ P
  have sub : P ⊆ E := Finset.filter_subset _ _
  have Qeq : Q = E.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a) := by
    ext r
    simp only [Q, P, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have Qcard : Q.card ≤ M := by simpa only [Qeq] using card
  have pure : (∑ r ∈ P, 2 / ((r : ℚ) + 1)) ≤ 4 / ((N : ℚ) + 1) :=
    pure_reciprocal_bound P N (fun r hr => lower r (sub hr))
      (fun r hr => (Finset.mem_filter.mp hr).2)
  have other : (∑ r ∈ Q, 2 / ((r : ℚ) + 1)) ≤
      2 * (M : ℚ) / ((N : ℚ) + 1) := by
    calc
      (∑ r ∈ Q, 2 / ((r : ℚ) + 1)) ≤ ∑ _r ∈ Q, 2 / ((N : ℚ) + 1) := by
        apply Finset.sum_le_sum
        intro r hr
        have h : (N : ℚ) ≤ r := by
          exact_mod_cast lower r (Finset.mem_sdiff.mp hr).1
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        linarith
      _ = (Q.card : ℚ) * (2 / ((N : ℚ) + 1)) := by simp
      _ ≤ (M : ℚ) * (2 / ((N : ℚ) + 1)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Qcard) (by positivity)
      _ = 2 * (M : ℚ) / ((N : ℚ) + 1) := by ring
  have split : (∑ r ∈ Q, 2 / ((r : ℚ) + 1)) +
      (∑ r ∈ P, 2 / ((r : ℚ) + 1)) = ∑ r ∈ E, 2 / ((r : ℚ) + 1) :=
    Finset.sum_sdiff sub
  have total : (∑ r ∈ E, 2 / ((r : ℚ) + 1)) ≤
      (2 * (M : ℚ) + 4) / ((N : ℚ) + 1) := by
    calc
      (∑ r ∈ E, 2 / ((r : ℚ) + 1)) =
          (∑ r ∈ Q, 2 / ((r : ℚ) + 1)) +
            (∑ r ∈ P, 2 / ((r : ℚ) + 1)) := split.symm
      _ ≤ 2 * (M : ℚ) / ((N : ℚ) + 1) + 4 / ((N : ℚ) + 1) :=
        add_le_add other pure
      _ = (2 * (M : ℚ) + 4) / ((N : ℚ) + 1) := by ring
  have large : ∀ r ∈ E, 1 < r := by
    intro r hr
    have := lower r hr
    omega
  let product := ∏ r ∈ E, (((r : ℚ) + 1) / ((r : ℚ) - 1))
  have positive : 0 < product := by
    apply Finset.prod_pos
    intro r hr
    have h : (1 : ℚ) < r := by exact_mod_cast large r hr
    apply div_pos <;> linarith
  have invert : (∏ r ∈ E, (((r : ℚ) - 1) / (r + 1))) * product = 1 := by
    dsimp [product]
    rw [← Finset.prod_mul_distrib]
    have each : ∀ r ∈ E, (((r : ℚ) - 1) / (r + 1)) *
        (((r : ℚ) + 1) / ((r : ℚ) - 1)) = 1 := by
      intro r hr
      have h : (1 : ℚ) < r := by exact_mod_cast large r hr
      have nz : (r : ℚ) - 1 ≠ 0 := by linarith
      have nz' : (r : ℚ) + 1 ≠ 0 := by linarith
      field_simp
    rw [Finset.prod_congr rfl each]
    simp
  have loss := (FleetPureTerminalTail.reciprocal_charge_loss E large).trans total
  have bounded : (1 - (2 * (M : ℚ) + 4) / ((N : ℚ) + 1)) * product ≤ 1 := by
    have low : 1 - (2 * (M : ℚ) + 4) / ((N : ℚ) + 1) ≤
        ∏ r ∈ E, (((r : ℚ) - 1) / (r + 1)) := by linarith
    have h := mul_le_mul_of_nonneg_right low positive.le
    rwa [invert] at h
  have cancel : ((N : ℚ) + 1) *
      (1 - (2 * (M : ℚ) + 4) / ((N : ℚ) + 1)) =
      (N : ℚ) - (2 * (M : ℚ) + 3) := by
    field_simp
    ring
  have scaled := mul_le_mul_of_nonneg_left bounded (by positivity : (0 : ℚ) ≤ (N : ℚ) + 1)
  rw [← mul_assoc, cancel, mul_one] at scaled
  have cut : 2 * (M : ℚ) + 3 < N := by exact_mod_cast cutoff
  apply (le_div_iff₀ (by linarith : (0 : ℚ) < (N : ℚ) - (2 * (M : ℚ) + 3))).mpr
  simpa only [mul_comm] using scaled

end FleetCoarseCutoff

end

section

open scoped BigOperators

namespace FleetMinimumTerminal

/-- Odd prime successors grow by at least a factor of two along a divisor edge.
    This is the same elementary argument as the canonical ancestor's growth lemma. -/
theorem prime_successor_growth {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (q3 : 3 < q) (r3 : 3 < r) (divisor : q ∣ r + 1) : 2 * q ≤ r + 1 := by
  obtain ⟨t, eq⟩ := divisor
  have qo := hq.odd_of_ne_two (by omega)
  have ro := hr.odd_of_ne_two (by omega)
  have two : 2 ≤ t := by
    by_contra! small
    obtain ⟨a, ha⟩ := qo
    obtain ⟨b, hb⟩ := ro
    rcases (show t = 0 ∨ t = 1 by omega) with h | h <;> subst t <;> simp at eq
    omega
  simpa [eq, Nat.mul_comm] using Nat.mul_le_mul_right q two

theorem minimum_is_terminal (R : Finset ℕ) (r : ℕ)
    (primes : ∀ s ∈ R, s.Prime ∧ 3 < s) (member : r ∈ R)
    (minimum : ∀ s ∈ R, r ≤ s) : ∀ q ∈ R, ¬ q ∣ r + 1 := by
  intro q hq edge
  have growth := prime_successor_growth (primes q hq).1 (primes r member).1
    (primes q hq).2 (primes r member).2 edge
  have lower := minimum q hq
  have large := (primes r member).2
  omega

/-- The successor of the least remaining support prime spends only the current
    odd budget and powers of two after reserving a three from Q and from z+1. -/
theorem minimum_terminal_budget (p v D : ℕ) (R : Finset ℕ) (r z : ℕ)
    (primes : ∀ s ∈ R, s.Prime ∧ 3 < s)
    (member : r ∈ R) (minimum : ∀ s ∈ R, r ≤ s)
    (seed_member : z ∈ R) (distinct : z ≠ r)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (balance : (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) =
      2 ^ (p - v) * (9 * D) * (∏ s ∈ R, s)) :
    r + 1 ∣ 2 ^ (p - v) * D := by
  classical
  have sub : ({r} : Finset ℕ) ⊆ R := Finset.singleton_subset_iff.mpr member
  have no_seed : z ∉ ({r} : Finset ℕ) := by simpa using distinct
  have terminal : ∀ x ∈ ({r} : Finset ℕ), ∀ q ∈ R, ¬ q ∣ x + 1 := by
    intro x hx
    have eq : x = r := Finset.mem_singleton.mp hx
    subst x
    exact minimum_is_terminal R r primes member minimum
  have reserved := FleetReservedTerminalBudget.reserved_terminal_budget
    R {r} sub p v (9 * D) z seed_member no_seed seed reserve primes terminal balance
  have cancelled := FleetTerminalTokenCount.cancel_reserved_nine {r} (p - v) D reserved
  simpa using cancelled

/-- A minimum support prime has a fully enumerated dyadic successor: a positive
    exponent and a positive odd divisor of the current scalar budget. -/
theorem minimum_dyadic_extraction (p v D : ℕ) (R : Finset ℕ) (r z : ℕ)
    (primes : ∀ s ∈ R, s.Prime ∧ 3 < s)
    (member : r ∈ R) (minimum : ∀ s ∈ R, r ≤ s)
    (seed_member : z ∈ R) (distinct : z ≠ r)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (balance : (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) =
      2 ^ (p - v) * (9 * D) * (∏ s ∈ R, s)) :
    ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ Odd d ∧ r + 1 = 2 ^ a * d ∧ d ∣ D := by
  have budget := minimum_terminal_budget p v D R r z primes member minimum
    seed_member distinct seed reserve balance
  obtain ⟨a, d, positive, odd, form⟩ :=
    FleetDivisorEnumeration.exists_two_pow_mul_odd (r + 1) (by omega)
  have divisor : d ∣ D := FleetDivisorEnumeration.odd_component_dvd odd form budget
  have rodd := Nat.odd_iff.mp ((primes r member).1.odd_of_ne_two (by have := (primes r member).2; omega))
  have dodd := Nat.odd_iff.mp odd
  have exponent : 1 ≤ a := by
    by_contra small
    have zero : a = 0 := by omega
    rw [zero, pow_zero, one_mul] at form
    omega
  exact ⟨a, d, exponent, positive, odd, form, divisor⟩

end FleetMinimumTerminal

end

section

open scoped BigOperators

namespace FleetRoundedProduct

theorem scaled_list_prod_nonneg (S : ℕ) (C : ℕ → ℕ) (xs : List ℕ) :
    0 ≤ (xs.map (fun x => (C x : ℚ) / S)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (by positivity) ih

theorem rounding_step (S : ℕ) (up : ℕ → ℕ) (positive : 0 < S)
    (cover : ∀ n : ℕ, n ≤ up n * S) (b c : ℕ) :
    ((b : ℚ) / S) * ((c : ℚ) / S) ≤ (up (b * c) : ℚ) / S := by
  have hs : (0 : ℚ) < S := by exact_mod_cast positive
  have hs0 : (S : ℚ) ≠ 0 := ne_of_gt hs
  have rounded : (b : ℚ) * c ≤ (up (b * c) : ℚ) * S := by exact_mod_cast cover (b * c)
  calc
    ((b : ℚ) / S) * ((c : ℚ) / S) = ((b : ℚ) * c) / ((S : ℚ) * S) := by ring
    _ ≤ ((up (b * c) : ℚ) * S) / ((S : ℚ) * S) :=
      div_le_div_of_nonneg_right rounded (by positivity)
    _ = (up (b * c) : ℚ) / S := by field_simp

/-- A fold which rounds every multiplication upward dominates the exact rational
    product, with an arbitrary initial accumulator. -/
theorem rounded_fold_ratio_bound (S : ℕ) (up C : ℕ → ℕ) (positive : 0 < S)
    (cover : ∀ n : ℕ, n ≤ up n * S) :
    ∀ (xs : List ℕ) (b : ℕ),
      ((b : ℚ) / S) * (xs.map (fun x => (C x : ℚ) / S)).prod ≤
        ((xs.foldl (fun (v : ℕ) x => up (v * C x)) b : ℕ) : ℚ) / S := by
  intro xs
  induction xs with
  | nil => intro b; simp
  | cons x xs ih =>
    intro b
    simp only [List.map_cons, List.prod_cons, List.foldl_cons]
    calc
      ((b : ℚ) / S) * (((C x : ℚ) / S) *
          (xs.map (fun y => (C y : ℚ) / S)).prod) =
        (((b : ℚ) / S) * ((C x : ℚ) / S)) *
          (xs.map (fun y => (C y : ℚ) / S)).prod := by ring
      _ ≤ ((up (b * C x) : ℚ) / S) *
          (xs.map (fun y => (C y : ℚ) / S)).prod :=
        mul_le_mul_of_nonneg_right (rounding_step S up positive cover b (C x))
          (scaled_list_prod_nonneg S C xs)
      _ ≤ ((xs.foldl (fun (v : ℕ) y => up (v * C y)) (up (b * C x)) : ℕ) : ℚ) / S :=
        ih (up (b * C x))

theorem rounded_product_bound (S : ℕ) (up C : ℕ → ℕ) (positive : 0 < S)
    (cover : ∀ n : ℕ, n ≤ up n * S) (xs : List ℕ) :
    (xs.map (fun x => (C x : ℚ) / S)).prod ≤
      ((xs.foldl (fun (v : ℕ) x => up (v * C x)) S : ℕ) : ℚ) / S := by
  have hs : (S : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  simpa [hs] using rounded_fold_ratio_bound S up C positive cover xs S

/-- Extra listed candidates can safely be charged whenever their factors are at
    least one. This finite-set step is independent of the list fold encoding. -/
theorem subset_product_le (A B : Finset ℕ) (S : ℕ) (C : ℕ → ℕ)
    (sub : A ⊆ B) (one : ∀ x ∈ B, (1 : ℚ) ≤ (C x : ℚ) / S) :
    (∏ x ∈ A, (C x : ℚ) / S) ≤ ∏ x ∈ B, (C x : ℚ) / S := by
  exact Finset.prod_le_prod_of_subset_of_one_le sub
    (fun _ _ => by positivity) (fun x hx _ => one x hx)

end FleetRoundedProduct

end

section

open scoped BigOperators

namespace FleetSeparableTokenBound

def primeWeight (weight : ℕ → ℚ) (n : ℕ) : ℚ :=
  (n.primeFactorsList.map weight).prod

theorem list_prod_one_le (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    (ps : List ℕ) : 1 ≤ (ps.map weight).prod := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    simp only [List.map_cons, List.prod_cons]
    calc
      1 ≤ (ps.map weight).prod := ih
      _ = 1 * (ps.map weight).prod := (one_mul _).symm
      _ ≤ weight q * (ps.map weight).prod :=
        mul_le_mul_of_nonneg_right (one q) (le_trans (by norm_num) ih)

theorem primeWeight_one_le (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    (n : ℕ) : 1 ≤ primeWeight weight n :=
  list_prod_one_le weight one n.primeFactorsList

theorem primeWeight_mul (weight : ℕ → ℚ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    primeWeight weight (a * b) = primeWeight weight a * primeWeight weight b := by
  unfold primeWeight
  calc
    ((a * b).primeFactorsList.map weight).prod =
        ((a.primeFactorsList ++ b.primeFactorsList).map weight).prod :=
      ((Nat.perm_primeFactorsList_mul ha hb).map weight).prod_eq
    _ = (a.primeFactorsList.map weight).prod * (b.primeFactorsList.map weight).prod := by
      rw [List.map_append, List.prod_append]

/-- An explicit prime-token representation may replace factorization in every
    executable certificate. Repetitions in `ps` are allowed. -/
theorem primeWeight_eq_of_prime_tokens (weight : ℕ → ℚ) (ps : List ℕ) (n : ℕ)
    (product : ps.prod = n) (primes : ∀ q ∈ ps, q.Prime) :
    primeWeight weight n = (ps.map weight).prod := by
  exact ((Nat.primeFactorsList_unique product primes).map weight).prod_eq.symm

theorem primeWeight_mono_of_dvd (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    {a b : ℕ} (divides : a ∣ b) (positive : 0 < b) :
    primeWeight weight a ≤ primeWeight weight b := by
  obtain ⟨c, rfl⟩ := divides
  have az : a ≠ 0 := by
    intro zero
    simpa [zero] using positive
  have cz : c ≠ 0 := by
    intro zero
    simpa [zero] using positive
  rw [primeWeight_mul weight az cz]
  have nonnegative : 0 ≤ primeWeight weight a :=
    le_trans (by norm_num) (primeWeight_one_le weight one a)
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (primeWeight_one_le weight one c) nonnegative

theorem primeWeight_prod (weight : ℕ → ℚ) (E : Finset ℕ) (cost : ℕ → ℕ) :
    (∀ r ∈ E, 0 < cost r) →
      primeWeight weight (∏ r ∈ E, cost r) = ∏ r ∈ E, primeWeight weight (cost r) := by
  classical
  induction E using Finset.induction_on with
  | empty => intro _; simp [primeWeight]
  | @insert a E absent ih =>
    intro positive
    have apos : 0 < cost a := positive a (Finset.mem_insert_self a E)
    have rest : ∀ r ∈ E, 0 < cost r :=
      fun r hr => positive r (Finset.mem_insert_of_mem hr)
    have product_pos : 0 < ∏ r ∈ E, cost r := Finset.prod_pos rest
    simp only [Finset.prod_insert absent]
    rw [primeWeight_mul weight apos.ne' product_pos.ne', ih rest]

theorem prime_tokens_prod_pos (ps : List ℕ) :
    (∀ q ∈ ps, q.Prime) → 0 < ps.prod := by
  induction ps with
  | nil => intro _; simp
  | cons q ps ih =>
    intro primes
    exact Nat.mul_pos (primes q (by simp)).pos
      (ih (fun r hr => primes r (by simp [hr])))

/-- Each terminal charge can be paid by the weights of its prime-factor tokens.
    Divisibility of the total cost prevents any token from being overspent. -/
theorem prod_le_token_product (ps : List ℕ) (primes : ∀ q ∈ ps, q.Prime)
    (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    (E : Finset ℕ) (cost : ℕ → ℕ) (charge : ℕ → ℚ)
    (large : ∀ r ∈ E, 1 < cost r)
    (nonnegative : ∀ r ∈ E, 0 ≤ charge r)
    (covered : ∀ r ∈ E, charge r ≤ primeWeight weight (cost r))
    (budget : (∏ r ∈ E, cost r) ∣ ps.prod) :
    (∏ r ∈ E, charge r) ≤ (ps.map weight).prod := by
  calc
    (∏ r ∈ E, charge r) ≤ ∏ r ∈ E, primeWeight weight (cost r) :=
      Finset.prod_le_prod nonnegative covered
    _ = primeWeight weight (∏ r ∈ E, cost r) :=
      (primeWeight_prod weight E cost (fun r hr => Nat.zero_lt_one.trans (large r hr))).symm
    _ ≤ primeWeight weight ps.prod :=
      primeWeight_mono_of_dvd weight one budget (prime_tokens_prod_pos ps primes)
    _ = (ps.map weight).prod := primeWeight_eq_of_prime_tokens weight ps ps.prod rfl primes

theorem list_sum_nonneg {α : Type*} (x : α → ℚ) (nonnegative : ∀ q, 0 ≤ x q)
    (xs : List α) : 0 ≤ (xs.map x).sum := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (nonnegative q) ih

/-- Additive coverage is a sufficient, inexpensive check for a multiplicative
    token price. The omitted cross terms are all nonnegative. -/
theorem one_add_sum_le_prod {α : Type*} (x : α → ℚ) (nonnegative : ∀ q, 0 ≤ x q)
    (xs : List α) :
    1 + (xs.map x).sum ≤ (xs.map (fun q => 1 + x q)).prod := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have cross : 0 ≤ x q * (xs.map x).sum :=
      mul_nonneg (nonnegative q) (list_sum_nonneg x nonnegative xs)
    calc
      1 + (x q + (xs.map x).sum) ≤
          1 + (x q + (xs.map x).sum) + x q * (xs.map x).sum :=
        le_add_of_nonneg_right cross
      _ = (1 + x q) * (1 + (xs.map x).sum) := by ring
      _ ≤ (1 + x q) * (xs.map (fun r => 1 + x r)).prod :=
        mul_le_mul_of_nonneg_left ih (add_nonneg (by norm_num) (nonnegative q))

end FleetSeparableTokenBound

end

section

namespace FleetCertificate

/-- Numeric state carried by the finite certificate.  The semantic predicate
    also carries the remaining prime support and the reserved large prime. -/
structure State where
  tokens : List ℕ
  exponent : ℕ
  lower : ℕ
  deriving DecidableEq, Repr

def huge : ℕ := 2 ^ 200
def scale : ℕ := 2 ^ 80
def State.budget (s : State) : ℕ := s.tokens.prod
def State.needNum (s : State) : ℕ :=
  9 * s.budget * huge * (huge - 1)
def State.needDen (s : State) : ℕ :=
  2 ^ s.exponent * (huge + 1) ^ 2

/-- A small extraction lemma keeps the soundness theorem independent of
    implementation-specific simplification rules for Boolean list folds. -/
theorem all_true_of_mem {α : Type*} (f : α → Bool) (xs : List α)
    (h : xs.all f = true) {x : α} (hx : x ∈ xs) : f x = true := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

/-- A failed local check or exhausted depth returns false. A successful leaf
    closes the state; otherwise every listed successor must close. -/
def close (leafOK : State → Bool) (children : State → Option (List State)) :
    ℕ → State → Bool
  | 0, _ => false
  | fuel + 1, s =>
      if leafOK s then true
      else match children s with
        | none => false
        | some cs => cs.all (close leafOK children fuel)

/-- The finite evaluator cannot certify a counterexample once the two local
    mathematical interfaces have been proved. This theorem does not assume
    that those interfaces hold for any particular numerical implementation. -/
theorem close_sound
    (Bad : State → Prop)
    (leafOK : State → Bool) (children : State → Option (List State))
    (leaf_sound : ∀ s, leafOK s = true → ¬ Bad s)
    (step_sound : ∀ s cs, children s = some cs → Bad s →
      ∃ t ∈ cs, Bad t) :
    ∀ fuel s, close leafOK children fuel s = true → ¬ Bad s := by
  intro fuel
  induction fuel with
  | zero =>
    intro s h
    simp [close] at h
  | succ fuel ih =>
    intro s h bad
    by_cases leaf : leafOK s = true
    · exact leaf_sound s leaf bad
    · cases next : children s with
      | none => simp [close, leaf, next] at h
      | some cs =>
        have accepted : cs.all (close leafOK children fuel) = true := by
          simpa [close, leaf, next] using h
        obtain ⟨t, ht, counterexample⟩ := step_sound s cs next bad
        exact ih t (all_true_of_mem _ _ accepted ht) counterexample

end FleetCertificate

end

section

namespace FleetCertificate

/-- A bounded search stops at the first index it cannot rule out. Exhausting
    fuel also stops conservatively. -/
def scan (excluded : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, start => start
  | fuel + 1, start =>
      if excluded start then scan excluded fuel (start + 1) else start

theorem scan_ge (excluded : ℕ → Bool) (fuel start : ℕ) :
    start ≤ scan excluded fuel start := by
  induction fuel generalizing start with
  | zero => simp [scan]
  | succ fuel ih =>
    by_cases h : excluded start = true
    · simpa [scan, h] using (Nat.le_succ start).trans (ih (start + 1))
    · simp [scan, h]

theorem scan_le (excluded : ℕ → Bool) (fuel start actual : ℕ)
    (lower : start ≤ actual) (live : excluded actual = false) :
    scan excluded fuel start ≤ actual := by
  induction fuel generalizing start with
  | zero => simpa [scan] using lower
  | succ fuel ih =>
    by_cases h : excluded start = true
    · have different : start ≠ actual := by
        intro eq
        subst actual
        simp [h] at live
      have next : start + 1 ≤ actual := by omega
      simpa [scan, h] using ih (start + 1) next
    · simpa [scan, h] using lower

theorem scan_excludes_below (excluded : ℕ → Bool) (fuel start n : ℕ)
    (lower : start ≤ n) (upper : n < scan excluded fuel start) :
    excluded n = true := by
  induction fuel generalizing start with
  | zero => simp [scan] at upper; omega
  | succ fuel ih =>
    by_cases h : excluded start = true
    · by_cases eq : n = start
      · simpa [eq] using h
      · apply ih (start + 1) (by omega)
        simpa [scan, h] using upper
    · simp [scan, h] at upper
      omega

def scanLimit : ℕ := 2 ^ 50
def exponentLimit : ℕ := 60

def dyadicIndex (composite : ℕ → Bool) (d N : ℕ) : ℕ :=
  scan (fun a => decide (d * 2 ^ a - 1 < N) ||
    (decide (d * 2 ^ a - 1 < scanLimit) && composite (d * 2 ^ a - 1))) 100 1

def dyadicFloor (composite : ℕ → Bool) (d N : ℕ) : ℕ :=
  d * 2 ^ dyadicIndex composite d N - 1

def parentIndex (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  scan (fun k => decide (2 * k * r - 1 < scanLimit) &&
    composite (2 * k * r - 1)) 40 1

def parentFloor (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  2 * parentIndex composite r * r - 1

theorem composite_false_of_prime (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (r : ℕ) (prime : r.Prime) :
    composite r = false := by
  cases h : composite r with
  | false => rfl
  | true => exact False.elim (sound r h prime)

/-- An actual prime dyadic candidate is never skipped by the floor scan. -/
theorem dyadicIndex_le (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (d N a : ℕ)
    (positive : 1 ≤ a) (large : N ≤ d * 2 ^ a - 1)
    (prime : (d * 2 ^ a - 1).Prime) : dyadicIndex composite d N ≤ a := by
  have live := composite_false_of_prime composite sound (d * 2 ^ a - 1) prime
  apply scan_le _ 100 1 a positive
  simp [live, not_lt.mpr large]

theorem dyadicFloor_le (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (d N a : ℕ)
    (positive : 1 ≤ a) (large : N ≤ d * 2 ^ a - 1)
    (prime : (d * 2 ^ a - 1).Prime) :
    dyadicFloor composite d N ≤ d * 2 ^ a - 1 := by
  have index := dyadicIndex_le composite sound d N a positive large prime
  have powers := Nat.pow_le_pow_right (by decide : 0 < 2) index
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left d powers) 1

theorem parentIndex_ge (composite : ℕ → Bool) (r : ℕ) :
    1 ≤ parentIndex composite r := scan_ge _ 40 1

theorem parentIndex_excludes (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (r k : ℕ)
    (positive : 1 ≤ k) (before : k < parentIndex composite r) :
    ¬ (2 * k * r - 1).Prime := by
  have excluded := scan_excludes_below
    (fun j => decide (2 * j * r - 1 < scanLimit) && composite (2 * j * r - 1))
    40 1 k positive before
  simp only [Bool.and_eq_true] at excluded
  exact sound _ excluded.2

/-- All subproducts of the prime-token list. Repetitions are removed only
    after enumeration; no factorization of the potentially huge budget occurs. -/
def divisorList : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => divisorList ps ++ (divisorList ps).map (fun d => p * d)

theorem divisorList_complete (ps : List ℕ)
    (primes : ∀ p ∈ ps, p.Prime) {d : ℕ} (hd : d ∣ ps.prod) :
    d ∈ divisorList ps := by
  induction ps generalizing d with
  | nil =>
    have one : d = 1 := Nat.dvd_one.mp hd
    simp [divisorList, one]
  | cons p ps ih =>
    have pp := primes p (by simp)
    have rest : ∀ q ∈ ps, q.Prime := fun q hq => primes q (by simp [hq])
    change d ∣ p * ps.prod at hd
    by_cases hpd : p ∣ d
    · obtain ⟨a, rfl⟩ := hpd
      have ha : a ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left pp.pos hd
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, ih rest ha, rfl⟩))
    · have co : d.Coprime p := (pp.coprime_iff_not_dvd.mpr hpd).symm
      have smaller : d ∣ ps.prod := co.dvd_of_dvd_mul_left hd
      exact List.mem_append.mpr (Or.inl (ih rest smaller))

/-- A proposed residual token list. Its product and membership properties are
    checked before any recursive branch can be accepted. -/
def removeCost : ℕ → List ℕ → List ℕ
  | _, [] => []
  | d, p :: ps =>
      if 1 < p ∧ d % p = 0 then removeCost (d / p) ps
      else p :: removeCost d ps

structure Choice where
  oddPart : ℕ
  dyadicExponent : ℕ
  deriving DecidableEq, Repr

def Choice.value (c : Choice) : ℕ := c.oddPart * 2 ^ c.dyadicExponent - 1
def Choice.rest (c : Choice) (s : State) : List ℕ := removeCost c.oddPart s.tokens
def Choice.child (c : Choice) (s : State) : State :=
  { tokens := c.value :: c.rest s
    exponent := s.exponent + c.dyadicExponent
    lower := c.value + 1 }

def cutoff (s : State) : ℕ :=
  ((2 * s.tokens.length + 4) * s.needDen) / (s.needNum - s.needDen) +
    2 * s.tokens.length + 4

/-- Enumerate only dyadic candidates in the numerical interval. In particular
    a divisor already larger than the cutoff stops immediately. -/
def choiceRange (d N U : ℕ) : ℕ → ℕ → List Choice
  | 0, _ => []
  | fuel + 1, a =>
      if d * 2 ^ a - 1 ≤ U then
        let rest := choiceRange d N U fuel (a + 1)
        if N ≤ d * 2 ^ a - 1 then ⟨d, a⟩ :: rest else rest
      else []

theorem choiceRange_complete (d N U fuel start a : ℕ)
    (starts : start ≤ a) (ends : a < start + fuel)
    (lower : N ≤ d * 2 ^ a - 1) (upper : d * 2 ^ a - 1 ≤ U) :
    (⟨d, a⟩ : Choice) ∈ choiceRange d N U fuel start := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    have powers := Nat.pow_le_pow_right (by decide : 0 < 2) starts
    have smaller := Nat.sub_le_sub_right (Nat.mul_le_mul_left d powers) 1
    have in_upper : d * 2 ^ start - 1 ≤ U := smaller.trans upper
    by_cases same : a = start
    · subst a
      simp [choiceRange, in_upper, lower]
    · have tail : (⟨d, a⟩ : Choice) ∈ choiceRange d N U fuel (start + 1) :=
        ih (start + 1) (by omega) (by omega)
      by_cases in_lower : N ≤ d * 2 ^ start - 1
      · simp [choiceRange, in_upper, in_lower, tail]
      · simpa [choiceRange, in_upper, in_lower] using tail

def rawChoices (s : State) : List Choice :=
  (divisorList s.tokens).eraseDups.flatMap (fun d =>
    choiceRange d s.lower (cutoff s) exponentLimit 1)

theorem rawChoices_complete (s : State) (d a : ℕ)
    (hd : d ∈ divisorList s.tokens) (ha : 0 < a) (hb : a ≤ exponentLimit)
    (lower : s.lower ≤ d * 2 ^ a - 1) (upper : d * 2 ^ a - 1 ≤ cutoff s) :
    (⟨d, a⟩ : Choice) ∈ rawChoices s := by
  apply List.mem_flatMap.mpr
  refine ⟨d, ?_, ?_⟩
  · simpa using hd
  · exact choiceRange_complete d s.lower (cutoff s) exponentLimit 1 a
      (by omega) (by omega) lower upper

def choiceActive (composite : ℕ → Bool) (s : State) (c : Choice) : Bool :=
  decide (s.lower ≤ c.value ∧ c.value ≤ cutoff s ∧ composite c.value = false ∧
    2 ^ (s.exponent + c.dyadicExponent) * c.oddPart < 9 * s.budget * c.value)

def choiceValid (s : State) (c : Choice) : Bool :=
  decide (0 < c.oddPart ∧ 0 < c.dyadicExponent ∧
    c.oddPart * (c.rest s).prod = s.budget ∧
    s.exponent + c.dyadicExponent ≤ huge) &&
  (c.rest s).all (fun q => decide (q ∈ s.tokens))

def stepGate (s : State) : Bool :=
  decide (s.needDen < s.needNum ∧ cutoff s + 1 < 2 ^ exponentLimit ∧
    cutoff s < huge ∧ 3 < s.lower)

def branchChecks (composite : ℕ → Bool) (s : State) : Bool :=
  stepGate s && (rawChoices s).all (fun c =>
    if choiceActive composite s c then choiceValid s c else true)

def childList (composite : ℕ → Bool) (s : State) : List State :=
  ((rawChoices s).filter (choiceActive composite s)).map (fun c => c.child s)

def children (composite : ℕ → Bool) (s : State) : Option (List State) :=
  if branchChecks composite s then some (childList composite s) else none

theorem children_checks (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) : branchChecks composite s = true := by
  by_cases checks : branchChecks composite s = true
  · exact checks
  · simp [children, checks] at h

theorem children_list (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) : childList composite s = cs := by
  have checks := children_checks composite s cs h
  simpa [children, checks] using h

theorem children_gate (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) : stepGate s = true := by
  have checked := children_checks composite s cs h
  simp only [branchChecks, Bool.and_eq_true] at checked
  exact checked.1

theorem choice_valid_of_children (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) (c : Choice) (hc : c ∈ rawChoices s)
    (active : choiceActive composite s c = true) : choiceValid s c = true := by
  have checked := children_checks composite s cs h
  simp only [branchChecks, Bool.and_eq_true] at checked
  have row := all_true_of_mem _ _ checked.2 hc
  simpa [active] using row

theorem choice_child_mem (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) (c : Choice) (hc : c ∈ rawChoices s)
    (active : choiceActive composite s c = true) : c.child s ∈ cs := by
  rw [← children_list composite s cs h]
  apply List.mem_map.mpr
  exact ⟨c, List.mem_filter.mpr ⟨hc, active⟩, rfl⟩

theorem choice_valid_facts (s : State) (c : Choice) (h : choiceValid s c = true) :
    0 < c.oddPart ∧ 0 < c.dyadicExponent ∧
    c.oddPart * (c.rest s).prod = s.budget ∧
    s.exponent + c.dyadicExponent ≤ huge ∧
    (∀ q ∈ c.rest s, q ∈ s.tokens) := by
  have parts := h
  simp only [choiceValid, Bool.and_eq_true] at parts
  have numeric : 0 < c.oddPart ∧ 0 < c.dyadicExponent ∧
      c.oddPart * (c.rest s).prod = s.budget ∧
      s.exponent + c.dyadicExponent ≤ huge := of_decide_eq_true parts.1
  refine ⟨numeric.1, numeric.2.1, numeric.2.2.1, numeric.2.2.2, ?_⟩
  intro q hq
  exact of_decide_eq_true (all_true_of_mem _ _ parts.2 hq)

end FleetCertificate

end

section

namespace FleetCertificate

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem ceilDiv_cover (a b : ℕ) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have remainder := Nat.mod_lt (a + b - 1) hb
  have division := Nat.mod_add_div (a + b - 1) b
  rw [Nat.mul_comm b ((a + b - 1) / b)] at division
  have positive : 1 ≤ a + b := by omega
  have cancel := Nat.sub_add_cancel positive
  unfold ceilDiv
  omega

def lookup : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | k, (a, b) :: rest => if k = a then b else lookup k rest

/-- Retain subproduct enumeration order. The historical API name is kept;
    potentialChecks validates every divisor transition independently. No
    well-founded sort is used during kernel reduction. -/
def sortedDivisors (s : State) : List ℕ :=
  (divisorList s.tokens).eraseDups

def chargeNum (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  (r + 1) * (parentFloor composite r + 1)

def chargeDen (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  r * (parentFloor composite r - 1)

def roundedCharge (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  ceilDiv (scale * chargeNum composite r) (chargeDen composite r)

def chargeCheck (composite : ℕ → Bool) (r C : ℕ) : Bool :=
  decide (1 < r ∧ 0 < chargeDen composite r ∧
    scale * chargeNum composite r ≤ C * chargeDen composite r)

def makePrices (composite : ℕ → Bool) (s : State) (ds : List ℕ) : List (ℕ × ℕ) :=
  ds.map (fun d => (d, if 1 < d then roundedCharge composite (dyadicFloor composite d s.lower)
    else scale))

def priceChecks (composite : ℕ → Bool) (s : State) (ds : List ℕ)
    (C : ℕ → ℕ) : Bool :=
  ds.all (fun d => if 1 < d then chargeCheck composite (dyadicFloor composite d s.lower) (C d)
    else true)

def nextPotential (ds : List ℕ) (C : ℕ → ℕ) (prior : List (ℕ × ℕ)) (e : ℕ) : ℕ :=
  ds.foldl (fun B d => if 1 < d ∧ d ∣ e then
    max B (ceilDiv (C d * lookup (e / d) prior) scale) else B) scale

/-- The generation routine is deliberately separate from validation. A bug
    in sorting or generation cannot bypass the checked inequalities below. -/
def makePotentials (ds : List ℕ) (C : ℕ → ℕ) : List (ℕ × ℕ) :=
  ds.foldl (fun prior e => (e, nextPotential ds C prior e) :: prior) []

def potentialChecks (ds : List ℕ) (C B : ℕ → ℕ) : Bool :=
  ds.all (fun e => decide (scale ≤ B e) &&
    ds.all (fun d => decide (1 < d ∧ d ∣ e → C d * B (e / d) ≤ scale * B e)))

/-- Every scalar divisor transition required by DivisorKnapsack follows from
    the finite Boolean table, once divisor enumeration is known complete. -/
theorem potentialChecks_sound (D : ℕ) (ds : List ℕ) (C B : ℕ → ℕ)
    (complete : ∀ e : ℕ, e ∣ D → e ∈ ds)
    (h : potentialChecks ds C B = true) :
    (∀ e : ℕ, e ∣ D → scale ≤ B e) ∧
    (∀ e : ℕ, e ∣ D → ∀ d : ℕ, 1 < d → d ∣ e →
      C d * B (e / d) ≤ scale * B e) := by
  constructor
  · intro e he
    have row := all_true_of_mem _ _ h (complete e he)
    simp only [Bool.and_eq_true] at row
    exact of_decide_eq_true row.1
  · intro e he d hd de
    have row := all_true_of_mem _ _ h (complete e he)
    simp only [Bool.and_eq_true] at row
    have entry := all_true_of_mem _ _ row.2 (complete d (de.trans he))
    have implication : 1 < d ∧ d ∣ e → C d * B (e / d) ≤ scale * B e :=
      of_decide_eq_true entry
    exact implication ⟨hd, de⟩

theorem priceChecks_sound (composite : ℕ → Bool) (s : State) (ds : List ℕ)
    (C : ℕ → ℕ) (h : priceChecks composite s ds C = true)
    (d : ℕ) (hd : d ∈ ds) (nontrivial : 1 < d) :
    chargeCheck composite (dyadicFloor composite d s.lower) (C d) = true := by
  have row := all_true_of_mem _ _ h hd
  simpa [nontrivial] using row

def smallPureExponents : List ℕ := [2, 3, 5, 7, 13, 17, 19, 31]

def smallPureCheck (composite : ℕ → Bool) : Bool :=
  (List.range 61).all (fun a =>
    if 2 ≤ a ∧ a ∉ smallPureExponents then composite (2 ^ a - 1) else true)

theorem smallPureCheck_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime)
    (h : smallPureCheck composite = true) (a : ℕ) (ha : 2 ≤ a)
    (upper : a < 61) (omitted : a ∉ smallPureExponents) :
    ¬ (2 ^ a - 1).Prime := by
  apply sound
  have entry := all_true_of_mem _ _ h (List.mem_range.mpr upper)
  simpa [ha, omitted] using entry

def purePriceChecks (composite : ℕ → Bool) (N : ℕ) : Bool :=
  smallPureExponents.all (fun a =>
    if N ≤ 2 ^ a - 1 then chargeCheck composite (2 ^ a - 1) (roundedCharge composite (2 ^ a - 1))
    else true)

/-- For all exponents a≥61 the generic reciprocal-loss cap is
    2^59/(2^59-1). This deliberately includes even exponents as well. -/
def roundedPureTail : ℕ := ceilDiv (scale * 2 ^ 59) (2 ^ 59 - 1)

def roundedPureFinite (composite : ℕ → Bool) (N : ℕ) : ℕ :=
  (smallPureExponents.filter (fun a => decide (N ≤ 2 ^ a - 1))).foldl
    (fun B a => ceilDiv (B * roundedCharge composite (2 ^ a - 1)) scale) scale

def roundedPure (composite : ℕ → Bool) (N : ℕ) : ℕ :=
  ceilDiv (roundedPureFinite composite N * roundedPureTail) scale

structure BoundsPacket where
  divisors : List ℕ
  prices : List (ℕ × ℕ)
  potentials : List (ℕ × ℕ)
  pure : ℕ
  combined : ℕ
  deriving Repr

def makeBounds (composite : ℕ → Bool) (s : State) : BoundsPacket :=
  let ds := sortedDivisors s
  let prices := makePrices composite s ds
  let potentials := makePotentials ds (fun d => lookup d prices)
  let pure := roundedPure composite s.lower
  { divisors := ds
    prices := prices
    potentials := potentials
    pure := pure
    combined := ceilDiv (lookup s.budget potentials * pure) scale }

def leafOK (composite : ℕ → Bool) (s : State) : Bool :=
  let p := makeBounds composite s
  smallPureCheck composite &&
    priceChecks composite s p.divisors (fun d => lookup d p.prices) &&
    potentialChecks p.divisors (fun d => lookup d p.prices) (fun e => lookup e p.potentials) &&
    purePriceChecks composite s.lower &&
    decide (p.combined * s.needDen < scale * s.needNum)

def search (composite : ℕ → Bool) (fuel : ℕ) (s : State) : Bool :=
  close (leafOK composite) (children composite) fuel s

def no383Initial : State := ⟨[3, 3, 3, 3, 31, 47, 127], 27, 414⟩
def with281Initial : State := ⟨[3, 3, 3, 31, 127, 281], 28, 681⟩

end FleetCertificate

end

section

open scoped BigOperators

namespace FleetCertificate

/-- A semantic counterexample at an exact numerical search state. The binary
    seed and a reserved large prime are retained through every branch. -/
structure Witness (s : State) where
  p : ℕ
  support : Finset ℕ
  reserved : ℕ
  p_prime : p.Prime
  p_large : huge ≤ p
  exponent_small : s.exponent ≤ huge
  lower_large : 3 < s.lower
  token_primes : ∀ q ∈ s.tokens, q.Prime
  support_primes : ∀ r ∈ support, r.Prime ∧ s.lower ≤ r
  reserved_mem : reserved ∈ support
  reserved_large : huge ≤ reserved
  seed_three : 3 ∣ 2 ^ p + 1
  reserve_three : 3 ∣ reserved + 1
  unique_parent : ∀ r ∈ support, ∀ i ∈ support, ∀ j ∈ support,
    r ∣ i + 1 → r ∣ j + 1 → i = j
  balance : (2 ^ p + 1) * (∏ r ∈ support, (r + 1)) =
    2 ^ (p - s.exponent) * (9 * s.budget) * (∏ r ∈ support, r)

def Counterexample (s : State) : Prop := Nonempty (Witness s)

theorem Witness.support_positive {s : State} (w : Witness s) :
    ∀ r ∈ w.support, 0 < r := fun r hr => (w.support_primes r hr).1.pos

theorem Witness.budget_positive {s : State} (w : Witness s) : 0 < s.budget :=
  FleetPrimeTokenCount.prime_product_pos s.tokens w.token_primes

/-- Exact state transition. The next token list is checked by a product
    identity and membership, so its construction algorithm need not be trusted. -/
def Witness.erase {s : State} (w : Witness s)
    (r a d : ℕ) (rest : List ℕ)
    (member : r ∈ w.support) (small : r < huge)
    (dyadic : r + 1 = 2 ^ a * d) (d_positive : 0 < d)
    (budget : s.budget = d * rest.prod)
    (tokens : ∀ q ∈ rest, q ∈ s.tokens)
    (exponent : s.exponent + a ≤ huge)
    (minimum : ∀ q ∈ w.support.erase r, r + 1 ≤ q) :
    Witness ⟨r :: rest, s.exponent + a, r + 1⟩ := by
  have rp : r.Prime := (w.support_primes r member).1
  have rlarge : 3 < r := lt_of_lt_of_le w.lower_large (w.support_primes r member).2
  have zne : w.reserved ≠ r := by have := w.reserved_large; omega
  have original : (2 ^ w.p + 1) * (∏ q ∈ w.support, (q + 1)) =
      2 ^ (w.p - s.exponent) * (d * (9 * rest.prod)) *
        (∏ q ∈ w.support, q) := by
    rw [w.balance, budget]
    ring
  have reduced := FleetResidualStep.erase_balance w.p s.exponent a d
    (9 * rest.prod) r w.support d_positive (exponent.trans w.p_large)
    member dyadic original
  refine {
    p := w.p
    support := w.support.erase r
    reserved := w.reserved
    p_prime := w.p_prime
    p_large := w.p_large
    exponent_small := exponent
    lower_large := by change 3 < r + 1; omega
    token_primes := ?_
    support_primes := ?_
    reserved_mem := Finset.mem_erase.mpr ⟨zne, w.reserved_mem⟩
    reserved_large := w.reserved_large
    seed_three := w.seed_three
    reserve_three := w.reserve_three
    unique_parent := ?_
    balance := ?_
  }
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact rp
    · exact w.token_primes q (tokens q hq)
  · intro q hq
    exact ⟨(w.support_primes q (Finset.mem_of_mem_erase hq)).1, minimum q hq⟩
  · intro q hq i hi j hj first second
    exact w.unique_parent q (Finset.mem_of_mem_erase hq)
      i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) first second
  · dsimp [State.budget]
    convert reduced using 1
    ring

theorem Witness.euler_lower {s : State} (w : Witness s) :
    ((2 : ℚ) ^ 200 / (2 ^ 200 + 1)) * ((9 * s.budget : ℕ) : ℚ) /
      (2 : ℚ) ^ s.exponent <
        ∏ r ∈ w.support, (((r : ℚ) + 1) / r) := by
  have cutoff : 200 < huge := by norm_num [huge]
  have bound := FleetResidualStep.ratio_lower 200 w.p s.exponent (9 * s.budget)
    w.support (cutoff.trans_le w.p_large) (w.exponent_small.trans w.p_large)
    (Nat.mul_pos (by decide) w.budget_positive) w.support_positive w.balance
  convert bound using 1
  ring

end FleetCertificate

end

section

open scoped BigOperators Classical

namespace FleetCertificate

noncomputable def terminalSet (R : Finset ℕ) : Finset ℕ :=
  R.filter (fun r => ∀ q ∈ R, ¬ q ∣ r + 1)

theorem terminalSet_subset (R : Finset ℕ) : terminalSet R ⊆ R :=
  Finset.filter_subset _ _

theorem terminalSet_terminal (R : Finset ℕ) :
    ∀ r ∈ terminalSet R, ∀ q ∈ R, ¬ q ∣ r + 1 := by
  intro r hr
  exact (Finset.mem_filter.mp hr).2

theorem terminalSet_child (R : Finset ℕ) :
    ∀ i ∈ R \ terminalSet R, ∃ r ∈ R, r ∣ i + 1 := by
  intro i hi
  obtain ⟨member, absent⟩ := Finset.mem_sdiff.mp hi
  by_contra no
  push Not at no
  exact absent (Finset.mem_filter.mpr ⟨member, no⟩)

noncomputable def Witness.terminals {s : State} (w : Witness s) : Finset ℕ :=
  (terminalSet w.support).erase w.reserved

theorem Witness.terminals_subset {s : State} (w : Witness s) :
    w.terminals ⊆ w.support := by
  intro r hr
  exact terminalSet_subset w.support (Finset.mem_of_mem_erase hr)

theorem Witness.primes_three {s : State} (w : Witness s) :
    ∀ r ∈ w.support, r.Prime ∧ 3 < r := by
  intro r hr
  exact ⟨(w.support_primes r hr).1,
    lt_of_lt_of_le w.lower_large (w.support_primes r hr).2⟩

theorem Witness.terminal_budget {s : State} (w : Witness s) :
    (∏ r ∈ w.terminals, (r + 1)) ∣ 2 ^ (w.p - s.exponent) * s.budget := by
  have spent := FleetReservedTerminalBudget.reserved_terminal_budget
    w.support w.terminals w.terminals_subset w.p s.exponent (9 * s.budget)
    w.reserved w.reserved_mem (by simp [Witness.terminals])
    w.seed_three w.reserve_three w.primes_three
    (fun r hr => terminalSet_terminal w.support r (Finset.mem_of_mem_erase hr)) w.balance
  exact FleetTerminalTokenCount.cancel_reserved_nine w.terminals (w.p - s.exponent)
    s.budget spent

theorem Witness.terminal_odd_budget {s : State} (w : Witness s) :
    (∏ r ∈ w.terminals, FleetOddTerminalCost.oddCost r) ∣ s.budget :=
  FleetOddTerminalCost.odd_cost_product_dvd w.terminals (w.p - s.exponent)
    s.budget w.terminal_budget

theorem Witness.nonpure_card {s : State} (w : Witness s) :
    (w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)).card ≤
      s.tokens.length := by
  let Q := w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)
  have sub : Q ⊆ w.terminals := Finset.filter_subset _ _
  have budget : (∏ r ∈ Q, FleetOddTerminalCost.oddCost r) ∣ s.tokens.prod :=
    (Finset.prod_dvd_prod_of_subset Q w.terminals FleetOddTerminalCost.oddCost sub).trans
      w.terminal_odd_budget
  exact FleetPrimeTokenCount.card_le_prime_token_count Q FleetOddTerminalCost.oddCost
    s.tokens w.token_primes
    (fun r hr => FleetOddTerminalCost.oddCost_gt_one r (Finset.mem_filter.mp hr).2) budget

def seedCap : ℚ := ((huge : ℚ) + 1) / ((huge : ℚ) - 1)
def State.need (s : State) : ℚ := (s.needNum : ℚ) / s.needDen

theorem huge_large : 3 < huge := by norm_num [huge]
theorem scale_positive : 0 < scale := by norm_num [scale]

theorem seedCap_positive : 0 < seedCap := by
  have hb : (3 : ℚ) < huge := by exact_mod_cast huge_large
  dsimp [seedCap]
  apply div_pos <;> linarith

theorem seedCap_one_le : 1 ≤ seedCap := by
  exact FleetReservedTerminalBudget.charge_one_le (by have := huge_large; omega)

theorem State.need_seedCap (s : State) :
    s.need * seedCap =
      ((2 : ℚ) ^ 200 / (2 ^ 200 + 1)) * ((9 * s.budget : ℕ) : ℚ) /
        (2 : ℚ) ^ s.exponent := by
  have hb : (1 : ℚ) < huge := by exact_mod_cast (show 1 < huge by have := huge_large; omega)
  have hn : 1 ≤ huge := by have := huge_large; omega
  have h1 : (huge : ℚ) - 1 ≠ 0 := by linarith
  have h2 : (huge : ℚ) + 1 ≠ 0 := by linarith
  have hpow : (2 : ℚ) ^ s.exponent ≠ 0 := by positivity
  simp only [State.need, State.needNum, State.needDen, seedCap, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_add, Nat.cast_sub hn, Nat.cast_one, Nat.cast_ofNat]
  have hbpow : (huge : ℚ) = (2 : ℚ) ^ 200 := by norm_num [huge]
  rw [← hbpow]
  field_simp

theorem Witness.coarse_forest {s : State} (w : Witness s) :
    (∏ r ∈ w.support, (((r : ℚ) + 1) / r)) ≤
      ∏ r ∈ terminalSet w.support, FleetReservedTerminalBudget.charge r := by
  let g : ℕ → ℕ := fun r => 2 * r - 1
  have large : ∀ r ∈ w.support, 1 < r := by
    intro r hr
    have := (w.primes_three r hr).2
    omega
  have growth : ∀ r ∈ w.support, 2 * r ≤ g r + 1 := by
    intro r hr
    have := large r hr
    dsimp [g]
    omega
  have first : ∀ r ∈ w.support, ∀ i ∈ w.support, r ∣ i + 1 → g r ≤ i := by
    intro r hr i hi edge
    have bound := FleetMinimumTerminal.prime_successor_growth
      (w.primes_three r hr).1 (w.primes_three i hi).1
      (w.primes_three r hr).2 (w.primes_three i hi).2 edge
    dsimp [g]
    omega
  have forest := FleetRefinedForest.refined_leaf_product w.support
    (terminalSet w.support) (terminalSet_subset w.support) large
    (terminalSet_child w.support) w.unique_parent g growth first
  apply forest.trans
  apply Finset.prod_le_prod
  · intro r hr
    have hrR := terminalSet_subset w.support hr
    have rr : (1 : ℚ) < r := by exact_mod_cast large r hrR
    have gg : (1 : ℚ) < g r := by
      have h : 2 * (r : ℚ) ≤ (g r : ℚ) + 1 := by exact_mod_cast growth r hrR
      linarith
    apply mul_nonneg
    · positivity
    · exact div_nonneg (by linarith) (by linarith)
  · intro r hr
    have hrR := terminalSet_subset w.support hr
    exact FleetRefinedForest.refined_charge_le r (g r) (large r hrR) (growth r hrR)

theorem Witness.need_lt_coarse_terminals {s : State} (w : Witness s) :
    s.need < ∏ r ∈ w.terminals, FleetReservedTerminalBudget.charge r := by
  have zlarge : 1 < w.reserved := by
    have := huge_large
    have := w.reserved_large
    omega
  have ez := FleetReservedTerminalBudget.terminal_charge_erase_le
    (terminalSet w.support) w.reserved
    (fun r hr => by
      have := (w.primes_three r (terminalSet_subset w.support hr)).2
      omega) zlarge
  have zcap : FleetReservedTerminalBudget.charge w.reserved ≤ seedCap :=
    FleetReservedTerminalBudget.charge_antitone
      (by have := huge_large; omega) w.reserved_large
  have prodnonneg : 0 ≤ ∏ r ∈ w.terminals, FleetReservedTerminalBudget.charge r := by
    apply Finset.prod_nonneg
    intro r hr
    apply FleetReservedTerminalBudget.charge_nonneg
    have := (w.primes_three r (w.terminals_subset hr)).2
    omega
  have bounded : (∏ r ∈ w.support, (((r : ℚ) + 1) / r)) ≤
      seedCap * (∏ r ∈ w.terminals, FleetReservedTerminalBudget.charge r) :=
    w.coarse_forest.trans (ez.trans (mul_le_mul_of_nonneg_right zcap prodnonneg))
  have lower := w.euler_lower.trans_le bounded
  rw [← s.need_seedCap, mul_comm s.need seedCap] at lower
  by_contra! bad
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left bad seedCap_positive.le)) lower

end FleetCertificate

end

section

open scoped BigOperators Classical

namespace FleetCertificate

theorem State.needDen_positive (s : State) : 0 < s.needDen := by
  dsimp [State.needDen]
  positivity

/-- The floor in the finite search cutoff is used only through exact integer
    division. Every larger minimum has a coarse product bound below need. -/
theorem State.beyond_cutoff (s : State) (r : ℕ)
    (need : s.needDen < s.needNum) (large : cutoff s < r) :
    2 * s.tokens.length + 3 < r ∧
    ((r : ℚ) + 1) / ((r : ℚ) - (2 * (s.tokens.length : ℚ) + 3)) ≤ s.need := by
  let T : ℕ := 2 * s.tokens.length + 4
  let d : ℕ := s.needNum - s.needDen
  let q : ℕ := T * s.needDen / d
  have dpos : 0 < d := by dsimp [d]; omega
  have div := Nat.mod_add_div (T * s.needDen) d
  have rem := Nat.mod_lt (T * s.needDen) dpos
  have floor : T * s.needDen < (q + 1) * d := by
    calc
      T * s.needDen = (T * s.needDen) % d + d * q := div.symm
      _ < d + d * q := Nat.add_lt_add_right rem _
      _ = (q + 1) * d := by ring
  have rbound : q + T < r := by
    dsimp [cutoff] at large
    dsimp [q, T, d]
    omega
  have rt : 2 * s.tokens.length + 3 < r := by
    have inner : 2 * s.tokens.length + 3 < T := by dsimp [T]; omega
    exact inner.trans ((Nat.le_add_left T q).trans_lt rbound)
  refine ⟨rt, ?_⟩
  have rtq : 2 * (s.tokens.length : ℚ) + 3 < r := by exact_mod_cast rt
  have denq : (0 : ℚ) < s.needDen := by exact_mod_cast s.needDen_positive
  have ndq : (d : ℚ) = (s.needNum : ℚ) - s.needDen :=
    Nat.cast_sub (Nat.le_of_lt need)
  have floorq : (T : ℚ) * s.needDen < ((q : ℚ) + 1) * d := by exact_mod_cast floor
  have rboundq : (q : ℚ) + T < r := by exact_mod_cast rbound
  have Tq : (T : ℚ) = 2 * (s.tokens.length : ℚ) + 4 := by dsimp [T]; push_cast; ring
  have dpq : (0 : ℚ) < d := by exact_mod_cast dpos
  dsimp [State.need]
  apply (div_le_div_iff₀ (by linarith :
    (0 : ℚ) < (r : ℚ) - (2 * (s.tokens.length : ℚ) + 3)) denq).mpr
  have multiplied := mul_lt_mul_of_pos_right rboundq dpq
  have numerator : (s.needNum : ℚ) = (s.needDen : ℚ) + d := by linarith only [ndq]
  rw [numerator]
  rw [Tq] at floorq multiplied
  nlinarith only [floorq, multiplied]

theorem Witness.minimum_le_cutoff {s : State} (w : Witness s) (r : ℕ)
    (minimum : ∀ q ∈ w.support, r ≤ q)
    (need : s.needDen < s.needNum) : r ≤ cutoff s := by
  by_contra! large
  have beyond := s.beyond_cutoff r need large
  have terminal := FleetCoarseCutoff.terminal_product_bound w.terminals r s.tokens.length
    beyond.1 (fun q hq => minimum q (w.terminals_subset hq)) w.nonpure_card
  have lower := w.need_lt_coarse_terminals
  exact (not_lt_of_ge (terminal.trans beyond.2)) lower

/-- The abundance test for an actual selected prime uses only the old state,
    before any proposed residual token list has been validated. -/
theorem Witness.choice_abundance {s : State} (w : Witness s) (r a d : ℕ)
    (member : r ∈ w.support) (dpos : 0 < d) (form : r + 1 = 2 ^ a * d) :
    2 ^ (s.exponent + a) * d < 9 * s.budget * r := by
  let A := ∏ q ∈ w.support.erase r, (q + 1)
  let B := ∏ q ∈ w.support.erase r, q
  let P := 2 ^ (w.p - s.exponent)
  have Bpos : 0 < B := Finset.prod_pos
    (fun q hq => w.support_positive q (Finset.mem_of_mem_erase hq))
  have BA : B ≤ A := FleetGapAfter383.prod_id_le_prod_succ (w.support.erase r)
  have Ppos : 0 < P := by dsimp [P]; positivity
  have two : 2 ^ w.p = P * 2 ^ s.exponent := by
    dsimp [P]
    rw [← pow_add, Nat.sub_add_cancel (w.exponent_small.trans w.p_large)]
  have balance : (P * 2 ^ s.exponent + 1) * (2 ^ a * d * A) =
      P * (9 * s.budget) * (r * B) := by
    have h := w.balance
    rw [← Finset.mul_prod_erase w.support (fun q : ℕ => q + 1) member,
      ← Finset.mul_prod_erase w.support (fun q : ℕ => q) member, form, two] at h
    exact h
  have positive : 0 < 2 ^ a * d * B := by positivity
  have prod : (P * B) * (2 ^ (s.exponent + a) * d) <
      (P * B) * (9 * s.budget * r) := by
    calc
      (P * B) * (2 ^ (s.exponent + a) * d) =
          (P * 2 ^ s.exponent) * (2 ^ a * d * B) := by rw [pow_add]; ring
      _ < (P * 2 ^ s.exponent + 1) * (2 ^ a * d * B) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) positive
      _ ≤ (P * 2 ^ s.exponent + 1) * (2 ^ a * d * A) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ BA)
      _ = (P * B) * (9 * s.budget * r) := by rw [balance]; ring
  exact Nat.lt_of_mul_lt_mul_left prod

/-- Every semantic counterexample follows an accepted branch. The Boolean
    procedure is allowed to retain composite or otherwise spurious choices. -/
theorem children_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State) (cs : List State)
    (accepted : children composite s = some cs) (counterexample : Counterexample s) :
    ∃ t ∈ cs, Counterexample t := by
  obtain ⟨w⟩ := counterexample
  have gate := children_gate composite s cs accepted
  have gateFacts : s.needDen < s.needNum ∧ cutoff s + 1 < 2 ^ exponentLimit ∧
      cutoff s < huge ∧ 3 < s.lower := of_decide_eq_true gate
  have nonempty : w.support.Nonempty := ⟨w.reserved, w.reserved_mem⟩
  let r := w.support.min' nonempty
  have member : r ∈ w.support := w.support.min'_mem nonempty
  have minimum : ∀ q ∈ w.support, r ≤ q := fun q hq => w.support.min'_le q hq
  have upper := w.minimum_le_cutoff r minimum gateFacts.1
  have small : r < huge := upper.trans_lt gateFacts.2.2.1
  have distinct : w.reserved ≠ r := by have := w.reserved_large; omega
  obtain ⟨a, d, apos, dpos, _dodd, form, divides⟩ :=
    FleetMinimumTerminal.minimum_dyadic_extraction w.p s.exponent s.budget w.support
      r w.reserved w.primes_three member minimum w.reserved_mem distinct
      w.seed_three w.reserve_three w.balance
  have enumerated : d ∈ divisorList s.tokens :=
    divisorList_complete s.tokens w.token_primes divides
  have powbound : 2 ^ a < 2 ^ exponentLimit := by
    have lower : 2 ^ a ≤ 2 ^ a * d := by
      simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left (2 ^ a) (Nat.succ_le_of_lt dpos)
    rw [← form] at lower
    exact lower.trans_lt ((Nat.succ_le_succ upper).trans_lt gateFacts.2.1)
  have amax : a < exponentLimit := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp powbound
  let c : Choice := ⟨d, a⟩
  have value : c.value = r := by dsimp [c, Choice.value]; rw [Nat.mul_comm d]; omega
  have raw : c ∈ rawChoices s := rawChoices_complete s d a enumerated apos (by omega)
      (by simpa only [← value, c, Choice.value] using (w.support_primes r member).2)
      (by simpa only [← value, c, Choice.value] using upper)
  have live : composite r = false := composite_false_of_prime composite sound r
    (w.support_primes r member).1
  have abundant := w.choice_abundance r a d member dpos form
  have active : choiceActive composite s c = true := by
    apply decide_eq_true
    rw [value]
    exact ⟨(w.support_primes r member).2, upper, live, abundant⟩
  have valid := choice_valid_facts s c (choice_valid_of_children composite s cs accepted c raw active)
  have next := w.erase r a d (c.rest s) member small form dpos valid.2.2.1.symm
    valid.2.2.2.2 valid.2.2.2.1
    (fun q hq => by
      obtain ⟨ne, hq⟩ := Finset.mem_erase.mp hq
      have lower := minimum q hq
      omega)
  refine ⟨c.child s, choice_child_mem composite s cs accepted c raw active, ?_⟩
  have same : c.child s = ⟨r :: c.rest s, s.exponent + a, r + 1⟩ := by
    simp only [Choice.child, value, c]
  rw [same]
  exact ⟨next⟩

end FleetCertificate

end

section

namespace W20CompositeOracle

/-- Binary modular exponentiation with an explicit recursion budget. -/
def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
      if e = 0 then 1 % m else
        let q := modPow fuel a (e / 2) m
        if e % 2 = 0 then (q * q) % m else (q * q * a) % m

theorem modPow_eq (fuel a e m : ℕ) (h : e < 2 ^ fuel) :
    modPow fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
      have he : e = 0 := by simpa using h
      subst e
      rfl
  | succ fuel ih =>
      by_cases hz : e = 0
      · subst e
        simp [modPow]
      · have hhalf : e / 2 < 2 ^ fuel := by
          rw [pow_succ] at h
          omega
        have hrec := ih (e / 2) hhalf
        by_cases heven : e % 2 = 0
        · have he : e / 2 + e / 2 = e := by omega
          have hp : a ^ e = a ^ (e / 2) * a ^ (e / 2) := by
            calc
              a ^ e = a ^ (e / 2 + e / 2) := congrArg (fun k : ℕ => a ^ k) he.symm
              _ = _ := pow_add a (e / 2) (e / 2)
          simp only [modPow, if_neg hz, if_pos heven, hrec]
          rw [hp]
          simp only [Nat.mul_mod, Nat.mod_mod]
        · have he : e / 2 + e / 2 + 1 = e := by omega
          have hp : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a := by
            calc
              a ^ e = a ^ (e / 2 + e / 2 + 1) := congrArg (fun k : ℕ => a ^ k) he.symm
              _ = _ := by rw [pow_succ, pow_add]
          simp only [modPow, if_neg hz, if_neg heven, hrec]
          rw [hp]
          simp only [Nat.mul_mod, Nat.mod_mod]

theorem fermat_mod (n a : ℕ) (hp : n.Prime) : a ^ n % n = a % n := by
  let : Fact n.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff' (a ^ n) a n).mp
  simpa only [Nat.cast_pow] using (ZMod.pow_card (a : ZMod n))

def properFactor (n d : ℕ) : Bool := decide (1 < d ∧ d < n ∧ n % d = 0)

theorem properFactor_sound {n d : ℕ} (h : properFactor n d = true) : ¬ n.Prime := by
  have hd : 1 < d ∧ d < n ∧ n % d = 0 := of_decide_eq_true h
  intro hp
  have hdiv : d ∣ n := Nat.dvd_of_mod_eq_zero hd.2.2
  rcases hp.eq_one_or_self_of_dvd d hdiv with he | he <;> omega

/-- The last nine factors cover the only observed base-two pseudoprimes not
already covered by the small-factor prefix. Each use rechecks divisibility. -/
def trialFactors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97,
   157, 733, 233, 223, 13367, 431, 2351, 6361, 179951]

def trialComposite (n : ℕ) : Bool := trialFactors.any (properFactor n)

theorem trialComposite_sound {n : ℕ} (h : trialComposite n = true) : ¬ n.Prime := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  exact properFactor_sound hd

/-- Values beyond64 bits remain unknown to this screen. -/
def fermatComposite (n : ℕ) : Bool :=
  decide (n < 2 ^ 64) && decide (modPow 64 2 n n ≠ 2 % n)

theorem fermatComposite_sound {n : ℕ} (h : fermatComposite n = true) : ¬ n.Prime := by
  have hh : decide (n < 2 ^ 64) = true ∧
      decide (modPow 64 2 n n ≠ 2 % n) = true := by
    simpa only [fermatComposite, Bool.and_eq_true] using h
  have hn : n < 2 ^ 64 := of_decide_eq_true hh.1
  have hne : modPow 64 2 n n ≠ 2 % n := of_decide_eq_true hh.2
  intro hp
  exact hne ((modPow_eq 64 2 n n hn).trans (fermat_mod n 2 hp))

def isComposite (n : ℕ) : Bool := trialComposite n || fermatComposite n

theorem isComposite_sound {n : ℕ} (h : isComposite n = true) : ¬ n.Prime := by
  have hh : trialComposite n = true ∨ fermatComposite n = true := by
    simpa only [isComposite, Bool.or_eq_true] using h
  rcases hh with h | h
  · exact trialComposite_sound h
  · exact fermatComposite_sound h

end W20CompositeOracle

end

section

namespace FleetCertificate

def refinedCharge (composite : ℕ → Bool) (r : ℕ) : ℚ :=
  (((r : ℚ) + 1) / r) *
    (((parentFloor composite r : ℚ) + 1) / ((parentFloor composite r : ℚ) - 1))

abbrev charge (composite : ℕ → Bool) (r : ℕ) : ℚ := refinedCharge composite r

theorem parentFloor_growth (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    2 * r ≤ parentFloor composite r + 1 := by
  have index := parentIndex_ge composite r
  have bound : 2 * r ≤ 2 * parentIndex composite r * r := by
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 index)
  have positive : 1 ≤ 2 * parentIndex composite r * r := by omega
  simpa only [parentFloor, Nat.sub_add_cancel positive] using bound

theorem parentFloor_one_lt (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    1 < parentFloor composite r := by
  have := parentFloor_growth composite r hr
  omega

theorem parentFloor_first (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime)
    (r i : ℕ) (rp : r.Prime) (ip : i.Prime) (r3 : 3 < r) (i3 : 3 < i)
    (edge : r ∣ i + 1) : parentFloor composite r ≤ i := by
  have index := parentIndex_ge composite r
  have K2 : 2 ≤ 2 * parentIndex composite r := by omega
  have excluded : ∀ k : ℕ, 2 ≤ k → k < 2 * parentIndex composite r →
      Even k → ¬ (k * r - 1).Prime := by
    intro k hk before even
    obtain ⟨j, hj⟩ := even
    have form : k = 2 * j := by omega
    have positive : 1 ≤ j := by omega
    have smaller : j < parentIndex composite r := by omega
    simpa only [form] using
      parentIndex_excludes composite sound r j positive smaller
  have bound := FleetSuccessorCertificates.parent_lower r
    (2 * parentIndex composite r) rp r3 K2 excluded i ip i3 edge
  dsimp [parentFloor]
  omega

theorem refinedCharge_le_coarse (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    refinedCharge composite r ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := by
  exact FleetRefinedForest.refined_charge_le r (parentFloor composite r) hr
    (parentFloor_growth composite r hr)

theorem euler_le_refinedCharge (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    ((r : ℚ) + 1) / r ≤ refinedCharge composite r := by
  have rr : (1 : ℚ) < r := by exact_mod_cast hr
  have gg : (1 : ℚ) < parentFloor composite r := by
    exact_mod_cast parentFloor_one_lt composite r hr
  have one : (1 : ℚ) ≤ ((parentFloor composite r : ℚ) + 1) /
      ((parentFloor composite r : ℚ) - 1) :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  have unonneg : (0 : ℚ) ≤ ((r : ℚ) + 1) / r := by positivity
  calc
    ((r : ℚ) + 1) / r = (((r : ℚ) + 1) / r) * 1 := by ring
    _ ≤ refinedCharge composite r := mul_le_mul_of_nonneg_left one unonneg

theorem refinedCharge_one_le (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    1 ≤ refinedCharge composite r := by
  have rr : (1 : ℚ) < r := by exact_mod_cast hr
  have first : (1 : ℚ) ≤ ((r : ℚ) + 1) / r :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  exact first.trans (euler_le_refinedCharge composite r hr)

theorem refinedCharge_nonneg (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    0 ≤ refinedCharge composite r := zero_le_one.trans (refinedCharge_one_le composite r hr)

theorem charge_le_generic (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    charge composite r ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) :=
  refinedCharge_le_coarse composite r hr

theorem charge_one_le (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    1 ≤ charge composite r := refinedCharge_one_le composite r hr

theorem charge_nonneg (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    0 ≤ charge composite r := refinedCharge_nonneg composite r hr

/-- The finite arithmetic check is a direct cross-multiplication certificate. -/
theorem chargeCheck_bound {composite : ℕ → Bool} {r C : ℕ}
    (h : chargeCheck composite r C = true) :
    refinedCharge composite r ≤ (C : ℚ) / scale := by
  have checked : 1 < r ∧ 0 < chargeDen composite r ∧
      scale * chargeNum composite r ≤ C * chargeDen composite r := of_decide_eq_true h
  have g1 : 1 ≤ parentFloor composite r :=
    (parentFloor_one_lt composite r checked.1).le
  have denpos : (0 : ℚ) < chargeDen composite r := by exact_mod_cast checked.2.1
  have scale_pos : (0 : ℚ) < scale := by norm_num [scale]
  have identity : refinedCharge composite r =
      (chargeNum composite r : ℚ) / (chargeDen composite r : ℚ) := by
    rw [refinedCharge, div_mul_div_comm]
    simp only [chargeNum, chargeDen, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub g1]
  rw [identity]
  apply (div_le_div_iff₀ denpos scale_pos).mpr
  have numeric : (scale : ℚ) * (chargeNum composite r : ℚ) ≤
      (C : ℚ) * (chargeDen composite r : ℚ) := by exact_mod_cast checked.2.2
  simpa only [mul_comm] using numeric

theorem dyadicFloor_succ (composite : ℕ → Bool) (d N : ℕ) (hd : 0 < d) :
    dyadicFloor composite d N + 1 = 2 ^ dyadicIndex composite d N * d := by
  have positive : 0 < d * 2 ^ dyadicIndex composite d N :=
    Nat.mul_pos hd (pow_pos (by decide) _)
  have one : 1 ≤ d * 2 ^ dyadicIndex composite d N := by omega
  rw [dyadicFloor, Nat.sub_add_cancel one, Nat.mul_comm]

theorem oddCost_succ (r : ℕ) :
    r + 1 = 2 ^ (r + 1).factorization 2 * FleetOddTerminalCost.oddCost r := by
  exact (Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2).symm

theorem oddCost_exponent_pos (r : ℕ) (rp : r.Prime) (r3 : 3 < r) :
    1 ≤ (r + 1).factorization 2 := by
  have odd := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
  have divisor : 2 ∣ r + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have positive : 0 < (r + 1).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero r) divisor
  exact Nat.succ_le_of_lt positive

/-- A later dyadic successor has coarse charge at most the first candidate's
Euler factor, so no monotonicity of the refined charge is assumed. -/
theorem refinedCharge_le_dyadic_price (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime)
    (r N d C : ℕ) (prime : r.Prime) (large : 3 < r) (lower : N ≤ r)
    (cost : d = FleetOddTerminalCost.oddCost r)
    (checked : chargeCheck composite (dyadicFloor composite d N) C = true) :
    refinedCharge composite r ≤ (C : ℚ) / scale := by
  subst d
  let d := FleetOddTerminalCost.oddCost r
  let a := (r + 1).factorization 2
  let r0 := dyadicFloor composite d N
  have dpos : 0 < d := FleetOddTerminalCost.oddCost_pos r
  have apos : 1 ≤ a := oddCost_exponent_pos r prime large
  have form : r + 1 = 2 ^ a * d := oddCost_succ r
  have candidate : d * 2 ^ a - 1 = r := by
    rw [Nat.mul_comm, ← form]
    omega
  have floor_le : r0 ≤ r := by
    have bound := dyadicFloor_le composite sound d N a apos
      (by simpa only [candidate] using lower) (by simpa only [candidate] using prime)
    simpa only [candidate] using bound
  have checks : 1 < r0 ∧ 0 < chargeDen composite r0 ∧
      scale * chargeNum composite r0 ≤ C * chargeDen composite r0 :=
    of_decide_eq_true checked
  have priced : refinedCharge composite r0 ≤ (C : ℚ) / scale := chargeCheck_bound checked
  rcases lt_or_eq_of_le floor_le with later | same
  · have form0 : r0 + 1 = 2 ^ dyadicIndex composite d N * d :=
      dyadicFloor_succ composite d N dpos
    have gap := FleetOddTerminalCost.dyadic_spacing r0 r
      (dyadicIndex composite d N) a d later form0 form
    have gapQ : 2 * (r0 : ℚ) + 1 ≤ r := by exact_mod_cast gap
    have rr : (1 : ℚ) < r := by exact_mod_cast (show 1 < r by omega)
    have r0r : (1 : ℚ) < r0 := by exact_mod_cast checks.1
    have later_bound : ((r : ℚ) + 1) / ((r : ℚ) - 1) ≤
        ((r0 : ℚ) + 1) / r0 := by
      apply (div_le_div_iff₀ (by linarith only [rr])
        (by linarith only [r0r])).mpr
      nlinarith only [gapQ]
    exact (refinedCharge_le_coarse composite r (by omega)).trans
      (later_bound.trans ((euler_le_refinedCharge composite r0 checks.1).trans priced))
  · simpa only [same] using priced

#print axioms refinedCharge_le_dyadic_price

end FleetCertificate

end

section

open scoped BigOperators

namespace FleetCertificate

def smallPureList (N : ℕ) : List ℕ :=
  smallPureExponents.filter (fun a => decide (N ≤ 2 ^ a - 1))

theorem smallPureExponent_two_le (a : ℕ) (ha : a ∈ smallPureExponents) : 2 ≤ a := by
  simp [smallPureExponents] at ha
  omega


#print axioms smallPureExponent_two_le

theorem mersenne_one_lt (a : ℕ) (ha : 2 ≤ a) : 1 < 2 ^ a - 1 := by
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  norm_num at bound
  omega


#print axioms mersenne_one_lt

theorem pure_price_bound (composite : ℕ → Bool) (N a : ℕ)
    (prices : purePriceChecks composite N = true)
    (ha : a ∈ smallPureExponents) (large : N ≤ 2 ^ a - 1) :
    refinedCharge composite (2 ^ a - 1) ≤
      (roundedCharge composite (2 ^ a - 1) : ℚ) / scale := by
  apply chargeCheck_bound
  have entry := all_true_of_mem _ _ prices ha
  simpa [large] using entry


#print axioms pure_price_bound

theorem roundedPureFinite_filter (composite : ℕ → Bool) (N : ℕ) :
    roundedPureFinite composite N =
      (smallPureList N).foldl (fun B a =>
        ceilDiv (B * roundedCharge composite (2 ^ a - 1)) scale) scale := rfl


#print axioms roundedPureFinite_filter

theorem pure_finite_list_bound (composite : ℕ → Bool) (N : ℕ) :
    ((smallPureList N).map (fun a =>
      (roundedCharge composite (2 ^ a - 1) : ℚ) / scale)).prod ≤
      (roundedPureFinite composite N : ℚ) / scale := by
  have positive : 0 < scale := by norm_num [scale]
  have rounded := FleetRoundedProduct.rounded_product_bound scale
    (fun n => ceilDiv n scale) (fun a => roundedCharge composite (2 ^ a - 1))
    positive (fun n => ceilDiv_cover n scale positive) (smallPureList N)
  rw [← roundedPureFinite_filter] at rounded
  exact rounded


#print axioms pure_finite_list_bound

theorem pure_tail_rounding :
    (2 : ℚ) ^ 61 / ((2 : ℚ) ^ 61 - 4) ≤ (roundedPureTail : ℚ) / scale := by
  decide +kernel


#print axioms pure_tail_rounding

/-- Every finite collection of pure terminal costs is bounded by the computed
    rounded Mersenne factor. The finite scan only excludes composites with a
    sound oracle; the infinite tail deliberately allows every exponent ≥61. -/
theorem pure_refined_product_bound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (E : Finset ℕ) (N : ℕ)
    (primes : ∀ r ∈ E, r.Prime) (large : ∀ r ∈ E, 3 < r)
    (lower : ∀ r ∈ E, N ≤ r)
    (powers : ∀ r ∈ E, ∃ a : ℕ, r + 1 = 2 ^ a)
    (small : smallPureCheck composite = true)
    (prices : purePriceChecks composite N = true) :
    (∏ r ∈ E, refinedCharge composite r) ≤ (roundedPure composite N : ℚ) / scale := by
  classical
  choose! exponent representation using powers
  let F := E.filter (fun r => exponent r < 61)
  let T := E.filter (fun r => 61 ≤ exponent r)
  let xs := smallPureList N
  let C := fun a : ℕ => roundedCharge composite (2 ^ a - 1)
  let A := F.image exponent

  have repr {r : ℕ} (hr : r ∈ E) : r = 2 ^ exponent r - 1 := by
    have eq := representation r hr
    omega

  have exponent_two {r : ℕ} (hr : r ∈ E) : 2 ≤ exponent r := by
    have rr := large r hr
    have form := representation r hr
    by_contra bad
    have cases : exponent r = 0 ∨ exponent r = 1 := by omega
    rcases cases with h | h <;> rw [h] at form <;> norm_num at form <;> omega

  have selected {r : ℕ} (hr : r ∈ F) : exponent r ∈ xs := by
    obtain ⟨hrE, short⟩ := Finset.mem_filter.mp hr
    have listed : exponent r ∈ smallPureExponents := by
      by_contra omitted
      have composite := smallPureCheck_sound composite sound small (exponent r)
        (exponent_two hrE) short omitted
      exact composite ((repr hrE) ▸ primes r hrE)
    apply List.mem_filter.mpr
    refine ⟨listed, ?_⟩
    exact decide_eq_true (by simpa only [← repr hrE] using lower r hrE)

  have injective : Set.InjOn exponent (F : Set ℕ) := by
    intro a ha b hb same
    have fa := representation a (Finset.mem_filter.mp ha).1
    have fb := representation b (Finset.mem_filter.mp hb).1
    rw [same] at fa
    omega

  have subset : A ⊆ xs.toFinset := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (selected hr)

  have one : ∀ a ∈ xs.toFinset, (1 : ℚ) ≤ (C a : ℚ) / scale := by
    intro a ha
    have member : a ∈ xs := List.mem_toFinset.mp ha
    obtain ⟨listed, in_range⟩ := List.mem_filter.mp member
    have in_range' : N ≤ 2 ^ a - 1 := of_decide_eq_true in_range
    exact (refinedCharge_one_le composite (2 ^ a - 1)
      (mersenne_one_lt a (smallPureExponent_two_le a listed))).trans
        (pure_price_bound composite N a prices listed in_range')

  have nodup : xs.Nodup := by
    exact (by decide : smallPureExponents.Nodup).filter _

  have finite_bound : (∏ r ∈ F, refinedCharge composite r) ≤
      (roundedPureFinite composite N : ℚ) / scale := by
    calc
      (∏ r ∈ F, refinedCharge composite r) ≤
          ∏ r ∈ F, (C (exponent r) : ℚ) / scale := by
        apply Finset.prod_le_prod
        · intro r hr
          exact refinedCharge_nonneg composite r (by have := large r (Finset.mem_filter.mp hr).1; omega)
        · intro r hr
          have hrE := (Finset.mem_filter.mp hr).1
          obtain ⟨listed, in_range⟩ := List.mem_filter.mp (selected hr)
          have bound := pure_price_bound composite N (exponent r) prices listed
            (of_decide_eq_true in_range)
          calc
            refinedCharge composite r = refinedCharge composite (2 ^ exponent r - 1) :=
              congrArg (refinedCharge composite) (repr hrE)
            _ ≤ (C (exponent r) : ℚ) / scale := bound
      _ = ∏ a ∈ A, (C a : ℚ) / scale := by
        dsimp [A]
        rw [Finset.prod_image injective]
      _ ≤ ∏ a ∈ xs.toFinset, (C a : ℚ) / scale :=
        FleetRoundedProduct.subset_product_le A xs.toFinset scale C subset one
      _ = (xs.map (fun a => (C a : ℚ) / scale)).prod := List.prod_toFinset _ nodup
      _ ≤ (roundedPureFinite composite N : ℚ) / scale := pure_finite_list_bound composite N

  have tail_powers : ∀ r ∈ T, ∃ a : ℕ, 61 ≤ a ∧ r + 1 = 2 ^ a := by
    intro r hr
    obtain ⟨hrE, long⟩ := Finset.mem_filter.mp hr
    exact ⟨exponent r, long, representation r hrE⟩

  have tail_bound : (∏ r ∈ T, refinedCharge composite r) ≤ (roundedPureTail : ℚ) / scale := by
    calc
      (∏ r ∈ T, refinedCharge composite r) ≤
          ∏ r ∈ T, (((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
        apply Finset.prod_le_prod
        · intro r hr
          exact refinedCharge_nonneg composite r (by have := large r (Finset.mem_filter.mp hr).1; omega)
        · intro r hr
          exact refinedCharge_le_coarse composite r (by have := large r (Finset.mem_filter.mp hr).1; omega)
      _ ≤ (2 : ℚ) ^ 61 / ((2 : ℚ) ^ 61 - 4) :=
        FleetPureTerminalTail.pure_charge_tail T 61 (by decide) tail_powers
      _ ≤ (roundedPureTail : ℚ) / scale := pure_tail_rounding

  have disjoint : Disjoint F T := by
    apply Finset.disjoint_left.mpr
    intro r hf ht
    have short := (Finset.mem_filter.mp hf).2
    have long := (Finset.mem_filter.mp ht).2
    omega
  have cover : F ∪ T = E := by
    ext r
    constructor
    · intro h
      rcases Finset.mem_union.mp h with hf | ht
      · exact (Finset.mem_filter.mp hf).1
      · exact (Finset.mem_filter.mp ht).1
    · intro hr
      by_cases short : exponent r < 61
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, short⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, Nat.le_of_not_gt short⟩)
  have tail_nonnegative : 0 ≤ ∏ r ∈ T, refinedCharge composite r := by
    apply Finset.prod_nonneg
    intro r hr
    exact refinedCharge_nonneg composite r (by have := large r (Finset.mem_filter.mp hr).1; omega)
  have positive : 0 < scale := by norm_num [scale]
  calc
    (∏ r ∈ E, refinedCharge composite r) =
        (∏ r ∈ F, refinedCharge composite r) * (∏ r ∈ T, refinedCharge composite r) := by
      rw [← cover, Finset.prod_union disjoint]
    _ ≤ ((roundedPureFinite composite N : ℚ) / scale) * ((roundedPureTail : ℚ) / scale) :=
      mul_le_mul finite_bound tail_bound tail_nonnegative (by positivity)
    _ ≤ (roundedPure composite N : ℚ) / scale :=
      FleetRoundedProduct.rounding_step scale (fun n => ceilDiv n scale) positive
        (fun n => ceilDiv_cover n scale positive) (roundedPureFinite composite N) roundedPureTail


#print axioms pure_refined_product_bound

end FleetCertificate

end

section

open scoped BigOperators Classical

namespace FleetCertificate

theorem Witness.refined_forest {s : State} (w : Witness s) (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) :
    (∏ r ∈ w.support, (((r : ℚ) + 1) / r)) ≤
      ∏ r ∈ terminalSet w.support, refinedCharge composite r := by
  apply FleetRefinedForest.refined_leaf_product w.support (terminalSet w.support)
    (terminalSet_subset w.support)
    (fun r hr => by have := (w.primes_three r hr).2; omega)
    (terminalSet_child w.support) w.unique_parent (parentFloor composite)
  · intro r hr
    apply parentFloor_growth
    have := (w.primes_three r hr).2
    omega
  · intro r hr i hi edge
    exact parentFloor_first composite sound r i (w.primes_three r hr).1
      (w.primes_three i hi).1 (w.primes_three r hr).2 (w.primes_three i hi).2 edge

theorem Witness.need_lt_refined_terminals {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime) :
    s.need < ∏ r ∈ w.terminals, refinedCharge composite r := by
  have zlarge : 1 < w.reserved := by
    have := huge_large
    have := w.reserved_large
    omega
  have zcap : refinedCharge composite w.reserved ≤ seedCap :=
    (refinedCharge_le_coarse composite w.reserved zlarge).trans
      (FleetReservedTerminalBudget.charge_antitone
        (by have := huge_large; omega) w.reserved_large)
  have erased := FleetRefinedForest.weighted_erase_cap (terminalSet w.support)
    w.reserved (refinedCharge composite) seedCap
    (fun r hr => refinedCharge_nonneg composite r (by
      have := (w.primes_three r (terminalSet_subset w.support hr)).2
      omega)) seedCap_one_le zcap
  have bounded := (w.refined_forest composite sound).trans erased
  have lower := w.euler_lower.trans_le bounded
  rw [← s.need_seedCap, mul_comm s.need seedCap] at lower
  by_contra! bad
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left bad seedCap_positive.le)) lower

end FleetCertificate

end

section

namespace FleetCertificate

def linearMinimum : List ℕ → ℕ
  | [] => 1
  | q :: qs => qs.foldl min q

def linearLower (N m q : ℕ) : ℕ := max N (2 * q * m - 1)

def linearIncrement (composite : ℕ → Bool) (N m q : ℕ) : ℕ :=
  max (roundedCharge composite (dyadicFloor composite q N) - scale)
    (ceilDiv scale (linearLower N m q - 1))

/-- Only the independently checked inequalities, not the proposal formula or
    minimum implementation, are used in the mathematical argument. -/
def linearChecks (composite : ℕ → Bool) (s : State) (m : ℕ) (W : ℕ → ℕ) : Bool :=
  s.tokens.all (fun q => decide (m ≤ q) &&
    chargeCheck composite (dyadicFloor composite q s.lower) (scale + W q) &&
    decide (scale ≤ W q * (linearLower s.lower m q - 1)))

theorem linearChecks_sound (composite : ℕ → Bool) (s : State) (m : ℕ) (W : ℕ → ℕ)
    (checks : linearChecks composite s m W = true) (q : ℕ) (hq : q ∈ s.tokens) :
    m ≤ q ∧ chargeCheck composite (dyadicFloor composite q s.lower) (scale + W q) = true ∧
      scale ≤ W q * (linearLower s.lower m q - 1) := by
  have entry := all_true_of_mem _ _ checks hq
  have row : decide (m ≤ q) = true ∧
      chargeCheck composite (dyadicFloor composite q s.lower) (scale + W q) = true ∧
      decide (scale ≤ W q * (linearLower s.lower m q - 1)) = true := by
    simpa only [Bool.and_eq_true, and_assoc] using entry
  exact ⟨of_decide_eq_true row.1, row.2.1, of_decide_eq_true row.2.2⟩

def linearWeights (composite : ℕ → Bool) (s : State) (m : ℕ) : List (ℕ × ℕ) :=
  s.tokens.map (fun q => (q, linearIncrement composite s.lower m q))

def linearRounded (ps : List ℕ) (W : ℕ → ℕ) : ℕ :=
  ps.foldl (fun B q => ceilDiv (B * (scale + W q)) scale) scale

def leafOKLinear (composite : ℕ → Bool) (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let weights := linearWeights composite s m
  let W := fun q => lookup q weights
  let nonpure := linearRounded s.tokens W
  let pure := roundedPure composite s.lower
  let combined := ceilDiv (nonpure * pure) scale
  smallPureCheck composite && linearChecks composite s m W &&
    purePriceChecks composite s.lower &&
    decide (combined * s.needDen < scale * s.needNum)

end FleetCertificate

end

section

open scoped BigOperators Classical

namespace FleetCertificate

def linearWeight (W : ℕ → ℕ) (q : ℕ) : ℚ :=
  ((scale + W q : ℕ) : ℚ) / scale

theorem linearWeight_eq (W : ℕ → ℕ) (q : ℕ) :
    linearWeight W q = 1 + (W q : ℚ) / scale := by
  have nz : (scale : ℚ) ≠ 0 := by exact_mod_cast scale_positive.ne'
  simp only [linearWeight, Nat.cast_add, add_div, div_self nz]

#print axioms linearWeight_eq

theorem linearWeight_one_le (W : ℕ → ℕ) (q : ℕ) : 1 ≤ linearWeight W q := by
  rw [linearWeight_eq]
  exact le_add_of_nonneg_right (by positivity)

theorem linearRounded_bound (ps : List ℕ) (W : ℕ → ℕ) :
    (ps.map (linearWeight W)).prod ≤ (linearRounded ps W : ℚ) / scale :=
  FleetRoundedProduct.rounded_product_bound scale (fun n => ceilDiv n scale)
    (fun q => scale + W q) scale_positive (fun n => ceilDiv_cover n scale scale_positive) ps

#print axioms linearRounded_bound

/-- One token pays half the generic charge excess of a composite cost. -/
theorem linear_reciprocal_bound (W r L : ℕ) (rlarge : 1 < r) (Le : L ≤ r)
    (cert : scale ≤ W * (L - 1)) :
    (1 : ℚ) / ((r : ℚ) - 1) ≤ (W : ℚ) / scale := by
  have rgt : (1 : ℚ) < r := by exact_mod_cast rlarge
  have den : (0 : ℚ) < (r : ℚ) - 1 := sub_pos.mpr rgt
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have mono : L - 1 ≤ r - 1 := Nat.sub_le_sub_right Le 1
  have bound := cert.trans (Nat.mul_le_mul_left W mono)
  have casted : (scale : ℚ) ≤ (W : ℚ) * ((r - 1 : ℕ) : ℚ) := by exact_mod_cast bound
  rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at casted
  exact (div_le_div_iff₀ den hs).mpr (by simpa only [one_mul] using casted)

#print axioms linear_reciprocal_bound

private theorem add_two_increments (h a b z : ℚ) (ha : h ≤ a) (hb : h ≤ b)
    (hz : 0 ≤ z) : 1 + (h + h) ≤ 1 + (a + (b + z)) := by
  linarith only [ha, hb, hz]

/-- The two charged occurrences need not have different prime values. -/
theorem linear_two_factors_pay (W : ℕ → ℕ) (q t : ℕ) (rest : List ℕ) (r : ℕ)
    (rlarge : 1 < r)
    (hq : (1 : ℚ) / ((r : ℚ) - 1) ≤ (W q : ℚ) / scale)
    (ht : (1 : ℚ) / ((r : ℚ) - 1) ≤ (W t : ℚ) / scale) :
    ((r : ℚ) + 1) / ((r : ℚ) - 1) ≤
      ((q :: t :: rest).map (linearWeight W)).prod := by
  let x := fun p : ℕ => (W p : ℚ) / scale
  have hx : ∀ p, 0 ≤ x p := fun _ => by dsimp [x]; positivity
  have rgt : (1 : ℚ) < r := by exact_mod_cast rlarge
  have den : (r : ℚ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr rgt)
  have form : ((r : ℚ) + 1) / ((r : ℚ) - 1) =
      1 + (1 / ((r : ℚ) - 1) + 1 / ((r : ℚ) - 1)) := by
    field_simp [den] <;> ring
  have extra := FleetSeparableTokenBound.list_sum_nonneg x hx rest
  have add : 1 + (1 / ((r : ℚ) - 1) + 1 / ((r : ℚ) - 1)) ≤
      1 + (((q :: t :: rest).map x).sum) := by
    simp only [List.map_cons, List.sum_cons]
    exact add_two_increments (1 / ((r : ℚ) - 1)) (x q) (x t)
      (rest.map x).sum hq ht extra
  have weigh : (fun p => 1 + x p) = linearWeight W :=
    funext (fun p => (linearWeight_eq W p).symm)
  rw [form]
  exact add.trans (by
    have paid := FleetSeparableTokenBound.one_add_sum_le_prod x hx (q :: t :: rest)
    rw [weigh] at paid
    exact paid)

#print axioms linear_two_factors_pay

theorem linear_cost_covered (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State)
    (psprime : ∀ q ∈ s.tokens, q.Prime) (m : ℕ) (W : ℕ → ℕ)
    (checks : linearChecks composite s m W = true)
    (r : ℕ) (rp : r.Prime) (rlarge : 3 < r) (lower : s.lower ≤ r)
    (big : 1 < FleetOddTerminalCost.oddCost r)
    (budget : FleetOddTerminalCost.oddCost r ∣ s.budget) :
    refinedCharge composite r ≤ FleetSeparableTokenBound.primeWeight (linearWeight W)
      (FleetOddTerminalCost.oddCost r) := by
  let d := FleetOddTerminalCost.oddCost r
  have dpos : 0 < d := FleetOddTerminalCost.oddCost_pos r
  have dprod : d.primeFactorsList.prod = d := Nat.prod_primeFactorsList dpos.ne'
  have tokenpos := FleetSeparableTokenBound.prime_tokens_prod_pos s.tokens psprime
  have sub := Nat.primeFactorsList_sublist_of_dvd budget tokenpos.ne'
  have perm := Nat.primeFactorsList_unique (n := s.budget) (l := s.tokens) rfl psprime
  have member : ∀ q ∈ d.primeFactorsList, q ∈ s.tokens := by
    intro q hq
    exact perm.mem_iff.mpr (sub.subset hq)
  have twice : 2 * d ≤ r + 1 := by
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) (oddCost_exponent_pos r rp rlarge)
    have prod := Nat.mul_le_mul_right d power
    calc
      2 * d ≤ 2 ^ (r+1).factorization 2 * d := by simpa only [pow_one] using prod
      _ = r+1 := (oddCost_succ r).symm
  change refinedCharge composite r ≤ (d.primeFactorsList.map (linearWeight W)).prod
  cases factors : d.primeFactorsList with
  | nil =>
    have impossible : 1 = d := by simpa only [factors, List.prod_nil] using dprod
    exact False.elim (by change 1 < d at big; omega)
  | cons q qs =>
    have hq : q ∈ s.tokens := member q (by rw [factors]; exact List.mem_cons_self)
    have rowq := linearChecks_sound composite s m W checks q hq
    cases qs with
    | nil =>
      have eq : q = d := by simpa only [factors, List.prod_cons, List.prod_nil, mul_one] using dprod
      have priced := refinedCharge_le_dyadic_price composite sound r s.lower q (scale + W q)
        rp rlarge lower eq rowq.2.1
      simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        linearWeight] using priced
    | cons t rest =>
      have ht : t ∈ s.tokens := member t (by rw [factors]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have rowt := linearChecks_sound composite s m W checks t ht
      have restprime : ∀ a ∈ rest, a.Prime := by
        intro a ha
        apply psprime a
        exact member a (by rw [factors]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
      have restpos := FleetSeparableTokenBound.prime_tokens_prod_pos rest restprime
      have eq : q * (t * rest.prod) = d := by
        simpa only [factors, List.prod_cons] using dprod
      have qt : q * t ≤ d := by
        calc
          q * t = (q * t) * 1 := (mul_one _).symm
          _ ≤ (q * t) * rest.prod := Nat.mul_le_mul_left _ restpos
          _ = d := by simpa only [mul_assoc] using eq
      have qm : q * m ≤ d := (Nat.mul_le_mul_left q rowt.1).trans qt
      have tm : t * m ≤ d := (Nat.mul_le_mul_left t rowq.1).trans (by simpa only [mul_comm t q] using qt)
      have threshold (u : ℕ) (hu : u * m ≤ d) : linearLower s.lower m u ≤ r := by
        have dbl := (Nat.mul_le_mul_left 2 hu).trans twice
        have h : 2 * u * m - 1 ≤ r := by rw [mul_assoc]; omega
        exact max_le lower h
      have hqpay := linear_reciprocal_bound (W q) r (linearLower s.lower m q)
        (by omega) (threshold q qm) rowq.2.2
      have htpay := linear_reciprocal_bound (W t) r (linearLower s.lower m t)
        (by omega) (threshold t tm) rowt.2.2
      exact (refinedCharge_le_coarse composite r (by omega)).trans
        (linear_two_factors_pay W q t rest r (by omega) hqpay htpay)

#print axioms linear_cost_covered

theorem Witness.nonpure_linear_bound {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (m : ℕ) (W : ℕ → ℕ) (checks : linearChecks composite s m W = true) :
    (∏ r ∈ w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a),
      refinedCharge composite r) ≤ (linearRounded s.tokens W : ℚ) / scale := by
  let Q := w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)
  have sub : Q ⊆ w.terminals := Finset.filter_subset _ _
  have budget : (∏ r ∈ Q, FleetOddTerminalCost.oddCost r) ∣ s.budget :=
    (Finset.prod_dvd_prod_of_subset Q w.terminals FleetOddTerminalCost.oddCost sub).trans
      w.terminal_odd_budget
  have large : ∀ r ∈ Q, 1 < FleetOddTerminalCost.oddCost r :=
    fun r hr => FleetOddTerminalCost.oddCost_gt_one r (Finset.mem_filter.mp hr).2
  have covered : ∀ r ∈ Q, refinedCharge composite r ≤
      FleetSeparableTokenBound.primeWeight (linearWeight W) (FleetOddTerminalCost.oddCost r) := by
    intro r hr
    have h := w.terminals_subset (sub hr)
    exact linear_cost_covered composite sound s w.token_primes m W checks r
      (w.primes_three r h).1 (w.primes_three r h).2 (w.support_primes r h).2 (large r hr)
      ((Finset.dvd_prod_of_mem FleetOddTerminalCost.oddCost hr).trans budget)
  have paid := FleetSeparableTokenBound.prod_le_token_product s.tokens w.token_primes
    (linearWeight W) (linearWeight_one_le W) Q FleetOddTerminalCost.oddCost
    (refinedCharge composite) large (fun r hr => refinedCharge_nonneg composite r (by
      have := (w.primes_three r (w.terminals_subset (sub hr))).2
      omega)) covered budget
  exact paid.trans (linearRounded_bound s.tokens W)

#print axioms Witness.nonpure_linear_bound

/-- Common closing step for any established nonpure token-product bound. -/
theorem Witness.false_of_nonpure_cap {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (nonpure : ℕ)
    (covered : (∏ r ∈ w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a),
      refinedCharge composite r) ≤ (nonpure : ℚ) / scale)
    (small : smallPureCheck composite = true)
    (prices : purePriceChecks composite s.lower = true)
    (numeric : ceilDiv (nonpure * roundedPure composite s.lower) scale * s.needDen <
      scale * s.needNum) : False := by
  let P := w.terminals.filter (fun r => ∃ a : ℕ, r + 1 = 2 ^ a)
  let Q := w.terminals \ P
  let pure := roundedPure composite s.lower
  let combined := ceilDiv (nonpure * pure) scale
  have sub : P ⊆ w.terminals := Finset.filter_subset _ _
  have Qeq : Q = w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a) := by
    ext r
    simp only [Q, P, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have qcap : (∏ r ∈ Q, refinedCharge composite r) ≤ (nonpure : ℚ) / scale := by
    rw [Qeq]
    exact covered
  have pcap : (∏ r ∈ P, refinedCharge composite r) ≤ (pure : ℚ) / scale :=
    pure_refined_product_bound composite sound P s.lower
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).1)
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).2)
      (fun r hr => (w.support_primes r (w.terminals_subset (sub hr))).2)
      (fun _ hr => (Finset.mem_filter.mp hr).2) small prices
  have bounded : (∏ r ∈ w.terminals, refinedCharge composite r) ≤
      (combined : ℚ) / scale := by
    calc
      (∏ r ∈ w.terminals, refinedCharge composite r) =
          (∏ r ∈ Q, refinedCharge composite r) * (∏ r ∈ P, refinedCharge composite r) :=
        (Finset.prod_sdiff sub).symm
      _ ≤ ((nonpure : ℚ) / scale) * ((pure : ℚ) / scale) := by
        apply mul_le_mul qcap pcap
        · exact Finset.prod_nonneg (fun r hr => refinedCharge_nonneg composite r (by
            have := (w.primes_three r (w.terminals_subset (sub hr))).2
            omega))
        · positivity
      _ ≤ (combined : ℚ) / scale :=
        FleetRoundedProduct.rounding_step scale (fun n => ceilDiv n scale) scale_positive
          (fun n => ceilDiv_cover n scale scale_positive) nonpure pure
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have hd : (0 : ℚ) < s.needDen := by exact_mod_cast s.needDen_positive
  have crossed : (combined : ℚ) * s.needDen < (scale : ℚ) * s.needNum := by
    exact_mod_cast numeric
  have final : (combined : ℚ) / scale < s.need := by
    change (combined : ℚ) / scale < (s.needNum : ℚ) / s.needDen
    exact (div_lt_div_iff₀ hs hd).mpr (by simpa only [mul_comm] using crossed)
  exact (not_lt_of_ge bounded) ((w.need_lt_refined_terminals composite sound).trans' final)

#print axioms Witness.false_of_nonpure_cap

theorem leafOKLinear_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State)
    (accepted : leafOKLinear composite s = true) : ¬ Counterexample s := by
  rintro ⟨w⟩
  let m := linearMinimum s.tokens
  let W := fun q => lookup q (linearWeights composite s m)
  let nonpure := linearRounded s.tokens W
  have checks : smallPureCheck composite = true ∧ linearChecks composite s m W = true ∧
      purePriceChecks composite s.lower = true ∧
      decide (ceilDiv (nonpure * roundedPure composite s.lower) scale * s.needDen <
        scale * s.needNum) = true := by
    simpa only [leafOKLinear, Bool.and_eq_true, and_assoc] using accepted
  exact w.false_of_nonpure_cap composite sound nonpure
    (w.nonpure_linear_bound composite sound m W checks.2.1)
    checks.1 checks.2.2.1 (of_decide_eq_true checks.2.2.2)

#print axioms leafOKLinear_sound

end FleetCertificate

end

section

namespace FleetCertificate

def checkPlan {α : Type*} (firstLeaf secondLeaf : α → Bool)
    (children : α → Option (List α)) : List ℕ → List α → Bool
  | [], pending => pending.isEmpty
  | _ :: _, [] => false
  | 0 :: code, s :: pending =>
      if firstLeaf s then checkPlan firstLeaf secondLeaf children code pending else false
  | 1 :: code, s :: pending =>
      if secondLeaf s then checkPlan firstLeaf secondLeaf children code pending else false
  | (k + 2) :: code, s :: pending =>
      match children s with
      | none => false
      | some cs => if cs.length = k then
          checkPlan firstLeaf secondLeaf children code (cs ++ pending) else false

/-- A successful finite plan excludes every semantic counterexample on its
    initial stack. In particular, a plan cannot silently drop a child, and an
    empty child list is accepted only through successful child computation. -/
theorem checkPlan_sound {α : Type*} (Bad : α → Prop) (firstLeaf secondLeaf : α → Bool)
    (children : α → Option (List α))
    (first_sound : ∀ s, firstLeaf s = true → ¬ Bad s)
    (second_sound : ∀ s, secondLeaf s = true → ¬ Bad s)
    (step_sound : ∀ s cs, children s = some cs → Bad s → ∃ t ∈ cs, Bad t) :
    ∀ code pending, checkPlan firstLeaf secondLeaf children code pending = true →
      ∀ s ∈ pending, ¬ Bad s := by
  intro code
  induction code with
  | nil =>
    intro pending accepted
    cases pending with
    | nil => simp
    | cons s pending => simp [checkPlan] at accepted
  | cons op code ih =>
    intro pending accepted
    cases pending with
    | nil => simp
    | cons s pending =>
      cases op with
      | zero =>
        by_cases hit : firstLeaf s = true
        · have rest : checkPlan firstLeaf secondLeaf children code pending = true := by
            simpa [checkPlan, hit] using accepted
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact first_sound _ hit
          · exact ih pending rest t ht
        · simp [checkPlan, hit] at accepted
      | succ op =>
        cases op with
        | zero =>
          by_cases hit : secondLeaf s = true
          · have rest : checkPlan firstLeaf secondLeaf children code pending = true := by
              simpa [checkPlan, hit] using accepted
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact second_sound _ hit
            · exact ih pending rest t ht
          · simp [checkPlan, hit] at accepted
        | succ k =>
          cases child : children s with
          | none => simp [checkPlan, child] at accepted
          | some cs =>
            by_cases arity : cs.length = k
            · have rest : checkPlan firstLeaf secondLeaf children code (cs ++ pending) = true := by
                simpa [checkPlan, child, arity] using accepted
              have closed := ih (cs ++ pending) rest
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · intro bad
                obtain ⟨u, hu, next⟩ := step_sound _ cs child bad
                exact closed u (List.mem_append.mpr (Or.inl hu)) next
              · exact closed t (List.mem_append.mpr (Or.inr ht))
            · simp [checkPlan, child, arity] at accepted

theorem checkPlan_root_sound {α : Type*} (Bad : α → Prop)
    (firstLeaf secondLeaf : α → Bool) (children : α → Option (List α))
    (first_sound : ∀ s, firstLeaf s = true → ¬ Bad s)
    (second_sound : ∀ s, secondLeaf s = true → ¬ Bad s)
    (step_sound : ∀ s cs, children s = some cs → Bad s → ∃ t ∈ cs, Bad t)
    (code : List ℕ) (root : α)
    (accepted : checkPlan firstLeaf secondLeaf children code [root] = true) : ¬ Bad root :=
  checkPlan_sound Bad firstLeaf secondLeaf children first_sound second_sound step_sound
    code [root] accepted root List.mem_cons_self

#print axioms checkPlan_root_sound

end FleetCertificate

end

section

namespace FleetCertificate

def leafOKLinearDirect (composite : ℕ → Bool) (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let nonpure := linearRounded s.tokens (linearIncrement composite s.lower m)
  let combined := ceilDiv (nonpure * roundedPure composite s.lower) scale
  decide (combined * s.needDen < scale * s.needNum)

end FleetCertificate

end

section

namespace FleetCertificate

theorem linear_all_intro {α : Type*} (p : α → Bool) (xs : List α)
    (h : ∀ a ∈ xs, p a = true) : xs.all p = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have head := h a List.mem_cons_self
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.all_cons, head, tail] <;> rfl

#print axioms linear_all_intro

theorem fold_min_le_head (xs : List ℕ) (b : ℕ) : xs.foldl min b ≤ b := by
  induction xs generalizing b with
  | nil => exact le_rfl
  | cons a xs ih => exact (ih (min b a)).trans (min_le_left _ _)

theorem fold_min_le_member (xs : List ℕ) (b a : ℕ) (ha : a ∈ xs) :
    xs.foldl min b ≤ a := by
  induction xs generalizing b with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | tail
    · exact (fold_min_le_head xs _).trans (min_le_right _ _)
    · exact ih (min b x) tail

#print axioms fold_min_le_member

theorem linearMinimum_le (ps : List ℕ) (q : ℕ) (hq : q ∈ ps) : linearMinimum ps ≤ q := by
  cases ps with
  | nil => simp at hq
  | cons p ps =>
    rcases List.mem_cons.mp hq with rfl | tail
    · exact fold_min_le_head ps _
    · exact fold_min_le_member ps p q tail

#print axioms linearMinimum_le

theorem roundedCharge_checked_of_le (composite : ℕ → Bool) (r C : ℕ)
    (large : 1 < r) (cover : roundedCharge composite r ≤ C) :
    chargeCheck composite r C = true := by
  have g := parentFloor_one_lt composite r large
  have den : 0 < chargeDen composite r :=
    Nat.mul_pos (Nat.zero_lt_one.trans large) (Nat.sub_pos_of_lt g)
  have hi := ceilDiv_cover (scale * chargeNum composite r) (chargeDen composite r) den
  apply decide_eq_true
  exact ⟨large, den, hi.trans (Nat.mul_le_mul_right _ cover)⟩

#print axioms roundedCharge_checked_of_le

theorem dyadicFloor_one_lt_of_token (composite : ℕ → Bool) (q N : ℕ) (prime : q.Prime) :
    1 < dyadicFloor composite q N := by
  have exponent : 1 ≤ dyadicIndex composite q N := scan_ge _ 100 1
  have power : 2 ≤ 2 ^ dyadicIndex composite q N := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) exponent
  have product : 4 ≤ q * 2 ^ dyadicIndex composite q N :=
    Nat.mul_le_mul prime.two_le power
  change 1 < q * 2 ^ dyadicIndex composite q N - 1
  omega

#print axioms dyadicFloor_one_lt_of_token

theorem linearChecks_by_construction (composite : ℕ → Bool) (s : State)
    (primes : ∀ q ∈ s.tokens, q.Prime) (large : 3 < s.lower) :
    linearChecks composite s (linearMinimum s.tokens)
      (linearIncrement composite s.lower (linearMinimum s.tokens)) = true := by
  let m := linearMinimum s.tokens
  let W := linearIncrement composite s.lower m
  apply linear_all_intro
  intro q hq
  have minimum := linearMinimum_le s.tokens q hq
  let first := dyadicFloor composite q s.lower
  let L := linearLower s.lower m q
  have base : s.lower ≤ L := le_max_left _ _
  have den : 0 < L-1 := by omega
  have pad : roundedCharge composite first - scale ≤ W q := le_max_left _ _
  have price : roundedCharge composite first ≤ scale + W q := by omega
  have first_check := roundedCharge_checked_of_le composite first (scale + W q)
    (dyadicFloor_one_lt_of_token composite q s.lower (primes q hq)) price
  have half : ceilDiv scale (L-1) ≤ W q := le_max_right _ _
  have cover := (ceilDiv_cover scale (L-1) den).trans (Nat.mul_le_mul_right (L-1) half)
  have h : (decide (m ≤ q) && chargeCheck composite first (scale + W q) &&
      decide (scale ≤ W q * (L-1))) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨decide_eq_true minimum, first_check⟩, decide_eq_true cover⟩
  exact h

#print axioms linearChecks_by_construction

theorem purePriceChecks_by_construction (composite : ℕ → Bool) (N : ℕ) :
    purePriceChecks composite N = true := by
  apply linear_all_intro
  intro a ha
  by_cases included : N ≤ 2 ^ a - 1
  · simp only [if_pos included]
    exact roundedCharge_checked_of_le composite _ _
      (mersenne_one_lt a (smallPureExponent_two_le a ha)) le_rfl
  · simp only [if_neg included]

#print axioms purePriceChecks_by_construction

theorem leafOKLinearDirect_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime)
    (small : smallPureCheck composite = true) (s : State)
    (accepted : leafOKLinearDirect composite s = true) : ¬ Counterexample s := by
  rintro ⟨w⟩
  let m := linearMinimum s.tokens
  let W := linearIncrement composite s.lower m
  let nonpure := linearRounded s.tokens W
  exact w.false_of_nonpure_cap composite sound nonpure
    (w.nonpure_linear_bound composite sound m W
      (linearChecks_by_construction composite s w.token_primes w.lower_large))
    small (purePriceChecks_by_construction composite s.lower) (of_decide_eq_true accepted)

#print axioms leafOKLinearDirect_sound

end FleetCertificate

end



section


/- UNCOMPILED NUMERICAL ALTERNATIVE. Requires Core, Engine, Bounds, and Linear.
The singleton charge uses the dyadic floor and the generic reciprocal bound;
no parent candidate is scanned. Token increments are added, not rounded in a
product. A separate semantic proof justifies the cheaper comparison. -/
namespace FleetCertificate

def coarseSumIncrement (composite : ℕ → Bool) (N m q : ℕ) : ℕ :=
  max (ceilDiv (2 * scale) (dyadicFloor composite q N - 1))
    (ceilDiv scale (linearLower N m q - 1))

def coarseSumTotal (composite : ℕ → Bool) (s : State) : ℕ :=
  (s.tokens.map (coarseSumIncrement composite s.lower (linearMinimum s.tokens))).sum

/-- If U is the sum of the S-scaled token increments, nonpure product ≤S/(S-U).
The extra numerator unit in (P+1) covers the fixed correction in State.need. -/
def leafOKCoarseSum (composite : ℕ → Bool) (s : State) : Bool :=
  let U := coarseSumTotal composite s
  let P := roundedPure composite s.lower
  let T := 2 ^ s.exponent
  let K := 9 * s.budget
  decide (U < scale ∧ K ≤ 2 * T ∧ (P + 1) * T < K * (scale - U))

end FleetCertificate

end

section


/- UNCOMPILED V3 REPLACEMENT for CoarseSumSemantics.lean (same public API). Uses CertificateCoarseSum, LinearLeafSemantics,
LinearDirectSemantics and their mathematical dependencies. The cheap leaf is a
sufficient cap using only the original dyadic scan and the universal charge
bound; a code-1 leaf may still use the existing full direct producer. -/
open scoped BigOperators Classical

namespace FleetCertificate

/-- The direct crossing criterion is also sufficient for its Boolean check. -/
theorem chargeCheck_of_upper_bound (composite : ℕ → Bool) (r C : ℕ)
    (large : 1 < r) (bound : refinedCharge composite r ≤ (C : ℚ) / scale) :
    chargeCheck composite r C = true := by
  have g := parentFloor_one_lt composite r large
  have g1 : 1 ≤ parentFloor composite r := g.le
  have den : 0 < chargeDen composite r :=
    Nat.mul_pos (Nat.zero_lt_one.trans large) (Nat.sub_pos_of_lt g)
  have denQ : (0 : ℚ) < chargeDen composite r := by exact_mod_cast den
  have scaleQ : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have identity : refinedCharge composite r =
      (chargeNum composite r : ℚ) / (chargeDen composite r : ℚ) := by
    rw [refinedCharge, div_mul_div_comm]
    simp only [chargeNum, chargeDen, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub g1]
  rw [identity] at bound
  have crossed := (div_le_div_iff₀ denQ scaleQ).mp bound
  have num : (scale : ℚ) * (chargeNum composite r : ℚ) ≤
      (C : ℚ) * (chargeDen composite r : ℚ) := by simpa only [mul_comm] using crossed
  apply decide_eq_true
  exact ⟨large, den, by exact_mod_cast num⟩

theorem coarseSum_price (composite : ℕ → Bool) (r W : ℕ) (large : 1 < r)
    (cover : 2 * scale ≤ W * (r - 1)) :
    chargeCheck composite r (scale + W) = true := by
  have rr : (1 : ℚ) < r := by exact_mod_cast large
  have den : (0 : ℚ) < (r : ℚ) - 1 := sub_pos.mpr rr
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have crossed : (2 : ℚ) * scale ≤ (W : ℚ) * ((r - 1 : ℕ) : ℚ) := by
    exact_mod_cast cover
  rw [Nat.cast_sub large.le, Nat.cast_one] at crossed
  have excess : (2 : ℚ) / ((r : ℚ) - 1) ≤ (W : ℚ) / scale :=
    (div_le_div_iff₀ den hs).mpr crossed
  have generic : ((r : ℚ) + 1) / ((r : ℚ) - 1) = 1 + 2 / ((r : ℚ) - 1) := by
    field_simp [den.ne'] <;> ring
  apply chargeCheck_of_upper_bound composite r (scale + W) large
  apply (refinedCharge_le_coarse composite r large).trans
  rw [generic, Nat.cast_add, add_div, div_self hs.ne']
  simpa only [add_comm] using add_le_add_left excess 1

theorem coarseSumChecks_by_construction (composite : ℕ → Bool) (s : State)
    (primes : ∀ q ∈ s.tokens, q.Prime) (large : 3 < s.lower) :
    linearChecks composite s (linearMinimum s.tokens)
      (coarseSumIncrement composite s.lower (linearMinimum s.tokens)) = true := by
  let m := linearMinimum s.tokens
  let W := coarseSumIncrement composite s.lower m
  apply linear_all_intro
  intro q hq
  let r := dyadicFloor composite q s.lower
  let L := linearLower s.lower m q
  have rlarge : 1 < r := dyadicFloor_one_lt_of_token composite q s.lower (primes q hq)
  have rden : 0 < r - 1 := by omega
  have Lge : s.lower ≤ L := le_max_left _ _
  have Lden : 0 < L - 1 := by omega
  have first : ceilDiv (2 * scale) (r - 1) ≤ W q := le_max_left _ _
  have second : ceilDiv scale (L - 1) ≤ W q := le_max_right _ _
  have firstPaid := (ceilDiv_cover (2 * scale) (r - 1) rden).trans
    (Nat.mul_le_mul_right (r - 1) first)
  have secondPaid := (ceilDiv_cover scale (L - 1) Lden).trans
    (Nat.mul_le_mul_right (L - 1) second)
  have row : (decide (m ≤ q) && chargeCheck composite r (scale + W q) &&
      decide (scale ≤ W q * (L - 1))) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨decide_eq_true (linearMinimum_le s.tokens q hq),
      coarseSum_price composite r (W q) rlarge firstPaid⟩, decide_eq_true secondPaid⟩
  exact row

/-- Multiplying out shows that the omitted terms in
    product(1+x_i) * (1-sum x_i) ≤ 1 all have the favorable sign. -/
theorem prod_one_add_mul_one_sub_sum (x : ℕ → ℚ)
    (nonnegative : ∀ q, 0 ≤ x q) (xs : List ℕ) :
    (xs.map (fun q => 1 + x q)).prod * (1 - (xs.map x).sum) ≤ 1 := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    let u := (xs.map x).sum
    let p := (xs.map (fun a => 1 + x a)).prod
    have hu : 0 ≤ u := FleetSeparableTokenBound.list_sum_nonneg x nonnegative xs
    have hp : 0 ≤ p := by
      have h := FleetSeparableTokenBound.list_prod_one_le
        (fun a => 1 + x a) (fun a => le_add_of_nonneg_right (nonnegative a)) xs
      exact zero_le_one.trans h
    have step : (1 + x q) * (1 - (x q + u)) ≤ 1 - u := by
      nlinarith only [sq_nonneg (x q), mul_nonneg (nonnegative q) hu]
    change ((1 + x q) * p) * (1 - (x q + u)) ≤ 1
    calc
      ((1 + x q) * p) * (1 - (x q + u)) =
          p * ((1 + x q) * (1 - (x q + u))) := by ring
      _ ≤ p * (1 - u) := mul_le_mul_of_nonneg_left step hp
      _ ≤ 1 := ih

theorem coarseSum_scaled_sum (W : ℕ → ℕ) (ps : List ℕ) :
    (ps.map (fun q => (W q : ℚ) / scale)).sum =
      (((ps.map W).sum : ℕ) : ℚ) / scale := by
  induction ps with
  | nil => simp
  | cons q ps ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]

theorem coarseSum_weight_product (ps : List ℕ) (W : ℕ → ℕ)
    (small : (ps.map W).sum < scale) :
    (ps.map (linearWeight W)).prod ≤ (scale : ℚ) / ((scale - (ps.map W).sum : ℕ) : ℚ) := by
  let U := (ps.map W).sum
  let x := fun q : ℕ => (W q : ℚ) / scale
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have hu : (U : ℚ) < scale := by exact_mod_cast small
  have paid := prod_one_add_mul_one_sub_sum x (fun q => by dsimp [x]; positivity) ps
  have weights : (fun q => 1 + x q) = linearWeight W :=
    funext (fun q => (linearWeight_eq W q).symm)
  rw [weights, coarseSum_scaled_sum] at paid
  have short : (0 : ℚ) < 1 - (U : ℚ) / scale := sub_pos.mpr ((div_lt_one hs).mpr hu)
  have cap : (ps.map (linearWeight W)).prod ≤ 1 / (1 - (U : ℚ) / scale) :=
    (le_div_iff₀ short).mpr paid
  apply cap.trans_eq
  change (1 : ℚ) / (1 - (U : ℚ) / scale) = (scale : ℚ) / ((scale - U : ℕ) : ℚ)
  rw [Nat.cast_sub small.le]
  change (1 : ℚ) / (1 - (U : ℚ) / scale) = (scale : ℚ) / ((scale : ℚ) - U)
  have den : (scale : ℚ) - U ≠ 0 := (sub_pos.mpr hu).ne'
  apply (div_eq_div_iff short.ne' den).mpr
  field_simp [hs.ne'] <;> ring

/-- The tiny fixed correction changes K/T by less than one scaled unit under
    K≤2T. The comparison below uses only an additive unit on the pure numerator. -/
theorem coarseSum_need_cross (s : State) (P U : ℕ)
    (two : 9 * s.budget ≤ 2 * 2 ^ s.exponent)
    (test : (P + 1) * 2 ^ s.exponent < 9 * s.budget * (scale - U)) :
    P * s.needDen < s.needNum * (scale - U) := by
  let K := 9 * s.budget
  let T := 2 ^ s.exponent
  let D := scale - U
  let F := (huge + 1) ^ 2
  let A := huge * (huge - 1)
  let E := 3 * huge + 1
  have correction : 2 * scale * E ≤ F := by
    change 2 * scale * (3 * huge + 1) ≤ (huge + 1) ^ 2
    decide +kernel
  have expansion : F = A + E := by
    change (huge + 1) ^ 2 = huge * (huge - 1) + (3 * huge + 1)
    decide +kernel
  have fpos : 0 < F := by
    change 0 < (huge + 1) ^ 2
    decide +kernel
  have kd : K * D ≤ (2 * T) * scale := Nat.mul_le_mul two (Nat.sub_le scale U)
  have slack : K * D * E ≤ T * F := by
    calc
      K * D * E ≤ (2 * T) * scale * E := Nat.mul_le_mul_right E kd
      _ = T * (2 * scale * E) := by ring
      _ ≤ T * F := Nat.mul_le_mul_left T correction
  have main : P * T * F + T * F < K * D * A + K * D * E := by
    calc
      P * T * F + T * F = (P + 1) * T * F := by ring
      _ < K * D * F := Nat.mul_lt_mul_of_pos_right test fpos
      _ = K * D * A + K * D * E := by rw [expansion]; ring
  have canceled : P * T * F < K * D * A := by omega
  change P * (T * F) < (K * huge * (huge - 1)) * D
  simpa only [A, mul_assoc, mul_comm, mul_left_comm] using canceled

theorem Witness.nonpure_exact_linear_product {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (m : ℕ) (W : ℕ → ℕ) (checks : linearChecks composite s m W = true) :
    (∏ r ∈ w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a),
      refinedCharge composite r) ≤ (s.tokens.map (linearWeight W)).prod := by
  let Q := w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)
  have sub : Q ⊆ w.terminals := Finset.filter_subset _ _
  have budget : (∏ r ∈ Q, FleetOddTerminalCost.oddCost r) ∣ s.budget :=
    (Finset.prod_dvd_prod_of_subset Q w.terminals FleetOddTerminalCost.oddCost sub).trans
      w.terminal_odd_budget
  have large : ∀ r ∈ Q, 1 < FleetOddTerminalCost.oddCost r :=
    fun r hr => FleetOddTerminalCost.oddCost_gt_one r (Finset.mem_filter.mp hr).2
  have covered : ∀ r ∈ Q, refinedCharge composite r ≤
      FleetSeparableTokenBound.primeWeight (linearWeight W) (FleetOddTerminalCost.oddCost r) := by
    intro r hr
    have h := w.terminals_subset (sub hr)
    exact linear_cost_covered composite sound s w.token_primes m W checks r
      (w.primes_three r h).1 (w.primes_three r h).2 (w.support_primes r h).2 (large r hr)
      ((Finset.dvd_prod_of_mem FleetOddTerminalCost.oddCost hr).trans budget)
  have paid := FleetSeparableTokenBound.prod_le_token_product s.tokens w.token_primes
    (linearWeight W) (linearWeight_one_le W) Q FleetOddTerminalCost.oddCost
    (refinedCharge composite) large (fun r hr => refinedCharge_nonneg composite r (by
      have := (w.primes_three r (w.terminals_subset (sub hr))).2
      omega)) covered budget
  exact paid

/-- Common closing theorem for any pointwise token weights validated by
    linearChecks. The conservative coarse weights, cached exact prices, or a
    mixture can all be used with the same additive product and need correction. -/
theorem Witness.false_of_checked_sum {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (small : smallPureCheck composite = true) (m : ℕ) (W : ℕ → ℕ)
    (checks : linearChecks composite s m W = true)
    (facts : (s.tokens.map W).sum < scale ∧ 9 * s.budget ≤ 2 * 2 ^ s.exponent ∧
      (roundedPure composite s.lower + 1) * 2 ^ s.exponent <
        9 * s.budget * (scale - (s.tokens.map W).sum)) : False := by
  let U := (s.tokens.map W).sum
  let D := scale - U
  let P := roundedPure composite s.lower
  have dNat : 0 < D := Nat.sub_pos_of_lt facts.1
  have dpos : (0 : ℚ) < D := by exact_mod_cast dNat
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  let pure := w.terminals.filter (fun r => ∃ a : ℕ, r + 1 = 2 ^ a)
  let nonpure := w.terminals \ pure
  have sub : pure ⊆ w.terminals := Finset.filter_subset _ _
  have neq : nonpure = w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a) := by
    ext r
    simp only [nonpure, pure, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have nonpure_cap : (∏ r ∈ nonpure, refinedCharge composite r) ≤ (scale : ℚ) / D := by
    rw [neq]
    exact (w.nonpure_exact_linear_product composite sound m W
      checks).trans
        (coarseSum_weight_product s.tokens W facts.1)
  have pure_cap : (∏ r ∈ pure, refinedCharge composite r) ≤ (P : ℚ) / scale :=
    pure_refined_product_bound composite sound pure s.lower
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).1)
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).2)
      (fun r hr => (w.support_primes r (w.terminals_subset (sub hr))).2)
      (fun _ hr => (Finset.mem_filter.mp hr).2) small
      (purePriceChecks_by_construction composite s.lower)
  have bound : (∏ r ∈ w.terminals, refinedCharge composite r) ≤ (P : ℚ) / D := by
    calc
      (∏ r ∈ w.terminals, refinedCharge composite r) =
          (∏ r ∈ nonpure, refinedCharge composite r) *
            (∏ r ∈ pure, refinedCharge composite r) := (Finset.prod_sdiff sub).symm
      _ ≤ ((scale : ℚ) / D) * ((P : ℚ) / scale) := by
        apply mul_le_mul nonpure_cap pure_cap
        · exact Finset.prod_nonneg (fun r hr => refinedCharge_nonneg composite r (by
            have := (w.primes_three r (w.terminals_subset (sub hr))).2
            omega))
        · positivity
      _ = (P : ℚ) / D := by field_simp [hs.ne', dpos.ne']
  have crossed : P * s.needDen < s.needNum * D := coarseSum_need_cross s P U facts.2.1 facts.2.2
  have crossedQ : (P : ℚ) * s.needDen < (s.needNum : ℚ) * D := by exact_mod_cast crossed
  have hd : (0 : ℚ) < s.needDen := by exact_mod_cast s.needDen_positive
  have last : (P : ℚ) / D < s.need := (div_lt_div_iff₀ dpos hd).mpr crossedQ
  exact (not_lt_of_ge bound) ((w.need_lt_refined_terminals composite sound).trans' last)

theorem leafOKCoarseSum_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime)
    (small : smallPureCheck composite = true) (s : State)
    (accepted : leafOKCoarseSum composite s = true) : ¬ Counterexample s := by
  rintro ⟨w⟩
  exact w.false_of_checked_sum composite sound small (linearMinimum s.tokens)
    (coarseSumIncrement composite s.lower (linearMinimum s.tokens))
    (coarseSumChecks_by_construction composite s w.token_primes w.lower_large)
    (of_decide_eq_true accepted)

end FleetCertificate


/- Assemble after MinimumTerminal, OddTerminalCost, ReservedTerminalBudget
   and TerminalTokenCount. No canonical axiom beyond the balance is used. -/

open scoped BigOperators

namespace FleetTerminalWindow

/-- The part of the remaining support below an exclusive upper endpoint. -/
def window (R : Finset ℕ) (T : ℕ) : Finset ℕ := R.filter (fun r => r < T)

theorem window_mem {R : Finset ℕ} {T r : ℕ} :
    r ∈ window R T ↔ r ∈ R ∧ r < T := Finset.mem_filter

/-- Joint terminality holds throughout the window below 2m−1 when m is
    any common lower bound for the remaining support primes. -/
theorem all_terminal (R : Finset ℕ) (m T : ℕ)
    (primes : ∀ r ∈ R, r.Prime ∧ 3 < r) (lower : ∀ r ∈ R, m ≤ r)
    (width : T < 2 * m) :
    ∀ r ∈ window R T, ∀ q ∈ R, ¬ q ∣ r + 1 := by
  intro r hr q hq edge
  obtain ⟨hrR, hrT⟩ := window_mem.mp hr
  have growth := FleetMinimumTerminal.prime_successor_growth
    (primes q hq).1 (primes r hrR).1 (primes q hq).2 (primes r hrR).2 edge
  have bound := lower q hq
  omega

/-- All chosen odd successor costs divide the same scalar budget jointly.
    An independently certified wider endpoint may supply the terminal proof. -/
theorem joint_odd_budget_of_terminal (R : Finset ℕ) (p v D T z : ℕ)
    (primes : ∀ r ∈ R, r.Prime ∧ 3 < r) (hz : z ∈ R) (z_large : T ≤ z)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (terminal : ∀ r ∈ window R T, ∀ q ∈ R, ¬ q ∣ r + 1)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - v) * (9 * D) * (∏ r ∈ R, r)) :
    (∏ r ∈ window R T, FleetOddTerminalCost.oddCost r) ∣ D := by
  have sub : window R T ⊆ R := fun _ h => (window_mem.mp h).1
  have outside : z ∉ window R T := fun h => (not_lt.mpr z_large) (window_mem.mp h).2
  have spent := FleetReservedTerminalBudget.reserved_terminal_budget
    R (window R T) sub p v (9 * D) z hz outside seed reserve primes terminal balance
  exact FleetOddTerminalCost.odd_cost_product_dvd (window R T) (p - v) D
    (FleetTerminalTokenCount.cancel_reserved_nine (window R T) (p - v) D spent)

theorem joint_odd_budget (R : Finset ℕ) (p v D m T z : ℕ)
    (primes : ∀ r ∈ R, r.Prime ∧ 3 < r) (lower : ∀ r ∈ R, m ≤ r)
    (width : T < 2 * m) (hz : z ∈ R) (z_large : T ≤ z)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - v) * (9 * D) * (∏ r ∈ R, r)) :
    (∏ r ∈ window R T, FleetOddTerminalCost.oddCost r) ∣ D :=
  joint_odd_budget_of_terminal R p v D T z primes hz z_large seed reserve
    (all_terminal R m T primes lower width) balance

/-- A product over an arbitrary remaining subset is covered numerically by
    multiplying only the profitable exchange factors over the whole suffix. -/
theorem exchange_product_upper (E S : Finset ℕ) (gain : ℕ → ℚ)
    (sub : S ⊆ E) (nonneg : ∀ q ∈ S, 0 ≤ gain q) :
    (∏ q ∈ S, gain q) ≤ ∏ q ∈ E, max 1 (gain q) := by
  classical
  have profit : (∏ q ∈ S, gain q) ≤ ∏ q ∈ S, max 1 (gain q) :=
    Finset.prod_le_prod nonneg (fun q _ => le_max_right _ _)
  have floor : ∀ F : Finset ℕ, (1 : ℚ) ≤ ∏ q ∈ F, max 1 (gain q) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F ha ih =>
      rw [Finset.prod_insert ha]
      calc
        (1 : ℚ) = 1 * 1 := by norm_num
        _ ≤ max 1 (gain a) * (∏ q ∈ F, max 1 (gain q)) :=
          mul_le_mul (le_max_left _ _) ih zero_le_one (zero_le_one.trans (le_max_left _ _))
  calc
    (∏ q ∈ S, gain q) ≤ ∏ q ∈ S, max 1 (gain q) := profit
    _ = 1 * (∏ q ∈ S, max 1 (gain q)) := by rw [one_mul]
    _ ≤ (∏ q ∈ E \ S, max 1 (gain q)) * (∏ q ∈ S, max 1 (gain q)) :=
      mul_le_mul_of_nonneg_right (floor (E \ S)) (zero_le_one.trans (floor S))
    _ = ∏ q ∈ E, max 1 (gain q) := Finset.prod_sdiff sub

end FleetTerminalWindow



/- Depends on TerminalWindow and its local prerequisites. -/
open scoped BigOperators

namespace FleetTerminalWindow

/-- To establish that a whole interval contains no internal divisor edge, it
    suffices to exclude edges paid by its terminal vertices. The least
    counterexample would necessarily have such a smaller donor. -/
theorem all_terminal_of_no_first_edge (R : Finset ℕ) (T : ℕ)
    (primes : ∀ s ∈ R, s.Prime ∧ 3 < s)
    (no_edge : ∀ q ∈ window R T, (∀ x ∈ R, ¬ x ∣ q + 1) →
      ∀ i ∈ window R T, ¬ q ∣ i + 1) :
    ∀ i ∈ window R T, ∀ q ∈ R, ¬ q ∣ i + 1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi q hq edge
    obtain ⟨hiR, hiT⟩ := window_mem.mp hi
    have growth := FleetMinimumTerminal.prime_successor_growth
      (primes q hq).1 (primes i hiR).1 (primes q hq).2 (primes i hiR).2 edge
    have qlarge := (primes q hq).2
    have earlier : q < i := by omega
    have qwin := window_mem.mpr ⟨hq, earlier.trans hiT⟩
    exact no_edge q qwin (ih q earlier qwin) i hi edge

/-- For a terminal donor r and a distinct in-window prime i satisfying
    i+1=2kr, the odd part of k and the current terminal cost are spent
    together from D whenever k is below every remaining support prime. -/
theorem parent_cofactor_budget (R : Finset ℕ) (p v D m z r i k t : ℕ)
    (primes : ∀ s ∈ R, s.Prime ∧ 3 < s) (lower : ∀ s ∈ R, m ≤ s)
    (hz : z ∈ R) (hr : r ∈ R) (hi : i ∈ R)
    (zr : z ≠ r) (zi : z ≠ i) (ri : r ≠ i)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (terminal : ∀ q ∈ R, ¬ q ∣ r + 1)
    (kpos : 0 < k) (small : k < m) (td : t ∣ k)
    (odd : t.Coprime 2) (form : i + 1 = 2 * k * r)
    (balance : (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) =
      2 ^ (p - v) * (9 * D) * (∏ s ∈ R, s)) :
    FleetOddTerminalCost.oddCost r * t ∣ D := by
  classical
  let d := FleetOddTerminalCost.oddCost r
  have dd : d ∣ r + 1 := FleetOddTerminalCost.oddCost_dvd r
  have ki : k ∣ i + 1 := ⟨2 * r, by rw [form]; ring⟩
  have spend : d * t ∣ (r + 1) * (i + 1) := Nat.mul_dvd_mul dd (td.trans ki)
  have sub : insert z (insert r ({i} : Finset ℕ)) ⊆ R :=
    Finset.insert_subset hz (Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hi))
  have whole := Finset.prod_dvd_prod_of_subset (insert z (insert r ({i} : Finset ℕ))) R
    (fun s : ℕ => s + 1) sub
  have pair : (z + 1) * ((r + 1) * (i + 1)) ∣ ∏ s ∈ R, (s + 1) := by
    simpa [zr, zi, ri] using whole
  have spend3 : 3 * (d * t) ∣ ∏ s ∈ R, (s + 1) :=
    (Nat.mul_dvd_mul reserve spend).trans pair
  have spend9 : 9 * (d * t) ∣ (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) := by
    have step := Nat.mul_dvd_mul seed spend3
    convert step using 1 <;> ring
  rw [balance] at spend9
  have tpos : 0 < t := Nat.pos_of_dvd_of_pos td kpos
  have tsmall : t < m := (Nat.le_of_dvd kpos td).trans_lt small
  have co : (9 * (d * t)).Coprime (∏ s ∈ R, s) := by
    apply Nat.Coprime.prod_right
    intro s hs
    have sp := (primes s hs).1
    have s3 := (primes s hs).2
    have slo := lower s hs
    have no_div : ¬ s ∣ t := by
      intro h
      have bound := Nat.le_of_dvd tpos h
      omega
    have ct : t.Coprime s := (sp.coprime_iff_not_dvd.mpr no_div).symm
    have cd : d.Coprime s :=
      (sp.coprime_iff_not_dvd.mpr (fun h => terminal s hs (h.trans dd))).symm
    have c3 : (3 : ℕ).Coprime s :=
      (Nat.coprime_primes Nat.prime_three sp).mpr (by omega)
    apply Nat.Coprime.mul_left
    · change (3 ^ 2).Coprime s
      exact c3.pow_left 2
    · exact cd.mul_left ct
  have cancelled := co.dvd_of_dvd_mul_right spend9
  have dyadic : d * t ∣ 2 ^ (p - v) * D := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 9)
    convert cancelled using 1 <;> ring
  have oddCost : d.Coprime 2 := FleetOddTerminalCost.oddCost_coprime_two r
  exact ((oddCost.mul_left odd).pow_right (p - v)).dvd_of_dvd_mul_left dyadic

end FleetTerminalWindow



/- Requires OddTerminalCost. The window witness wrapper is kept separate
   from this purely arithmetic simultaneous erasure lemma. -/

open scoped BigOperators

namespace FleetTerminalWindow

def dyadicSpend (E : Finset ℕ) : ℕ := ∑ r ∈ E, (r + 1).factorization 2

def oddSpend (E : Finset ℕ) : ℕ := ∏ r ∈ E, FleetOddTerminalCost.oddCost r

theorem successor_product (E : Finset ℕ) :
    (∏ r ∈ E, (r + 1)) = 2 ^ dyadicSpend E * oddSpend E := by
  classical
  unfold dyadicSpend oddSpend
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
    have atom : a + 1 = 2 ^ (a + 1).factorization 2 * FleetOddTerminalCost.oddCost a :=
      (Nat.ordProj_mul_ordCompl_eq_self (a + 1) 2).symm
    calc
      (a + 1) * ((2 ^ ∑ r ∈ E, (r + 1).factorization 2) *
          ∏ r ∈ E, FleetOddTerminalCost.oddCost r) =
        (2 ^ (a + 1).factorization 2 * FleetOddTerminalCost.oddCost a) *
          ((2 ^ ∑ r ∈ E, (r + 1).factorization 2) * ∏ r ∈ E, FleetOddTerminalCost.oddCost r) :=
            congrArg (fun x : ℕ => x * _) atom
      _ = _ := by ring

/-- Multiple support primes can be removed in one equality. The certificate
    specifies only the product identity for the updated budget. -/
theorem erase_window_balance (R E : Finset ℕ) (sub : E ⊆ R) (p v D nextD : ℕ)
    (enough : v + dyadicSpend E ≤ p)
    (accounted : D * (∏ r ∈ E, r) = oddSpend E * nextD)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - v) * (9 * D) * (∏ r ∈ R, r)) :
    (2 ^ p + 1) * (∏ r ∈ R \ E, (r + 1)) =
      2 ^ (p - (v + dyadicSpend E)) * (9 * nextD) * (∏ r ∈ R \ E, r) := by
  classical
  have all_succ : (∏ r ∈ R \ E, (r + 1)) * (∏ r ∈ E, (r + 1)) =
      ∏ r ∈ R, (r + 1) := Finset.prod_sdiff sub
  have all_primes : (∏ r ∈ R \ E, r) * (∏ r ∈ E, r) = ∏ r ∈ R, r :=
    Finset.prod_sdiff sub
  have positive : 0 < 2 ^ dyadicSpend E * oddSpend E := by
    apply Nat.mul_pos (pow_pos (by decide) _)
    exact Finset.prod_pos (fun r _ => FleetOddTerminalCost.oddCost_pos r)
  have splitPower : 2 ^ (p - v) = 2 ^ dyadicSpend E * 2 ^ (p - (v + dyadicSpend E)) := by
    rw [← pow_add]
    congr 1
    omega
  apply Nat.eq_of_mul_eq_mul_left positive
  calc
    (2 ^ dyadicSpend E * oddSpend E) * ((2 ^ p + 1) * (∏ r ∈ R \ E, (r + 1))) =
      (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) := by
        rw [← all_succ, successor_product E]
        ring
    _ = 2 ^ (p - v) * (9 * D) * (∏ r ∈ R, r) := balance
    _ = 2 ^ dyadicSpend E * 2 ^ (p - (v + dyadicSpend E)) * 9 *
          (D * (∏ r ∈ E, r)) * (∏ r ∈ R \ E, r) := by
        rw [splitPower, ← all_primes]
        ring
    _ = (2 ^ dyadicSpend E * oddSpend E) *
          (2 ^ (p - (v + dyadicSpend E)) * (9 * nextD) * (∏ r ∈ R \ E, r)) := by
        rw [accounted]
        ring

end FleetTerminalWindow



/- Requires the general multiplicative prime-token valuation from
   SeparableTokenBound. All positive exchanges are exact rational numbers. -/

open scoped BigOperators

namespace FleetTerminalWindow

/-- A batch replaces the odd cost at each selected prime by that prime.
    Taking any multiplicative prime-token price gives the exact new revenue
    as the old revenue times the known per-item exchange factors. -/
theorem exchange_identity (E : Finset ℕ) (D nextD : ℕ) (cost : ℕ → ℕ)
    (weight charge : ℕ → ℚ) (at_least_one : ∀ q, 1 ≤ weight q)
    (dpos : 0 < D) (npos : 0 < nextD) (epos : ∀ r ∈ E, 0 < r)
    (cpos : ∀ r ∈ E, 0 < cost r)
    (accounted : D * (∏ r ∈ E, r) = (∏ r ∈ E, cost r) * nextD) :
    FleetSeparableTokenBound.primeWeight weight nextD * (∏ r ∈ E, charge r) =
      FleetSeparableTokenBound.primeWeight weight D *
        ∏ r ∈ E, (charge r * FleetSeparableTokenBound.primeWeight weight r /
          FleetSeparableTokenBound.primeWeight weight (cost r)) := by
  classical
  let W := FleetSeparableTokenBound.primeWeight weight
  have posr : 0 < ∏ r ∈ E, r := Finset.prod_pos epos
  have posc : 0 < ∏ r ∈ E, cost r := Finset.prod_pos cpos
  have priced := congrArg W accounted
  change FleetSeparableTokenBound.primeWeight weight (D * (∏ r ∈ E, r)) =
    FleetSeparableTokenBound.primeWeight weight ((∏ r ∈ E, cost r) * nextD) at priced
  rw [FleetSeparableTokenBound.primeWeight_mul weight dpos.ne' posr.ne',
      FleetSeparableTokenBound.primeWeight_mul weight posc.ne' npos.ne',
      FleetSeparableTokenBound.primeWeight_prod weight E (fun r => r) epos,
      FleetSeparableTokenBound.primeWeight_prod weight E cost cpos] at priced
  have nonzero : (∏ r ∈ E, W (cost r)) ≠ 0 :=
    (Finset.prod_pos (fun r _ => lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1)
      (FleetSeparableTokenBound.primeWeight_one_le weight at_least_one (cost r)))).ne'
  change W nextD * (∏ r ∈ E, charge r) =
    W D * ∏ r ∈ E, (charge r * W r / W (cost r))
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← mul_div_assoc]
  apply (eq_div_iff nonzero).2
  calc
    W nextD * (∏ r ∈ E, charge r) * (∏ r ∈ E, W (cost r)) =
      (∏ r ∈ E, charge r) * ((∏ r ∈ E, W (cost r)) * W nextD) := by ring
    _ = (∏ r ∈ E, charge r) * (W D * ∏ r ∈ E, W r) := by rw [← priced]
    _ = _ := by ring

end FleetTerminalWindow



/- Assemble after StateSemantics, TerminalWindow and TerminalWindowErase. -/
open scoped BigOperators

namespace FleetCertificate

/-- Erase every selected support element of a prefix at once. The executable
    token list is verified by its product and provenance conditions. -/
noncomputable def Witness.eraseWindow {s : State} (w : Witness s) (T : ℕ) (tokens : List ℕ)
    (large : 3 < T) (small : T ≤ w.reserved)
    (spend : s.exponent + FleetTerminalWindow.dyadicSpend
      (FleetTerminalWindow.window w.support T) ≤ huge)
    (origin : ∀ q ∈ tokens, q ∈ s.tokens ∨ q ∈ w.support)
    (accounted : s.budget * (∏ r ∈ FleetTerminalWindow.window w.support T, r) =
      FleetTerminalWindow.oddSpend (FleetTerminalWindow.window w.support T) * tokens.prod) :
    Witness ⟨tokens, s.exponent + FleetTerminalWindow.dyadicSpend
      (FleetTerminalWindow.window w.support T), T⟩ := by
  classical
  let E := FleetTerminalWindow.window w.support T
  have sub : E ⊆ w.support := fun _ h => (FleetTerminalWindow.window_mem.mp h).1
  have hz : w.reserved ∉ E :=
    fun h => (not_lt.mpr small) (FleetTerminalWindow.window_mem.mp h).2
  refine {
    p := w.p
    support := w.support \ E
    reserved := w.reserved
    p_prime := w.p_prime
    p_large := w.p_large
    exponent_small := spend
    lower_large := large
    token_primes := ?_
    support_primes := ?_
    reserved_mem := Finset.mem_sdiff.mpr ⟨w.reserved_mem, hz⟩
    reserved_large := w.reserved_large
    seed_three := w.seed_three
    reserve_three := w.reserve_three
    unique_parent := ?_
    balance := ?_
  }
  · intro q hq
    rcases origin q hq with h | h
    · exact w.token_primes q h
    · exact (w.support_primes q h).1
  · intro r hr
    obtain ⟨member, outside⟩ := Finset.mem_sdiff.mp hr
    refine ⟨(w.support_primes r member).1, le_of_not_gt ?_⟩
    intro less
    exact outside (FleetTerminalWindow.window_mem.mpr ⟨member, less⟩)
  · intro q hq i hi j hj
    exact w.unique_parent q (Finset.mem_sdiff.mp hq).1 i
      (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).1
  · exact FleetTerminalWindow.erase_window_balance w.support E sub w.p s.exponent
      s.budget tokens.prod (spend.trans w.p_large) accounted w.balance

end FleetCertificate



/- Assemble after StepSemantics, TerminalSemantics, and TerminalWindowParents. -/

namespace FleetCertificate

/-- All eligible terminal primes, including those that need not be the actual
    support minimum, occur in the same finite candidate list. -/
theorem Witness.window_terminal_choice {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (gate : stepGate s = true) (r : ℕ) (member : r ∈ w.support)
    (terminal : ∀ q ∈ w.support, ¬ q ∣ r + 1) (upper : r ≤ cutoff s) :
    ∃ c ∈ (rawChoices s).filter (choiceActive composite s),
      c.value = r ∧ c.oddPart = FleetOddTerminalCost.oddCost r := by
  classical
  have facts : s.needDen < s.needNum ∧ cutoff s + 1 < 2 ^ exponentLimit ∧
      cutoff s < huge ∧ 3 < s.lower := of_decide_eq_true gate
  have small : r < huge := upper.trans_lt facts.2.2.1
  have distinct : r ≠ w.reserved := by have := w.reserved_large; omega
  have mem : r ∈ w.terminals :=
    Finset.mem_erase.mpr ⟨distinct, Finset.mem_filter.mpr ⟨member, terminal⟩⟩
  let d := FleetOddTerminalCost.oddCost r
  let a := (r + 1).factorization 2
  have dpos := FleetOddTerminalCost.oddCost_pos r
  have divides : d ∣ s.budget :=
    (Finset.dvd_prod_of_mem FleetOddTerminalCost.oddCost mem).trans w.terminal_odd_budget
  have form : r + 1 = 2 ^ a * d := (Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2).symm
  have rp := (w.support_primes r member).1
  have large := (w.primes_three r member).2
  have two_div : 2 ∣ r + 1 := by
    obtain ⟨k, hk⟩ := rp.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have apos : 1 ≤ a := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero r) two_div
  have dmem : d ∈ divisorList s.tokens := divisorList_complete s.tokens w.token_primes divides
  have powbound : 2 ^ a < 2 ^ exponentLimit := by
    have lower : 2 ^ a ≤ 2 ^ a * d := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ a) (Nat.succ_le_of_lt dpos)
    rw [← form] at lower
    exact lower.trans_lt ((Nat.succ_le_succ upper).trans_lt facts.2.1)
  have amax := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp powbound
  let c : Choice := ⟨d,a⟩
  have value : c.value = r := by dsimp [c, Choice.value]; rw [Nat.mul_comm d]; omega
  have raw : c ∈ rawChoices s := rawChoices_complete s d a dmem apos (by omega)
    (by simpa only [← value, c, Choice.value] using (w.support_primes r member).2)
    (by simpa only [← value, c, Choice.value] using upper)
  have active : choiceActive composite s c = true := by
    apply decide_eq_true
    rw [value]
    exact ⟨(w.support_primes r member).2, upper, composite_false_of_prime composite sound r rp,
      w.choice_abundance r a d member dpos form⟩
  exact ⟨c, List.mem_filter.mpr ⟨raw,active⟩, value, rfl⟩

/-- A checked common lower bound for the candidate list is a lower bound for
    the whole support, since it applies to the actual support minimum. -/
theorem Witness.support_lower_of_candidates {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (gate : stepGate s = true) (m : ℕ)
    (checked : ∀ c ∈ (rawChoices s).filter (choiceActive composite s), m ≤ c.value) :
    ∀ r ∈ w.support, m ≤ r := by
  classical
  have nonempty : w.support.Nonempty := ⟨w.reserved, w.reserved_mem⟩
  let q := w.support.min' nonempty
  have mem : q ∈ w.support := w.support.min'_mem nonempty
  have minimum : ∀ i ∈ w.support, q ≤ i := fun i hi => w.support.min'_le i hi
  have facts : s.needDen < s.needNum ∧ cutoff s + 1 < 2 ^ exponentLimit ∧
      cutoff s < huge ∧ 3 < s.lower := of_decide_eq_true gate
  have upper := w.minimum_le_cutoff q minimum facts.1
  have terminal := FleetMinimumTerminal.minimum_is_terminal w.support q w.primes_three mem minimum
  obtain ⟨c,hc,value,_⟩ := w.window_terminal_choice composite sound gate q mem terminal upper
  have mq : m ≤ q := value ▸ checked c hc
  exact fun r hr => mq.trans (minimum r hr)

end FleetCertificate



/- Requires WindowCandidateSemantics and TerminalWindowParents. -/
namespace FleetCertificate

/-- Each affordable potential parent below T must be rejected by the
    one-sided compositeness screen. Odd cofactors above the entire support
    lower bound are deliberately not removed by a budget test. -/
def windowParentRow (composite : ℕ → Bool) (s : State) (T m : ℕ) (c : Choice) : Bool :=
  (List.range (T / (2 * c.value) + 1)).all (fun k =>
    if 0 < k ∧ 2 * k * c.value - 1 < T then
      composite (2 * k * c.value - 1) ||
        decide (k < m ∧ ¬ c.oddPart * FleetOddTerminalCost.oddCost (k - 1) ∣ s.budget)
    else true)

def windowParentChecks (composite : ℕ → Bool) (s : State) (T m : ℕ) : Bool :=
  ((rawChoices s).filter (choiceActive composite s)).all (fun c =>
    if c.value < T then windowParentRow composite s T m c else true)

theorem Witness.window_terminal_of_checks {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (gate : stepGate s = true) (T m : ℕ) (cap : T ≤ cutoff s + 1)
    (lower : ∀ r ∈ w.support, m ≤ r)
    (checks : windowParentChecks composite s T m = true) :
    ∀ i ∈ FleetTerminalWindow.window w.support T, ∀ q ∈ w.support, ¬ q ∣ i + 1 := by
  apply FleetTerminalWindow.all_terminal_of_no_first_edge w.support T w.primes_three
  intro q hq terminal i hi edge
  obtain ⟨hqR,hqT⟩ := FleetTerminalWindow.window_mem.mp hq
  obtain ⟨hiR,hiT⟩ := FleetTerminalWindow.window_mem.mp hi
  have facts : s.needDen < s.needNum ∧ cutoff s + 1 < 2 ^ exponentLimit ∧
      cutoff s < huge ∧ 3 < s.lower := of_decide_eq_true gate
  obtain ⟨c,hc,qvalue,dcost⟩ := w.window_terminal_choice composite sound gate q hqR terminal (by omega)
  have wrapped := all_true_of_mem _ _ checks hc
  have row : windowParentRow composite s T m c = true := by
    simpa only [qvalue, if_pos hqT] using wrapped
  have qp := (w.primes_three q hqR).1
  have ip := (w.primes_three i hiR).1
  have qlarge := (w.primes_three q hqR).2
  have ilarge := (w.primes_three i hiR).2
  obtain ⟨t,formt⟩ := edge
  have even : 2 ∣ i + 1 := by
    obtain ⟨j,hj⟩ := ip.odd_of_ne_two (by omega)
    exact ⟨j+1,by omega⟩
  rw [formt] at even
  have coprime : (2 : ℕ).Coprime q :=
    (Nat.coprime_primes Nat.prime_two qp).mpr (by omega)
  obtain ⟨k,hk⟩ := coprime.dvd_of_dvd_mul_left even
  have form : i + 1 = 2 * k * q := by rw [formt,hk]; ring
  have kpos : 0 < k := by
    by_contra! none
    have zero : k = 0 := by omega
    rw [zero] at form
    simp at form
  have kval : 2 * k * c.value - 1 = i := by rw [qvalue,← form]; omega
  have total : k * (2 * c.value) ≤ T := by
    rw [qvalue]
    calc
      k * (2 * q) = i + 1 := by rw [form]; ring
      _ ≤ T := by omega
  have dpos : 0 < 2 * c.value := by rw [qvalue]; omega
  have krange : k ∈ List.range (T / (2 * c.value) + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le dpos).mpr total))
  have test := all_true_of_mem _ _ row krange
  have kcond : 0 < k ∧ i < T := ⟨kpos,hiT⟩
  have failed : k < m ∧ ¬ c.oddPart * FleetOddTerminalCost.oddCost (k-1) ∣ s.budget := by
    have live := composite_false_of_prime composite sound i ip
    simpa only [kval, if_pos kcond, live, Bool.false_or, decide_eq_true_eq] using test
  have qless : q < i := by
    have g := FleetMinimumTerminal.prime_successor_growth qp ip qlarge ilarge
      (show q ∣ i+1 from ⟨t,formt⟩)
    omega
  have zbig := w.reserved_large
  have zq : w.reserved ≠ q := by omega
  have zi : w.reserved ≠ i := by omega
  have tdiv : FleetOddTerminalCost.oddCost (k-1) ∣ k := by
    simpa only [Nat.sub_add_cancel kpos] using (FleetOddTerminalCost.oddCost_dvd (k-1))
  have paid := FleetTerminalWindow.parent_cofactor_budget w.support w.p s.exponent s.budget
    m w.reserved q i k (FleetOddTerminalCost.oddCost (k-1)) w.primes_three lower
    w.reserved_mem hqR hiR zq zi qless.ne w.seed_three w.reserve_three terminal
    kpos failed.1 tdiv (FleetOddTerminalCost.oddCost_coprime_two (k-1)) form w.balance
  rw [dcost] at failed
  exact failed.2 paid

end FleetCertificate



/- Requires LinearDirectSemantics and Witness.nonpure_exact_linear_product
   from CoarseSumSemantics, together with TerminalWindowErase. -/

open scoped BigOperators Classical

namespace FleetCertificate

/-- The cap for one whole window may use a common lower bound for token
    sizes, even when a selected subset exhausts the smallest original token. -/
theorem linearChecks_common_min (composite : ℕ → Bool) (s : State) (m : ℕ)
    (primes : ∀ q ∈ s.tokens, q.Prime) (large : 3 < s.lower)
    (lower : ∀ q ∈ s.tokens, m ≤ q) :
    linearChecks composite s m (linearIncrement composite s.lower m) = true := by
  let W := linearIncrement composite s.lower m
  apply linear_all_intro
  intro q hq
  let first := dyadicFloor composite q s.lower
  let L := linearLower s.lower m q
  have base : s.lower ≤ L := le_max_left _ _
  have den : 0 < L-1 := by omega
  have pad : roundedCharge composite first - scale ≤ W q := le_max_left _ _
  have price : roundedCharge composite first ≤ scale + W q := by omega
  have first_check := roundedCharge_checked_of_le composite first (scale + W q)
    (dyadicFloor_one_lt_of_token composite q s.lower (primes q hq)) price
  have half : ceilDiv scale (L-1) ≤ W q := le_max_right _ _
  have cover := (ceilDiv_cover scale (L-1) den).trans (Nat.mul_le_mul_right (L-1) half)
  have checked : (decide (m ≤ q) && chargeCheck composite first (scale + W q) &&
      decide (scale ≤ W q * (L-1))) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨decide_eq_true (lower q hq), first_check⟩, decide_eq_true cover⟩
  exact checked

/- A genuine witness strictly requires less than the state-independent
    pure price times the exact multiplicative price of its token budget. -/
set_option maxRecDepth 4000 in
theorem Witness.need_lt_common_price {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (small : smallPureCheck composite = true) (m : ℕ) (lower : ∀ q ∈ s.tokens, m ≤ q) :
    s.need < FleetSeparableTokenBound.primeWeight
        (linearWeight (linearIncrement composite s.lower m)) s.budget *
      ((roundedPure composite s.lower : ℚ) / scale) := by
  classical
  let W := linearIncrement composite s.lower m
  let P := w.terminals.filter (fun r => ∃ a : ℕ, r + 1 = 2 ^ a)
  let Q := w.terminals \ P
  have sub : P ⊆ w.terminals := Finset.filter_subset _ _
  have Qeq : Q = w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a) := by
    ext r
    constructor
    · intro h
      obtain ⟨inside,outside⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_filter.mpr ⟨inside,fun a => outside (Finset.mem_filter.mpr ⟨inside,a⟩)⟩
    · intro h
      obtain ⟨inside,impure⟩ := Finset.mem_filter.mp h
      exact Finset.mem_sdiff.mpr ⟨inside,fun hp => impure (Finset.mem_filter.mp hp).2⟩
  have part : (∏ r ∈ Q, refinedCharge composite r) ≤ (s.tokens.map (linearWeight W)).prod := by
    rw [Qeq]
    exact w.nonpure_exact_linear_product composite sound m W
      (linearChecks_common_min composite s m w.token_primes w.lower_large lower)
  have pc : (∏ r ∈ P, refinedCharge composite r) ≤
      (roundedPure composite s.lower : ℚ) / scale :=
    pure_refined_product_bound composite sound P s.lower
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).1)
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).2)
      (fun r hr => (w.support_primes r (w.terminals_subset (sub hr))).2)
      (fun _ hr => (Finset.mem_filter.mp hr).2) small
      (purePriceChecks_by_construction composite s.lower)
  have token_eq := FleetSeparableTokenBound.primeWeight_eq_of_prime_tokens
    (linearWeight W) s.tokens s.budget rfl w.token_primes
  have nonneg : 0 ≤ (s.tokens.map (linearWeight W)).prod := by
    rw [← token_eq]
    exact zero_le_one.trans (FleetSeparableTokenBound.primeWeight_one_le
      (linearWeight W) (linearWeight_one_le W) s.budget)
  apply (w.need_lt_refined_terminals composite sound).trans_le
  rw [← Finset.prod_sdiff sub,token_eq]
  apply mul_le_mul part pc
  · exact Finset.prod_nonneg (fun r hr => refinedCharge_nonneg composite r (by
      have := (w.primes_three r (w.terminals_subset (sub hr))).2
      omega))
  · exact nonneg

end FleetCertificate



/- Requires WindowCapSemantics, TerminalWindowErase and
   TerminalWindowExchange. The multiplier is independent of every state. -/
open scoped BigOperators

namespace FleetCertificate

def windowNeedFactor : ℚ :=
  9 * (huge : ℚ) * ((huge - 1 : ℕ) : ℚ) / (((huge + 1 : ℕ) : ℚ) ^ 2)

theorem State.need_as_window_factor (s : State) :
    s.need = windowNeedFactor * (s.budget : ℚ) / (2 : ℚ) ^ s.exponent := by
  have pos : (((huge + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  simp only [State.need, State.needNum, State.needDen, windowNeedFactor,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp <;> ring

/-- The original numerical requirement is exactly the updated requirement
    multiplied by the chosen primes' ordinary Euler factors. -/
theorem need_batch_exchange (s t : State) (E : Finset ℕ)
    (positive : ∀ r ∈ E, 0 < r)
    (exponent : t.exponent = s.exponent + FleetTerminalWindow.dyadicSpend E)
    (accounted : s.budget * (∏ r ∈ E, r) = FleetTerminalWindow.oddSpend E * t.budget) :
    t.need * (∏ r ∈ E, (((r : ℚ) + 1) / r)) = s.need := by
  classical
  let A := FleetTerminalWindow.dyadicSpend E
  have hn : (∏ r ∈ E, (r + 1)) * t.budget = 2^A * s.budget * (∏ r ∈ E, r) := by
    rw [FleetTerminalWindow.successor_product E]
    calc
      2^A * FleetTerminalWindow.oddSpend E * t.budget =
        2^A * (FleetTerminalWindow.oddSpend E * t.budget) := by ring
      _ = _ := by rw [← accounted]; ring
  have cast_prod (F : Finset ℕ) (f : ℕ → ℕ) :
      ((∏ r ∈ F, f r : ℕ) : ℚ) = ∏ r ∈ F, (f r : ℚ) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F ha ih => simp only [Finset.prod_insert ha,Nat.cast_mul,ih]
  have hq : (∏ r ∈ E, ((r : ℚ) + 1)) * (t.budget : ℚ) =
      (2 : ℚ)^A * s.budget * (∏ r ∈ E, (r : ℚ)) := by
    have castEq := congrArg (fun n : ℕ => (n : ℚ)) hn
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,cast_prod,Nat.cast_add,Nat.cast_one] using castEq
  have prodpos : (0 : ℚ) < ∏ r ∈ E, (r : ℚ) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast positive r hr)
  have eu : (t.budget : ℚ) * (∏ r ∈ E, ((r : ℚ) + 1) / r) =
      (2 : ℚ)^A * s.budget := by
    rw [Finset.prod_div_distrib, ← mul_div_assoc]
    exact (div_eq_iff prodpos.ne').mpr (by simpa only [mul_comm (t.budget : ℚ)] using hq)
  rw [t.need_as_window_factor, s.need_as_window_factor, exponent, pow_add]
  change (windowNeedFactor * (t.budget : ℚ) / ((2 : ℚ)^s.exponent * 2^A)) * _ = _
  calc
    _ = (windowNeedFactor / ((2 : ℚ)^s.exponent * 2^A)) *
        ((t.budget : ℚ) * (∏ r ∈ E, ((r : ℚ) + 1) / r)) := by ring
    _ = _ := by rw [eu]; field_simp <;> ring

/-- Each feasible selected subset gives a strictly sufficient upper exchange
    price. A larger suffix product can bound many subsets simultaneously. -/
theorem Witness.need_lt_window_exchange {s t : State} (w : Witness t)
    (E : Finset ℕ) (positive : ∀ r ∈ E, 0 < r)
    (budget : 0 < s.budget)
    (exponent : t.exponent = s.exponent + FleetTerminalWindow.dyadicSpend E)
    (accounted : s.budget * (∏ r ∈ E, r) = FleetTerminalWindow.oddSpend E * t.budget)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (small : smallPureCheck composite = true) (m : ℕ)
    (lower : ∀ q ∈ t.tokens, m ≤ q) :
    let f := linearWeight (linearIncrement composite t.lower m)
    let W := FleetSeparableTokenBound.primeWeight f
    s.need < ((roundedPure composite t.lower : ℚ) / scale) *
      (W s.budget * ∏ r ∈ E, (((r : ℚ) + 1) / r * W r / W (FleetOddTerminalCost.oddCost r))) := by
  classical
  let f := linearWeight (linearIncrement composite t.lower m)
  let W := FleetSeparableTokenBound.primeWeight f
  let P : ℚ := (roundedPure composite t.lower : ℚ) / scale
  let u : ℕ → ℚ := fun r => ((r : ℚ) + 1) / r
  have one : ∀ q, 1 ≤ f q := linearWeight_one_le _
  have pos : (0 : ℚ) < ∏ r ∈ E, u r := Finset.prod_pos (fun r hr => by
    have rr : (0 : ℚ) < r := by exact_mod_cast positive r hr
    exact div_pos (by linarith) rr)
  have priced := FleetTerminalWindow.exchange_identity E s.budget t.budget
    FleetOddTerminalCost.oddCost f u one budget w.budget_positive positive
    (fun r _ => FleetOddTerminalCost.oddCost_pos r) accounted
  have cap : t.need < W t.budget * P := w.need_lt_common_price composite sound small m lower
  calc
    s.need = t.need * (∏ r ∈ E, u r) := (need_batch_exchange s t E positive exponent accounted).symm
    _ < (W t.budget * P) * (∏ r ∈ E, u r) := mul_lt_mul_of_pos_right cap pos
    _ = P * (W t.budget * (∏ r ∈ E, u r)) := by ring
    _ = _ := by rw [priced]

end FleetCertificate



/- Exact certificates for all three early exits in a window subset walk.
   Requires StepSemantics, TerminalWindow, and TerminalWindowErase. -/
open scoped BigOperators

namespace FleetCertificate

theorem Witness.window_subset_abundance {s : State} (w : Witness s)
    (E : Finset ℕ) (sub : E ⊆ w.support) :
    2 ^ s.exponent * (∏ r ∈ E, (r + 1)) < 9 * s.budget * (∏ r ∈ E, r) := by
  classical
  let A := ∏ r ∈ w.support \ E, (r + 1)
  let B := ∏ r ∈ w.support \ E, r
  let S := ∏ r ∈ E, (r + 1)
  let D := ∏ r ∈ E, r
  let P := 2 ^ (w.p - s.exponent)
  have bp : 0 < B := Finset.prod_pos (fun r hr =>
    w.support_positive r (Finset.mem_sdiff.mp hr).1)
  have sp : 0 < S := Finset.prod_pos (fun r _ => Nat.succ_pos r)
  have ba : B ≤ A := FleetGapAfter383.prod_id_le_prod_succ (w.support \ E)
  have pv := w.exponent_small.trans w.p_large
  have two : 2 ^ w.p = P * 2 ^ s.exponent := by
    dsimp [P]
    rw [← pow_add,Nat.sub_add_cancel pv]
  have bs : A * S = ∏ r ∈ w.support, (r + 1) := Finset.prod_sdiff sub
  have bd : B * D = ∏ r ∈ w.support, r := Finset.prod_sdiff sub
  have balance : (P * 2 ^ s.exponent + 1) * (A * S) =
      P * (9 * s.budget) * (B * D) := by
    rw [← two, bs, bd]
    exact w.balance
  have positive := Nat.mul_pos sp bp
  have paid : (P * B) * (2 ^ s.exponent * S) < (P * B) * (9 * s.budget * D) := by
    calc
      (P * B) * (2 ^ s.exponent * S) = (P * 2 ^ s.exponent) * (S * B) := by ring
      _ < (P * 2 ^ s.exponent + 1) * (S * B) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) positive
      _ ≤ (P * 2 ^ s.exponent + 1) * (S * A) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left S ba)
      _ = (P * 2 ^ s.exponent + 1) * (A * S) := by ring
      _ = _ := by rw [balance]; ring
  exact Nat.lt_of_mul_lt_mul_left paid

theorem window_partial_cost_dvd (E selected : Finset ℕ) (D : ℕ)
    (sub : selected ⊆ E) (all_paid : FleetTerminalWindow.oddSpend E ∣ D) :
    FleetTerminalWindow.oddSpend selected ∣ D :=
  (Finset.prod_dvd_prod_of_subset selected E FleetOddTerminalCost.oddCost sub).trans all_paid

theorem Witness.window_nonempty_of_cutoff {s : State} (w : Witness s) (T : ℕ)
    (need : s.needDen < s.needNum) (covers : cutoff s < T) :
    (FleetTerminalWindow.window w.support T).Nonempty := by
  classical
  have nonempty : w.support.Nonempty := ⟨w.reserved,w.reserved_mem⟩
  let r := w.support.min' nonempty
  have mem := w.support.min'_mem nonempty
  have least : ∀ q ∈ w.support, r ≤ q := fun q hq => w.support.min'_le q hq
  exact ⟨r,FleetTerminalWindow.window_mem.mpr
    ⟨mem,(w.minimum_le_cutoff r least need).trans_lt covers⟩⟩

theorem window_suffix_upper (actual selected rest : Finset ℕ) (g : ℕ → ℚ)
    (present : selected ⊆ actual) (cover : actual ⊆ selected ∪ rest)
    (nonnegative : ∀ q ∈ actual, 0 ≤ g q) :
    (∏ q ∈ actual, g q) ≤ (∏ q ∈ selected, g q) * (∏ q ∈ rest, max 1 (g q)) := by
  classical
  have tail : actual \ selected ⊆ rest := by
    intro q hq
    obtain ⟨inside,outside⟩ := Finset.mem_sdiff.mp hq
    exact (Finset.mem_union.mp (cover inside)).resolve_left outside
  have bounded := FleetTerminalWindow.exchange_product_upper rest (actual \ selected) g tail
    (fun q hq => nonnegative q (Finset.mem_sdiff.mp hq).1)
  have nonneg : (0 : ℚ) ≤ ∏ q ∈ selected, g q :=
    Finset.prod_nonneg (fun q hq => nonnegative q (present hq))
  calc
    (∏ q ∈ actual, g q) =
        (∏ q ∈ actual \ selected, g q) * (∏ q ∈ selected, g q) :=
          (Finset.prod_sdiff present).symm
    _ ≤ (∏ q ∈ rest, max 1 (g q)) * (∏ q ∈ selected, g q) :=
      mul_le_mul_of_nonneg_right bounded nonneg
    _ = _ := by ring

end FleetCertificate


#print axioms FleetCertificate.Witness.window_terminal_of_checks
#print axioms FleetCertificate.linearChecks_common_min
#print axioms FleetCertificate.Witness.need_lt_common_price
#print axioms FleetCertificate.State.need_as_window_factor
#print axioms FleetCertificate.need_batch_exchange
#print axioms FleetCertificate.Witness.need_lt_window_exchange
#print axioms FleetCertificate.Witness.window_subset_abundance
#print axioms FleetCertificate.window_partial_cost_dvd
#print axioms FleetCertificate.Witness.window_nonempty_of_cutoff
#print axioms FleetCertificate.window_suffix_upper



/- Executable simultaneous terminal-window search and its generic finite
   completeness theorem. Requires CertificateCore, Engine, Linear, the
   direct-cap price definitions, and WindowParentCheck. -/

namespace FleetCertificate

/-- The skip arm is always present. The take arm only exists when the
    current row is affordable. A malformed emitted child rejects the whole
    parent; a pruned subset contributes no children. -/
def windowSweep {ρ σ β : Type*}
    (prune : List ρ → σ → Bool) (take : ρ → σ → Option σ)
    (finish : σ → Option (List β)) : List ρ → σ → Option (List β)
  | [], acc => if prune [] acc then some [] else finish acc
  | r :: rs, acc =>
    if prune (r :: rs) acc then some [] else
      match windowSweep prune take finish rs acc with
      | none => none
      | some left =>
        match take r acc with
        | none => some left
        | some next =>
          (windowSweep prune take finish rs next).map (fun right => left ++ right)

/-- Every feasible completion follows an actual arm and reaches a certified
    output. The concrete invariant may depend on the as-yet unprocessed rows. -/
theorem windowSweep_complete {ρ σ β : Type*}
    (prune : List ρ → σ → Bool) (take : ρ → σ → Option σ)
    (finish : σ → Option (List β)) (feasible : List ρ → σ → Prop) (goal : β → Prop)
    (keep : ∀ rs acc, feasible rs acc → prune rs acc = false)
    (step : ∀ r rs acc, feasible (r :: rs) acc →
      feasible rs acc ∨ ∃ next, take r acc = some next ∧ feasible rs next)
    (emit : ∀ acc bs, feasible [] acc → finish acc = some bs → ∃ b ∈ bs, goal b) :
    ∀ rs acc bs, feasible rs acc → windowSweep prune take finish rs acc = some bs →
      ∃ b ∈ bs, goal b := by
  intro rows
  induction rows with
  | nil =>
    intro acc bs valid accepted
    exact emit acc bs valid (by simpa [windowSweep,keep [] acc valid] using accepted)
  | cons r rs ih =>
    intro acc bs valid accepted
    have live := keep (r :: rs) acc valid
    cases l : windowSweep prune take finish rs acc with
    | none => simp [windowSweep,live,l] at accepted
    | some left =>
      cases t : take r acc with
      | none =>
        have eq : left = bs := by simpa [windowSweep,live,l,t] using accepted
        subst bs
        rcases step r rs acc valid with skip | ⟨other,take_other,_⟩
        · exact ih acc left skip l
        · simp [t] at take_other
      | some next =>
        cases h : windowSweep prune take finish rs next with
        | none => simp [windowSweep,live,l,t,h] at accepted
        | some right =>
          have eq : left ++ right = bs := by simpa [windowSweep,live,l,t,h] using accepted
          subst bs
          rcases step r rs acc valid with skip | ⟨other,take_other,next_valid⟩
          · obtain ⟨b,hb,hg⟩ := ih acc left skip l
            exact ⟨b,List.mem_append.mpr (Or.inl hb),hg⟩
          · have same : next = other := Option.some.inj (t.symm.trans take_other)
            subst other
            obtain ⟨b,hb,hg⟩ := ih next right next_valid h
            exact ⟨b,List.mem_append.mpr (Or.inr hb),hg⟩

structure WindowRow where
  choice : Choice
  gain : ℚ
  suffix : ℚ
  deriving Repr

structure WindowAcc where
  remaining : ℕ
  selected : List ℕ
  dyadic : ℕ
  abundanceNum : ℕ
  abundanceDen : ℕ
  cap : ℚ
  deriving Repr

/-- The score affects only search order. Smaller values break exact ties in
    precisely the order used by the reference replay. -/
def windowBefore (a b : WindowRow) : Bool :=
  let x := max a.gain a.gain⁻¹
  let y := max b.gain b.gain⁻¹
  decide (y < x ∨ (x = y ∧ a.choice.value ≤ b.choice.value))

def windowInsert (a : WindowRow) : List WindowRow → List WindowRow
  | [] => [a]
  | b :: bs => if windowBefore a b then a :: b :: bs else b :: windowInsert a bs

def windowOrder : List WindowRow → List WindowRow
  | [] => []
  | a :: as => windowInsert a (windowOrder as)

def windowSuffixes : List WindowRow → ℚ × List WindowRow
  | [] => (1,[])
  | a :: as =>
    let next := windowSuffixes as
    let cap := max 1 a.gain * next.1
    (cap,{a with suffix := cap} :: next.2)

def windowTokenTake : ℕ → List ℕ → List ℕ
  | _, [] => []
  | d,q :: qs =>
    if 1 < q ∧ d % q = 0 then q :: windowTokenTake (d / q) qs
    else windowTokenTake d qs

def windowMakeRow (price : ℕ → ℚ) (ps : List ℕ) (c : Choice) : WindowRow :=
  let r := c.value
  let cost := ((windowTokenTake c.oddPart ps).map price).prod
  let gain := (((r : ℚ) + 1) / r) * price r / cost
  ⟨c,gain,1⟩

def windowPrune (need : ℚ) (rows : List WindowRow) (acc : WindowAcc) : Bool :=
  let suffix := match rows with | [] => 1 | a :: _ => a.suffix
  decide (acc.cap * suffix < need)

def windowTake (row : WindowRow) (acc : WindowAcc) : Option WindowAcc :=
  let r := row.choice.value
  let d := row.choice.oddPart
  let lhs := acc.abundanceNum * r
  let rhs := acc.abundanceDen * (r+1)
  if acc.remaining % d = 0 ∧ rhs < lhs then
    some ⟨acc.remaining/d, r :: acc.selected, acc.dyadic + row.choice.dyadicExponent,
      lhs,rhs,acc.cap * row.gain⟩
  else none

def windowFinish (s : State) (T U : ℕ) (acc : WindowAcc) : Option (List State) :=
  if acc.selected.isEmpty && decide (U < T) then some [] else
    let spent := s.budget / acc.remaining
    let rest := removeCost spent s.tokens
    let v := s.exponent + acc.dyadic
    if 0 < acc.remaining ∧ spent * rest.prod = s.budget ∧
        rest.prod = acc.remaining ∧ v ≤ huge then
      some [⟨acc.selected ++ rest,v,T⟩]
    else none

/-- A proposed upper endpoint T is checked, independently of how a producer
    found it. All subsequent computations use finite naturals and rationals.
    The pricing and composite routines can be replaced by extensionally equal
    specializations after the generic proof has been established. -/
def windowChildren (composite : ℕ → Bool) (s : State) (T : ℕ) : Option (List State) :=
  if !stepGate s then none else
    let live := (rawChoices s).filter (choiceActive composite s)
    match live with
    | [] => some []
    | first :: rest =>
      let m := rest.foldl (fun v c => min v c.value) first.value
      let win := live.filter (fun c => decide (c.value < T))
      if !(decide (3 < T ∧ m < T ∧ T ≤ cutoff s + 1 ∧
              s.exponent + (win.map Choice.dyadicExponent).sum ≤ huge) &&
          (decide (T < 2*m) || windowParentChecks composite s T m)) then none else
        let tm := min (linearMinimum s.tokens) m
        let price := fun q => linearWeight (linearIncrement composite T tm) q
        let priced := win.map (windowMakeRow price s.tokens)
        let rows := (windowSuffixes (windowOrder priced)).2
        let cap := (s.tokens.map price).prod * ((roundedPure composite T : ℚ) / scale)
        if !(decide (win.map Choice.value).Nodup) then none else
          let init : WindowAcc := ⟨s.budget,[],0,9*s.budget,2^s.exponent,cap⟩
          windowSweep (windowPrune s.need) windowTake (windowFinish s T (cutoff s)) rows init

end FleetCertificate



namespace FleetCertificate

/-- Zero certifies an ordinary terminal cap. T+1 executes the certified
    whole-window step with upper endpoint T. There are no unchecked jumps
    or externally supplied child states. -/
def windowPlan {α : Type*} (leaf : α → Bool)
    (children : α → ℕ → Option (List α)) : List ℕ → List α → Bool
  | [], todo => todo.isEmpty
  | _ :: _, [] => false
  | 0 :: code, s :: todo => if leaf s then windowPlan leaf children code todo else false
  | (T+1) :: code, s :: todo =>
    match children s T with
    | none => false
    | some kids => windowPlan leaf children code (kids ++ todo)

theorem windowPlan_sound {α : Type*} (Bad : α → Prop) (leaf : α → Bool)
    (children : α → ℕ → Option (List α)) (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, children s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ∀ code todo, windowPlan leaf children code todo = true → ∀ s ∈ todo, ¬ Bad s := by
  intro code
  induction code with
  | nil =>
    intro todo accepted s hs
    cases todo with
    | nil => simp at hs
    | cons a as => simp [windowPlan] at accepted
  | cons op code ih =>
    intro todo accepted s hs
    cases todo with
    | nil => simp at hs
    | cons head tail =>
      cases op with
      | zero =>
        cases live : leaf head with
        | false => simp [windowPlan,live] at accepted
        | true =>
          have next : windowPlan leaf children code tail = true := by
            simpa [windowPlan,live] using accepted
          rcases List.mem_cons.mp hs with rfl | rest
          · exact leaf_sound _ live
          · exact ih tail next s rest
      | succ T =>
        cases child : children head T with
        | none => simp [windowPlan,child] at accepted
        | some kids =>
          have next : windowPlan leaf children code (kids ++ tail) = true := by
            simpa [windowPlan,child] using accepted
          rcases List.mem_cons.mp hs with rfl | rest
          · intro bad
            obtain ⟨x,member,still⟩ := step_sound _ T kids child bad
            exact ih (kids++tail) next x (List.mem_append.mpr (Or.inl member)) still
          · exact ih (kids++tail) next s (List.mem_append.mpr (Or.inr rest))

end FleetCertificate



/- Structural facts for the finite row order and stored suffix prices.
   The proof does not rely on the order or the comparison heuristic. -/
open scoped BigOperators

namespace FleetCertificate

def WindowRow.tag (r : WindowRow) : Choice × ℚ := (r.choice,r.gain)

def windowSuffixBound : List WindowRow → ℚ
  | [] => 1
  | r :: _ => r.suffix

def windowSuffixValid : List WindowRow → Prop
  | [] => True
  | r :: rs => r.suffix = max 1 r.gain * windowSuffixBound rs ∧ windowSuffixValid rs

theorem windowInsert_perm (a : WindowRow) :
    ∀ rs, (windowInsert a rs).Perm (a :: rs) := by
  intro rs
  induction rs with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    cases cmp : windowBefore a b with
    | true => simp [windowInsert,cmp]
    | false =>
      simpa only [windowInsert,cmp,Bool.false_eq_true,↓reduceIte] using
        (ih.cons b).trans (List.Perm.swap a b bs)

theorem windowOrder_perm (rs : List WindowRow) : (windowOrder rs).Perm rs := by
  induction rs with
  | nil => exact List.Perm.refl _
  | cons a as ih => exact (windowInsert_perm a (windowOrder as)).trans (ih.cons a)

theorem windowSuffixes_facts (rs : List WindowRow) :
    windowSuffixValid (windowSuffixes rs).2 ∧
      (windowSuffixes rs).1 = windowSuffixBound (windowSuffixes rs).2 ∧
      ((windowSuffixes rs).2.map WindowRow.tag) = rs.map WindowRow.tag := by
  induction rs with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons a as ih =>
    obtain ⟨valid,stored,tags⟩ := ih
    let z : WindowRow := {a with suffix := max 1 a.gain * (windowSuffixes as).1}
    change (z.suffix = max 1 z.gain * windowSuffixBound (windowSuffixes as).2 ∧
      windowSuffixValid (windowSuffixes as).2) ∧
      max 1 a.gain * (windowSuffixes as).1 = z.suffix ∧
      z.tag :: (windowSuffixes as).2.map WindowRow.tag = a.tag :: as.map WindowRow.tag
    exact ⟨⟨congrArg (fun v => max 1 a.gain * v) stored,valid⟩,
      rfl,congrArg (List.cons a.tag) tags⟩

theorem windowSuffixBound_eq (rs : List WindowRow) (h : windowSuffixValid rs) :
    windowSuffixBound rs = (rs.map (fun r => max 1 r.gain)).prod := by
  induction rs with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨cost,tail⟩ := h
    change a.suffix = max 1 a.gain * (as.map (fun r => max 1 r.gain)).prod
    rw [cost,ih tail]

theorem windowPriced_tags (price : ℕ → ℚ) (ps : List ℕ) (cs : List Choice) :
    (((windowSuffixes (windowOrder (cs.map (windowMakeRow price ps)))).2).map WindowRow.tag).Perm
      ((cs.map (windowMakeRow price ps)).map WindowRow.tag) := by
  rw [(windowSuffixes_facts _).2.2]
  exact (windowOrder_perm _).map WindowRow.tag

end FleetCertificate



/- Requires WindowSweep and the general prime-token valuation. -/
open scoped BigOperators

namespace FleetCertificate

theorem windowTokenTake_member (ps : List ℕ) :
    ∀ d q, q ∈ windowTokenTake d ps → q ∈ ps := by
  induction ps with
  | nil => intro d q h; simp [windowTokenTake] at h
  | cons p ps ih =>
    intro d q h
    by_cases used : 1 < p ∧ d % p = 0
    · simp only [windowTokenTake,if_pos used,List.mem_cons] at h ⊢
      exact h.elim Or.inl (fun hq => Or.inr (ih _ _ hq))
    · simp only [windowTokenTake,if_neg used] at h
      exact List.mem_cons_of_mem _ (ih _ _ h)

theorem windowRemove_member (ps : List ℕ) :
    ∀ d q, q ∈ removeCost d ps → q ∈ ps := by
  induction ps with
  | nil => intro d q h; simp [removeCost] at h
  | cons p ps ih =>
    intro d q h
    by_cases used : 1 < p ∧ d % p = 0
    · simp only [removeCost,if_pos used] at h
      exact List.mem_cons_of_mem _ (ih _ _ h)
    · simp only [removeCost,if_neg used,List.mem_cons] at h ⊢
      exact h.elim Or.inl (fun hq => Or.inr (ih _ _ hq))

theorem windowTokenTake_prod (ps : List ℕ) (prime : ∀ q ∈ ps, q.Prime) :
    ∀ d, d ∣ ps.prod → (windowTokenTake d ps).prod = d := by
  induction ps with
  | nil =>
    intro d hd
    have de : d = 1 := Nat.dvd_one.mp (by simpa using hd)
    simp [windowTokenTake,de]
  | cons p ps ih =>
    intro d hd
    have pp := prime p List.mem_cons_self
    have rest : ∀ q ∈ ps, q.Prime := fun q hq => prime q (List.mem_cons_of_mem _ hq)
    change d ∣ p * ps.prod at hd
    by_cases pd : p ∣ d
    · obtain ⟨b, rfl⟩ := pd
      have bp : b ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left pp.pos hd
      have used : 1 < p ∧ (p * b) % p = 0 := ⟨pp.one_lt,Nat.mod_eq_zero_of_dvd ⟨b,rfl⟩⟩
      rw [windowTokenTake, if_pos used, List.prod_cons, Nat.mul_div_cancel_left b pp.pos,
        ih rest b bp]
    · have smaller : d ∣ ps.prod := (pp.coprime_iff_not_dvd.mpr pd).symm.dvd_of_dvd_mul_left hd
      have unused : ¬(1 < p ∧ d % p = 0) :=
        fun h => pd (Nat.dvd_of_mod_eq_zero h.2)
      rw [windowTokenTake,if_neg unused,ih rest d smaller]

theorem windowTokenTake_split (ps : List ℕ) :
    ∀ d, (windowTokenTake d ps).prod * (removeCost d ps).prod = ps.prod := by
  induction ps with
  | nil => intro d; simp [windowTokenTake,removeCost]
  | cons p ps ih =>
    intro d
    by_cases used : 1 < p ∧ d % p = 0
    · simp only [windowTokenTake,removeCost,if_pos used,List.prod_cons]
      rw [Nat.mul_assoc,ih]
    · simp only [windowTokenTake,removeCost,if_neg used,List.prod_cons]
      calc
        (windowTokenTake d ps).prod * (p * (removeCost d ps).prod) =
          p * ((windowTokenTake d ps).prod * (removeCost d ps).prod) := by ring
        _ = _ := by rw [ih]

theorem window_cost_price (ps : List ℕ) (prime : ∀ q ∈ ps, q.Prime)
    (price : ℕ → ℚ) (d : ℕ) (divides : d ∣ ps.prod) :
    ((windowTokenTake d ps).map price).prod = FleetSeparableTokenBound.primeWeight price d :=
  (FleetSeparableTokenBound.primeWeight_eq_of_prime_tokens price (windowTokenTake d ps) d
    (windowTokenTake_prod ps prime d divides)
    (fun q hq => prime q (windowTokenTake_member ps d q hq))).symm

end FleetCertificate



/- Requires WindowSweep and WindowRowFacts. This purely finite lemma follows
   the fixed subset selected by an arbitrary Boolean row predicate. -/

namespace FleetCertificate

def windowPickedProd {α : Type*} [Monoid α] (yes : WindowRow → Bool)
    (f : WindowRow → α) (rs : List WindowRow) : α := ((rs.filter yes).map f).prod

def windowPickedDyadic (yes : WindowRow → Bool) (rs : List WindowRow) : ℕ :=
  ((rs.filter yes).map (fun r => r.choice.dyadicExponent)).sum

def windowPickedValues (yes : WindowRow → Bool) (rs : List WindowRow) : List ℕ :=
  (rs.filter yes).map (fun r => r.choice.value)

theorem windowPickedGain_bound (yes : WindowRow → Bool) (rs : List WindowRow)
    (positive : ∀ r ∈ rs, 0 ≤ r.gain) :
    0 ≤ windowPickedProd yes WindowRow.gain rs ∧
      windowPickedProd yes WindowRow.gain rs ≤ (rs.map (fun r => max 1 r.gain)).prod := by
  induction rs with
  | nil => simp [windowPickedProd]
  | cons a as ih =>
    have nn := positive a List.mem_cons_self
    obtain ⟨tail,ub⟩ := ih (fun r hr => positive r (List.mem_cons_of_mem _ hr))
    cases hit : yes a with
    | false =>
      have bigger : windowPickedProd yes WindowRow.gain as ≤
          max 1 a.gain * (as.map (fun r => max 1 r.gain)).prod := by
        calc
          _ ≤ (as.map (fun r => max 1 r.gain)).prod := ub
          _ = 1 * (as.map (fun r => max 1 r.gain)).prod := by rw [one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (tail.trans ub)
      simpa [windowPickedProd,hit] using And.intro tail bigger
    | true =>
      have bigger := mul_le_mul (le_max_right (1:ℚ) a.gain) ub tail
        (zero_le_one.trans (le_max_left (1:ℚ) a.gain))
      simpa [windowPickedProd,hit] using And.intro (mul_nonneg nn tail) bigger

theorem windowPickedEuler (yes : WindowRow → Bool) (rs : List WindowRow) :
    windowPickedProd yes (fun r => r.choice.value) rs ≤
      windowPickedProd yes (fun r => r.choice.value+1) rs := by
  induction rs with
  | nil => simp [windowPickedProd]
  | cons a as ih =>
    cases hit : yes a with
    | false => simpa [windowPickedProd,hit] using ih
    | true =>
      simpa [windowPickedProd,hit] using Nat.mul_le_mul (Nat.le_succ a.choice.value) ih

/-- Each field states how the unprocessed choices would complete the actual
    subset. This avoids a separate invariant for the cardinality or the order
    of already-erased elements. -/
structure WindowPath (yes : WindowRow → Bool) (need : ℚ)
    (finalList : List ℕ) (finalDyadic finalRemaining : ℕ)
    (rs : List WindowRow) (acc : WindowAcc) : Prop where
  valid : windowSuffixValid rs
  gain_nonneg : ∀ r ∈ rs, 0 ≤ r.gain
  cost_pos : ∀ r ∈ rs, yes r = true → 0 < r.choice.oddPart
  cap_nonneg : 0 ≤ acc.cap
  price : need < acc.cap * windowPickedProd yes WindowRow.gain rs
  abundance : acc.abundanceDen * windowPickedProd yes (fun r => r.choice.value+1) rs <
    acc.abundanceNum * windowPickedProd yes (fun r => r.choice.value) rs
  remaining : acc.remaining = windowPickedProd yes (fun r => r.choice.oddPart) rs * finalRemaining
  dyadic : acc.dyadic + windowPickedDyadic yes rs = finalDyadic
  selected : (windowPickedValues yes rs).reverse ++ acc.selected = finalList

theorem WindowPath.keep {yes need finalList finalDyadic finalRemaining rs acc}
    (path : WindowPath yes need finalList finalDyadic finalRemaining rs acc) :
    windowPrune need rs acc = false := by
  have bound := (windowPickedGain_bound yes rs path.gain_nonneg).2
  rw [← windowSuffixBound_eq rs path.valid] at bound
  have strict := path.price.trans_le (mul_le_mul_of_nonneg_left bound path.cap_nonneg)
  cases rs with
  | nil => exact decide_eq_false (not_lt.mpr strict.le)
  | cons r rows => exact decide_eq_false (not_lt.mpr strict.le)

theorem WindowPath.next {yes need finalList finalDyadic finalRemaining r rs acc}
    (path : WindowPath yes need finalList finalDyadic finalRemaining (r::rs) acc) :
    WindowPath yes need finalList finalDyadic finalRemaining rs acc ∨
      ∃ next, windowTake r acc = some next ∧
        WindowPath yes need finalList finalDyadic finalRemaining rs next := by
  have valid := path.valid.2
  have nn := fun q (hq : q ∈ rs) => path.gain_nonneg q (List.mem_cons_of_mem _ hq)
  have cp := fun q (hq : q ∈ rs) => path.cost_pos q (List.mem_cons_of_mem _ hq)
  cases hit : yes r with
  | false =>
    left
    refine ⟨valid,nn,cp,path.cap_nonneg,?_,?_,?_,?_,?_⟩
    · simpa [windowPickedProd,hit] using path.price
    · simpa [windowPickedProd,hit] using path.abundance
    · simpa [windowPickedProd,hit] using path.remaining
    · simpa [windowPickedDyadic,hit] using path.dyadic
    · simpa [windowPickedValues,hit] using path.selected
  | true =>
    right
    let d := r.choice.oddPart
    let n := r.choice.value
    let tailD := windowPickedProd yes (fun q => q.choice.oddPart) rs
    let tailR := windowPickedProd yes (fun q => q.choice.value) rs
    let tailS := windowPickedProd yes (fun q => q.choice.value+1) rs
    have dp : 0 < d := path.cost_pos r List.mem_cons_self hit
    have rem : acc.remaining = d * (tailD * finalRemaining) := by
      simpa [d,tailD,windowPickedProd,hit,mul_assoc] using path.remaining
    have afford : acc.remaining % d = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨tailD * finalRemaining,rem⟩
    have final_abundance : (acc.abundanceDen * (n+1)) * tailS <
        (acc.abundanceNum * n) * tailR := by
      simpa [windowPickedProd,hit,n,tailR,tailS,mul_assoc] using path.abundance
    have denominator_bound : tailR ≤ tailS := windowPickedEuler yes rs
    have single : acc.abundanceDen * (n+1) < acc.abundanceNum * n :=
      Nat.lt_of_mul_lt_mul_right
        ((Nat.mul_le_mul_left _ denominator_bound).trans_lt final_abundance)
    let next : WindowAcc := ⟨acc.remaining/d,n::acc.selected,
      acc.dyadic+r.choice.dyadicExponent,acc.abundanceNum*n,acc.abundanceDen*(n+1),acc.cap*r.gain⟩
    have stepping : windowTake r acc = some next := by
      change (if acc.remaining % d = 0 ∧ acc.abundanceDen*(n+1) < acc.abundanceNum*n
        then some next else none) = some next
      rw [if_pos ⟨afford,single⟩]
    refine ⟨next,stepping,valid,nn,cp,mul_nonneg path.cap_nonneg
      (path.gain_nonneg r List.mem_cons_self),?_,final_abundance,?_,?_,?_⟩
    · simpa [next,windowPickedProd,hit,mul_assoc] using path.price
    · change acc.remaining / d = tailD * finalRemaining
      rw [rem,Nat.mul_div_cancel_left _ dp]
    · simpa [next,windowPickedDyadic,hit,add_assoc] using path.dyadic
    · simpa [next,windowPickedValues,hit,List.append_assoc,n] using path.selected

theorem windowSweep_follows {β : Type*} (yes : WindowRow → Bool) (need : ℚ)
    (finalList : List ℕ) (finalDyadic finalRemaining : ℕ)
    (finish : WindowAcc → Option (List β)) (goal : β → Prop)
    (emit : ∀ acc bs, acc.selected = finalList → acc.dyadic = finalDyadic →
      acc.remaining = finalRemaining → finish acc = some bs → ∃ b ∈ bs, goal b)
    (rs : List WindowRow) (acc : WindowAcc) (bs : List β)
    (initial : WindowPath yes need finalList finalDyadic finalRemaining rs acc)
    (accepted : windowSweep (windowPrune need) windowTake finish rs acc = some bs) :
    ∃ b ∈ bs, goal b := by
  apply windowSweep_complete (windowPrune need) windowTake finish
    (WindowPath yes need finalList finalDyadic finalRemaining) goal
    (fun _ _ h => h.keep) (fun _ _ _ h => h.next) _ rs acc bs initial accepted
  intro a outputs path done
  apply emit a outputs
  · simpa [windowPickedValues] using path.selected
  · simpa [windowPickedDyadic] using path.dyadic
  · simpa [windowPickedProd] using path.remaining
  · exact done

end FleetCertificate



/- Assemble after WindowWitness and window token accounting. -/
open scoped BigOperators

namespace FleetCertificate

theorem window_list_exists (E : Finset ℕ) :
    ∃ xs : List ℕ, xs.Nodup ∧ xs.toFinset = E := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | @insert a E absent ih =>
    obtain ⟨xs,unique,eq⟩ := ih
    have not_in : a ∉ xs := by simpa [← eq] using absent
    exact ⟨a :: xs,List.nodup_cons.mpr ⟨not_in,unique⟩,by simp [eq]⟩

theorem window_list_prod {α : Type*} [CommMonoid α] (f : ℕ → α) (xs : List ℕ)
    (unique : xs.Nodup) : (xs.map f).prod = ∏ r ∈ xs.toFinset, f r := by
  classical
  induction xs with
  | nil => simp
  | cons a as ih =>
    obtain ⟨absent,nodup⟩ := List.nodup_cons.mp unique
    have separate : a ∉ as.toFinset := by simpa using absent
    simp only [List.map_cons,List.prod_cons,List.toFinset_cons,Finset.prod_insert separate,ih nodup]

theorem window_list_sum (f : ℕ → ℕ) (xs : List ℕ) (unique : xs.Nodup) :
    (xs.map f).sum = ∑ r ∈ xs.toFinset, f r := by
  classical
  induction xs with
  | nil => simp
  | cons a as ih =>
    obtain ⟨absent,nodup⟩ := List.nodup_cons.mp unique
    have separate : a ∉ as.toFinset := by simpa using absent
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert separate,ih nodup]

/-- A genuine window subset has a residual witness before the numerical
    search has chosen any of its members. This justifies early aggregate
    pruning using the price of a whole class of possible completions. -/
theorem Witness.exists_window_residual {s : State} (w : Witness s) (T m : ℕ)
    (large : 3 < T) (small : T ≤ w.reserved)
    (lower_support : ∀ r ∈ w.support, m ≤ r)
    (lower_tokens : ∀ q ∈ s.tokens, m ≤ q)
    (enough : s.exponent + FleetTerminalWindow.dyadicSpend
      (FleetTerminalWindow.window w.support T) ≤ huge)
    (pay : FleetTerminalWindow.oddSpend (FleetTerminalWindow.window w.support T) ∣ s.budget) :
    ∃ ps : List ℕ,
      s.budget * (∏ r ∈ FleetTerminalWindow.window w.support T, r) =
        FleetTerminalWindow.oddSpend (FleetTerminalWindow.window w.support T) * ps.prod ∧
      (∀ r ∈ ps, m ≤ r) ∧
      Counterexample ⟨ps,s.exponent + FleetTerminalWindow.dyadicSpend
        (FleetTerminalWindow.window w.support T),T⟩ := by
  classical
  let E := FleetTerminalWindow.window w.support T
  let spent := FleetTerminalWindow.oddSpend E
  let rest := removeCost spent s.tokens
  obtain ⟨xs,unique,eq⟩ := window_list_exists E
  have represented : xs.prod = ∏ r ∈ E, r := by
    simpa [eq] using window_list_prod (fun r : ℕ => r) xs unique
  have inside : ∀ r ∈ xs, r ∈ w.support := by
    intro r hr
    have h : r ∈ E := by rw [←eq]; simpa using hr
    exact (FleetTerminalWindow.window_mem.mp h).1
  have split : spent * rest.prod = s.budget := by
    have identity := windowTokenTake_split s.tokens spent
    rw [windowTokenTake_prod s.tokens w.token_primes spent pay] at identity
    exact identity
  have accounted : s.budget * (∏ r ∈ E, r) = spent * (xs ++ rest).prod := by
    rw [←split,List.prod_append,represented]
    ring
  have origin : ∀ q ∈ xs ++ rest, q ∈ s.tokens ∨ q ∈ w.support := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact Or.inr (inside _ h)
    · exact Or.inl (windowRemove_member s.tokens _ _ h)
  refine ⟨xs ++ rest,accounted,?_,⟨w.eraseWindow T (xs++rest) large small enough origin accounted⟩⟩
  intro q hq
  exact (origin q hq).elim (lower_tokens q) (lower_support q)

end FleetCertificate



/- List-level conversion between the Boolean-selected window choices and
   the actual support subset. Requires WindowFollow and WindowErasureExists. -/
open scoped BigOperators

namespace FleetCertificate

def windowSelect (E : Finset ℕ) (r : WindowRow) : Bool := decide (r.choice.value ∈ E)

theorem window_map_injective_on {α β : Type*} (f : α → β) (xs : List α)
    (unique : (xs.map f).Nodup) :
    ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b := by
  classical
  induction xs with
  | nil => intro a ha; simp at ha
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    intro a ha b hb eq
    rcases List.mem_cons.mp ha with rfl | ax <;> rcases List.mem_cons.mp hb with rfl | bx
    · rfl
    · exact False.elim (absent (List.mem_map.mpr ⟨b,bx,eq.symm⟩))
    · exact False.elim (absent (List.mem_map.mpr ⟨a,ax,eq⟩))
    · exact ih tail a ax b bx eq

theorem window_map_filter_nodup {α β : Type*} (f : α → β) (p : α → Bool) (xs : List α)
    (unique : (xs.map f).Nodup) : ((xs.filter p).map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    cases hit : p x with
    | false => simpa [hit] using ih tail
    | true =>
      simp only [List.filter_cons_of_pos hit,List.map_cons,List.nodup_cons]
      refine ⟨?_,ih tail⟩
      rintro h
      obtain ⟨a,member,eq⟩ := List.mem_map.mp h
      exact absent (List.mem_map.mpr ⟨a,(List.mem_filter.mp member).1,eq⟩)

theorem window_map_lift {α β : Type*} (f : α → β) (g : ℕ → β) (v : α → ℕ) (xs : List α)
    (equal : ∀ r ∈ xs, f r = g (v r)) :
    xs.map f = (xs.map v).map g := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons]
    rw [equal r List.mem_cons_self,ih (fun x hx => equal x (List.mem_cons_of_mem _ hx))]

theorem window_selected_set (E : Finset ℕ) (rows : List WindowRow)
    (cover : ∀ q ∈ E, ∃ r ∈ rows, r.choice.value = q) :
    (windowPickedValues (windowSelect E) rows).toFinset = E := by
  classical
  ext q
  constructor
  · intro h
    have hlist : q ∈ windowPickedValues (windowSelect E) rows := by simpa using h
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp hlist
    have member : r.choice.value ∈ E := of_decide_eq_true (List.mem_filter.mp hr).2
    exact eq ▸ member
  · intro h
    obtain ⟨r,hr,eq⟩ := cover q h
    have selected : windowSelect E r = true := decide_eq_true (eq.symm ▸ h)
    have hlist : q ∈ windowPickedValues (windowSelect E) rows :=
      List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,selected⟩,eq⟩
    simpa using hlist

theorem window_picked_prod_finset {α : Type*} [CommMonoid α] (E : Finset ℕ) (rows : List WindowRow)
    (f : WindowRow → α) (g : ℕ → α)
    (unique : (rows.map (fun r => r.choice.value)).Nodup)
    (cover : ∀ q ∈ E, ∃ r ∈ rows, r.choice.value = q)
    (agree : ∀ r ∈ rows, r.choice.value ∈ E → f r = g r.choice.value) :
    windowPickedProd (windowSelect E) f rows = ∏ q ∈ E, g q := by
  classical
  let xs := rows.filter (windowSelect E)
  have equal := window_map_lift f g (fun r : WindowRow => r.choice.value) xs
    (fun r hr => agree r (List.mem_filter.mp hr).1 (of_decide_eq_true (List.mem_filter.mp hr).2))
  have distinct := window_map_filter_nodup (fun r : WindowRow => r.choice.value)
    (windowSelect E) rows unique
  change (xs.map f).prod = _
  rw [equal,window_list_prod _ _ distinct]
  exact congrArg (fun F : Finset ℕ => ∏ q ∈ F, g q) (window_selected_set E rows cover)

theorem window_picked_dyadic_finset (E : Finset ℕ) (rows : List WindowRow)
    (unique : (rows.map (fun r => r.choice.value)).Nodup)
    (cover : ∀ q ∈ E, ∃ r ∈ rows, r.choice.value = q)
    (agree : ∀ r ∈ rows, r.choice.value ∈ E →
      r.choice.dyadicExponent = (r.choice.value+1).factorization 2) :
    windowPickedDyadic (windowSelect E) rows = FleetTerminalWindow.dyadicSpend E := by
  classical
  let xs := rows.filter (windowSelect E)
  have equal := window_map_lift (fun r : WindowRow => r.choice.dyadicExponent)
    (fun q : ℕ => (q+1).factorization 2) (fun r : WindowRow => r.choice.value) xs
    (fun r hr => agree r (List.mem_filter.mp hr).1 (of_decide_eq_true (List.mem_filter.mp hr).2))
  have distinct := window_map_filter_nodup (fun r : WindowRow => r.choice.value)
    (windowSelect E) rows unique
  change (xs.map (fun r => r.choice.dyadicExponent)).sum = _
  rw [equal,window_list_sum _ _ distinct]
  exact congrArg (fun F : Finset ℕ => ∑ q ∈ F, (q+1).factorization 2)
    (window_selected_set E rows cover)

theorem window_picked_dyadic_le (yes : WindowRow → Bool) (rows : List WindowRow) :
    windowPickedDyadic yes rows ≤ (rows.map (fun r => r.choice.dyadicExponent)).sum := by
  induction rows with
  | nil => simp [windowPickedDyadic]
  | cons r rs ih =>
    cases hit : yes r with
    | false => simpa [windowPickedDyadic,hit] using
        ih.trans (Nat.le_add_left _ r.choice.dyadicExponent)
    | true => simpa [windowPickedDyadic,hit] using Nat.add_le_add_left ih r.choice.dyadicExponent

end FleetCertificate



/- Requires WindowCandidateSemantics, WindowTokenAccounting, WindowRowFacts
   and WindowSelectedRows. -/
open scoped BigOperators

namespace FleetCertificate

def windowPrepared (f : ℕ → ℚ) (ps : List ℕ) (cs : List Choice) : List WindowRow :=
  (windowSuffixes (windowOrder (cs.map (windowMakeRow f ps)))).2

theorem windowChoice_exponent {c : Choice} {r : ℕ} (value : c.value = r)
    (cost : c.oddPart = FleetOddTerminalCost.oddCost r) :
    c.dyadicExponent = (r+1).factorization 2 := by
  let d := FleetOddTerminalCost.oddCost r
  have dp : 0 < d := FleetOddTerminalCost.oddCost_pos r
  have p : 0 < 2 ^ c.dyadicExponent * d := Nat.mul_pos (by positivity) dp
  change c.oddPart * 2 ^ c.dyadicExponent - 1 = r at value
  rw [cost,Nat.mul_comm] at value
  change 2 ^ c.dyadicExponent * d - 1 = r at value
  have form : 2 ^ c.dyadicExponent * d = r + 1 := by omega
  have exact_form : 2 ^ (r+1).factorization 2 * d = r + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (r+1) 2
  have same := Nat.eq_of_mul_eq_mul_right dp (form.trans exact_form.symm)
  apply le_antisymm
  · by_contra! lt
    have impossible := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr lt
    omega
  · by_contra! lt
    have impossible := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr lt
    omega

structure WindowRowsData (E : Finset ℕ) (f : ℕ → ℚ) (rows : List WindowRow) : Prop where
  valid : windowSuffixValid rows
  unique : (rows.map (fun r => r.choice.value)).Nodup
  cover : ∀ q ∈ E, ∃ r ∈ rows, r.choice.value = q
  nonnegative : ∀ r ∈ rows, 0 ≤ r.gain
  matching : ∀ r ∈ rows, r.choice.value ∈ E →
    r.choice.oddPart = FleetOddTerminalCost.oddCost r.choice.value ∧
    r.choice.dyadicExponent = (r.choice.value+1).factorization 2 ∧
    r.gain = (((r.choice.value : ℚ)+1) / r.choice.value) *
      FleetSeparableTokenBound.primeWeight f r.choice.value /
      FleetSeparableTokenBound.primeWeight f (FleetOddTerminalCost.oddCost r.choice.value)

theorem window_prepared_values (f : ℕ → ℚ) (ps : List ℕ) (cs : List Choice) :
    ((windowPrepared f ps cs).map (fun r => r.choice.value)).Perm (cs.map Choice.value) := by
  simpa only [windowPrepared, List.map_map, Function.comp_def, WindowRow.tag, windowMakeRow]
    using (windowPriced_tags f ps cs).map (fun x => x.1.value)

theorem window_prepared_exponents (f : ℕ → ℚ) (ps : List ℕ) (cs : List Choice) :
    ((windowPrepared f ps cs).map (fun r => r.choice.dyadicExponent)).sum =
      (cs.map Choice.dyadicExponent).sum := by
  simpa only [windowPrepared,List.map_map,Function.comp_def,WindowRow.tag,windowMakeRow]
    using ((windowPriced_tags f ps cs).map (fun x => x.1.dyadicExponent)).sum_eq

theorem windowRow_gain_nonnegative (f : ℕ → ℚ) (nonnegative : ∀ q, 0 ≤ f q)
    (ps : List ℕ) (c : Choice) : 0 ≤ (windowMakeRow f ps c).gain := by
  have prod : ∀ xs : List ℕ, 0 ≤ (xs.map f).prod := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih => exact mul_nonneg (nonnegative a) ih
  change 0 ≤ ((((c.value : ℚ)+1) / c.value) * f c.value /
    ((windowTokenTake c.oddPart ps).map f).prod)
  exact div_nonneg (mul_nonneg (div_nonneg (by positivity) (by positivity)) (nonnegative _)) (prod _)

theorem window_prepared_data (E : Finset ℕ) (f : ℕ → ℚ) (ps : List ℕ) (cs : List Choice)
    (one : ∀ q, 1 ≤ f q) (tokens : ∀ q ∈ ps, q.Prime) (primes : ∀ q ∈ E, q.Prime)
    (spent : FleetTerminalWindow.oddSpend E ∣ ps.prod) (unique : (cs.map Choice.value).Nodup)
    (cover : ∀ q ∈ E, ∃ c ∈ cs, c.value = q ∧ c.oddPart = FleetOddTerminalCost.oddCost q) :
    WindowRowsData E f (windowPrepared f ps cs) := by
  classical
  let rows := windowPrepared f ps cs
  have perm := window_prepared_values f ps cs
  have represent : ∀ r ∈ rows, ∃ c ∈ cs, (windowMakeRow f ps c).tag = r.tag := by
    intro r hr
    have tag : r.tag ∈ ((cs.map (windowMakeRow f ps)).map WindowRow.tag) :=
      (windowPriced_tags f ps cs).mem_iff.mp (List.mem_map.mpr ⟨r,hr,rfl⟩)
    obtain ⟨row,made,eq⟩ := List.mem_map.mp tag
    obtain ⟨c,hc,make_eq⟩ := List.mem_map.mp made
    exact ⟨c,hc,by simpa only [make_eq] using eq⟩
  refine ⟨(windowSuffixes_facts _).1,perm.nodup_iff.mpr unique,?_,?_,?_⟩
  · intro q hq
    obtain ⟨c,hc,cq,_⟩ := cover q hq
    have vin := perm.mem_iff.mpr (List.mem_map.mpr ⟨c,hc,cq⟩)
    exact List.mem_map.mp vin
  · intro r hr
    obtain ⟨c,_,tag⟩ := represent r hr
    have eq : (windowMakeRow f ps c).gain = r.gain := congrArg Prod.snd tag
    exact eq ▸ windowRow_gain_nonnegative f (fun q => zero_le_one.trans (one q)) ps c
  · intro r hr hq
    obtain ⟨c,hc,tag⟩ := represent r hr
    have choice : c = r.choice := congrArg Prod.fst tag
    have gain : (windowMakeRow f ps c).gain = r.gain := congrArg Prod.snd tag
    obtain ⟨real_choice,real_member,real_value,real_cost⟩ := cover r.choice.value hq
    have same : c = real_choice := window_map_injective_on Choice.value cs unique
      c hc real_choice real_member ((congrArg Choice.value choice).trans real_value.symm)
    have oddpart : r.choice.oddPart = FleetOddTerminalCost.oddCost r.choice.value := by
      exact (congrArg Choice.oddPart choice.symm).trans
        ((congrArg Choice.oddPart same).trans real_cost)
    refine ⟨oddpart,windowChoice_exponent rfl oddpart,?_⟩
    have divides : FleetOddTerminalCost.oddCost r.choice.value ∣ ps.prod :=
      (Finset.dvd_prod_of_mem FleetOddTerminalCost.oddCost hq).trans spent
    have prime := primes _ hq
    have wt : FleetSeparableTokenBound.primeWeight f r.choice.value = f r.choice.value := by
      have singleton := FleetSeparableTokenBound.primeWeight_eq_of_prime_tokens f
        [r.choice.value] r.choice.value (by simp) (by simpa using prime)
      simpa using singleton
    rw [←gain,choice]
    change _ * f r.choice.value / ((windowTokenTake r.choice.oddPart ps).map f).prod = _
    rw [oddpart,window_cost_price ps tokens f _ divides,wt]

end FleetCertificate



/- The actual support subset determines one path through the finite sweep. -/
open scoped BigOperators

namespace FleetCertificate

def windowStart (s : State) (cap : ℚ) : WindowAcc :=
  ⟨s.budget,[],0,9*s.budget,2^s.exponent,cap⟩

theorem Witness.window_finish_actual {s : State} (w : Witness s)
    (T : ℕ) (large : 3 < T) (small : T ≤ w.reserved) (need : s.needDen < s.needNum)
    (enough : s.exponent + FleetTerminalWindow.dyadicSpend
      (FleetTerminalWindow.window w.support T) ≤ huge)
    (xs : List ℕ) (unique : xs.Nodup) (represented : xs.toFinset = FleetTerminalWindow.window w.support T)
    (rem : ℕ) (paid : s.budget = FleetTerminalWindow.oddSpend
      (FleetTerminalWindow.window w.support T) * rem)
    (acc : WindowAcc) (bs : List State) (sel : acc.selected = xs)
    (add : acc.dyadic = FleetTerminalWindow.dyadicSpend (FleetTerminalWindow.window w.support T))
    (left : acc.remaining = rem) (done : windowFinish s T (cutoff s) acc = some bs) :
    ∃ b ∈ bs, Counterexample b := by
  classical
  let E := FleetTerminalWindow.window w.support T
  have skip : (acc.selected.isEmpty && decide (cutoff s < T)) = false := by
    cases h : acc.selected.isEmpty && decide (cutoff s < T) with
    | false => rfl
    | true =>
      have both : acc.selected.isEmpty = true ∧ decide (cutoff s < T) = true := by
        simpa only [Bool.and_eq_true] using h
      obtain ⟨empty,above⟩ := both
      obtain ⟨q,hq⟩ := w.window_nonempty_of_cutoff T need (of_decide_eq_true above)
      have qxs : q ∈ xs := by
        have qt : q ∈ xs.toFinset := by rw [represented]; exact hq
        simpa using qt
      rw [sel] at empty
      cases xs <;> simp_all
  let spent := s.budget / acc.remaining
  let rest := removeCost spent s.tokens
  let v := s.exponent + acc.dyadic
  have form : (if 0 < acc.remaining ∧ spent * rest.prod = s.budget ∧
      rest.prod = acc.remaining ∧ v ≤ huge then some [⟨acc.selected ++ rest,v,T⟩]
      else none) = some bs := by
    simpa only [windowFinish,skip,Bool.false_eq_true,↓reduceIte] using done
  split at form
  next check =>
    have bs_eq := Option.some.inj form
    refine ⟨⟨acc.selected ++ rest,v,T⟩,bs_eq ▸ List.mem_cons_self,?_⟩
    have prod : acc.selected.prod = ∏ r ∈ E, r := by
      rw [sel]
      simpa [represented,E] using window_list_prod (fun r : ℕ => r) xs unique
    have inside : ∀ q ∈ acc.selected, q ∈ E := by
      intro q hq
      rw [sel] at hq
      have member : q ∈ xs.toFinset := by simpa using hq
      change q ∈ FleetTerminalWindow.window w.support T
      rwa [represented] at member
    have origin : ∀ q ∈ acc.selected ++ rest, q ∈ s.tokens ∨ q ∈ w.support := by
      intro q hq
      rcases List.mem_append.mp hq with h | h
      · exact Or.inr (FleetTerminalWindow.window_mem.mp (inside q h)).1
      · exact Or.inl (windowRemove_member s.tokens spent q h)
    have rest_prod : rest.prod = rem := check.2.2.1.trans left
    have accounted : s.budget * (∏ r ∈ E, r) =
        FleetTerminalWindow.oddSpend E * (acc.selected++rest).prod := by
      rw [List.prod_append,prod,rest_prod,paid]
      ring
    have residual := w.eraseWindow T (acc.selected++rest) large small enough origin accounted
    change Counterexample ⟨acc.selected++rest,s.exponent+acc.dyadic,T⟩
    rw [add]
    exact ⟨residual⟩
  next => cases form

theorem Witness.window_actual_path {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (seed : smallPureCheck composite = true) (T m : ℕ) (rows : List WindowRow)
    (large : 3 < T) (small : T ≤ w.reserved) (need : s.needDen < s.needNum)
    (ls : ∀ r ∈ w.support, m ≤ r) (ltok : ∀ q ∈ s.tokens, m ≤ q)
    (enough : s.exponent + FleetTerminalWindow.dyadicSpend
      (FleetTerminalWindow.window w.support T) ≤ huge)
    (pay : FleetTerminalWindow.oddSpend (FleetTerminalWindow.window w.support T) ∣ s.budget)
    (data : WindowRowsData (FleetTerminalWindow.window w.support T)
      (linearWeight (linearIncrement composite T m)) rows)
    (bs : List State)
    (ok : windowSweep (windowPrune s.need) windowTake (windowFinish s T (cutoff s)) rows
      (windowStart s ((s.tokens.map (linearWeight (linearIncrement composite T m))).prod *
        ((roundedPure composite T : ℚ)/scale))) = some bs) :
    ∃ b ∈ bs, Counterexample b := by
  classical
  let E := FleetTerminalWindow.window w.support T
  let f := linearWeight (linearIncrement composite T m)
  let W := FleetSeparableTokenBound.primeWeight f
  let P := (roundedPure composite T : ℚ)/scale
  let G : ℕ → ℚ := fun r => (((r : ℚ)+1)/r) * W r / W (FleetOddTerminalCost.oddCost r)
  let yes := windowSelect E
  let ys := windowPickedValues yes rows
  let xs := ys.reverse
  let A := FleetTerminalWindow.dyadicSpend E
  let D := FleetTerminalWindow.oddSpend E
  let cap := (s.tokens.map f).prod * P
  have p_cost : windowPickedProd yes (fun r => r.choice.oddPart) rows = D :=
    window_picked_prod_finset E rows (fun r => r.choice.oddPart) FleetOddTerminalCost.oddCost
      data.unique data.cover (fun r hr hq => (data.matching r hr hq).1)
  have p_value : windowPickedProd yes (fun r => r.choice.value) rows = ∏ q ∈ E, q :=
    window_picked_prod_finset E rows _ (fun q => q) data.unique data.cover (fun _ _ _ => rfl)
  have p_succ : windowPickedProd yes (fun r => r.choice.value+1) rows = ∏ q ∈ E, (q+1) :=
    window_picked_prod_finset E rows _ (fun q => q+1) data.unique data.cover (fun _ _ _ => rfl)
  have p_gain : windowPickedProd yes WindowRow.gain rows = ∏ q ∈ E, G q :=
    window_picked_prod_finset E rows _ G data.unique data.cover
      (fun r hr hq => (data.matching r hr hq).2.2)
  have p_dyadic : windowPickedDyadic yes rows = A :=
    window_picked_dyadic_finset E rows data.unique data.cover
      (fun r hr hq => (data.matching r hr hq).2.1)
  have set : ys.toFinset = E := window_selected_set E rows data.cover
  have unique : ys.Nodup := window_map_filter_nodup (fun r : WindowRow => r.choice.value)
    yes rows data.unique
  have rev_unique : xs.Nodup := by simpa only [xs,List.nodup_reverse] using unique
  have rev_set : xs.toFinset = E := by
    ext q
    have eq : q ∈ ys.toFinset ↔ q ∈ E := by rw [set]
    simpa only [xs,List.mem_toFinset,List.mem_reverse] using eq
  have lower : ∀ q ∈ E, 0 < q := fun q hq =>
    w.support_positive q (FleetTerminalWindow.window_mem.mp hq).1
  obtain ⟨ps,accounted,floor,⟨res⟩⟩ := w.exists_window_residual T m large small ls ltok enough pay
  have strict : s.need < P * (W s.budget * (∏ q ∈ E, G q)) :=
    res.need_lt_window_exchange E lower w.budget_positive rfl accounted composite sound seed m floor
  have p_tokens : W s.budget = (s.tokens.map f).prod :=
    FleetSeparableTokenBound.primeWeight_eq_of_prime_tokens f s.tokens s.budget rfl w.token_primes
  have price : s.need < cap * windowPickedProd yes WindowRow.gain rows := by
    rw [p_gain]
    change s.need < ((s.tokens.map f).prod * P) * _
    rw [←p_tokens]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using strict
  have nn : 0 ≤ cap := by
    change 0 ≤ (s.tokens.map f).prod * P
    rw [←p_tokens]
    exact mul_nonneg (zero_le_one.trans (FleetSeparableTokenBound.primeWeight_one_le f
      (linearWeight_one_le _) s.budget)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  obtain ⟨rem,hrem⟩ := pay
  have path : WindowPath yes s.need xs A rem rows (windowStart s cap) := by
    refine ⟨data.valid,data.nonnegative,?_,nn,price,?_,?_,?_,?_⟩
    · intro row hr ok
      have hq : row.choice.value ∈ E := of_decide_eq_true ok
      rw [(data.matching row hr hq).1]
      exact FleetOddTerminalCost.oddCost_pos _
    · change 2^s.exponent * _ < 9*s.budget * _
      rw [p_succ,p_value]
      exact w.window_subset_abundance E (fun _ hq => (FleetTerminalWindow.window_mem.mp hq).1)
    · change s.budget = _ * rem
      rw [p_cost]
      exact hrem
    · simpa only [windowStart,Nat.zero_add] using p_dyadic
    · simp only [windowStart,List.append_nil,xs,ys]
  exact windowSweep_follows yes s.need xs A rem (windowFinish s T (cutoff s)) Counterexample
    (w.window_finish_actual T large small need enough xs rev_unique rev_set rem hrem) rows
    (windowStart s cap) bs path ok

end FleetCertificate



/- Soundness of each concrete simultaneous-window instruction. -/
open scoped BigOperators

namespace FleetCertificate

theorem window_fold_eq (xs : List Choice) (b : ℕ) :
    xs.foldl (fun v c => min v c.value) b = (xs.map Choice.value).foldl min b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => exact ih (min b x.value)

theorem window_candidate_min (c : Choice) (cs : List Choice) :
    ∀ q ∈ c :: cs, cs.foldl (fun v t => min v t.value) c.value ≤ q.value := by
  intro q hq
  rw [window_fold_eq]
  rcases List.mem_cons.mp hq with rfl | h
  · exact fold_min_le_head _ _
  · exact fold_min_le_member _ _ _ (List.mem_map.mpr ⟨q,h,rfl⟩)

theorem windowChildren_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (seed : smallPureCheck composite = true)
    (s : State) (T : ℕ) (bs : List State) (pass : windowChildren composite s T = some bs) :
    Counterexample s → ∃ b ∈ bs, Counterexample b := by
  rintro ⟨w⟩
  cases gate : stepGate s with
  | false => simp [windowChildren,gate] at pass
  | true =>
    have gate_facts : s.needDen < s.needNum ∧ cutoff s + 1 < 2^exponentLimit ∧
        cutoff s < huge ∧ 3 < s.lower := of_decide_eq_true gate
    cases live : (rawChoices s).filter (choiceActive composite s) with
    | nil =>
      have empty : ∀ c ∈ (rawChoices s).filter (choiceActive composite s),
          w.reserved+1 ≤ c.value := by rw [live]; simp
      have impossible := w.support_lower_of_candidates composite sound gate (w.reserved+1)
        empty w.reserved w.reserved_mem
      omega
    | cons a as =>
      let m := as.foldl (fun v c => min v c.value) a.value
      let win := (a :: as).filter (fun c => decide (c.value < T))
      let basic := decide (3 < T ∧ m < T ∧ T ≤ cutoff s + 1 ∧
        s.exponent + (win.map Choice.dyadicExponent).sum ≤ huge)
      let test := basic && (decide (T < 2*m) || windowParentChecks composite s T m)
      let distinct := decide (win.map Choice.value).Nodup
      let tm := min (linearMinimum s.tokens) m
      let f := linearWeight (linearIncrement composite T tm)
      let rows := windowPrepared f s.tokens win
      let cap := (s.tokens.map f).prod * ((roundedPure composite T : ℚ)/scale)
      let swept := windowSweep (windowPrune s.need) windowTake (windowFinish s T (cutoff s))
        rows (windowStart s cap)
      have accepted : (if !test then none else if !distinct then none else swept) = some bs := by
        dsimp only [test,basic,distinct,swept,win,m,tm,f,rows,windowPrepared,windowStart,cap]
        simpa only [windowChildren,gate,Bool.not_true,Bool.false_eq_true,↓reduceIte,live] using pass
      cases ok : test with
      | false => simp [ok] at accepted
      | true =>
        cases du : distinct with
        | false => simp [ok,du] at accepted
        | true =>
          have sweep_ok : swept = some bs := by simpa only [ok,du,Bool.not_true,
            Bool.false_eq_true,↓reduceIte] using accepted
          have valid : basic = true ∧
              (decide (T < 2*m) || windowParentChecks composite s T m) = true := by
            simpa only [test,Bool.and_eq_true] using ok
          have bounds : 3 < T ∧ m < T ∧ T ≤ cutoff s + 1 ∧
              s.exponent + (win.map Choice.dyadicExponent).sum ≤ huge :=
            of_decide_eq_true valid.1
          have candidates : ∀ c ∈ (rawChoices s).filter (choiceActive composite s), m ≤ c.value := by
            rw [live]
            exact window_candidate_min a as
          have floor := w.support_lower_of_candidates composite sound gate m candidates
          have small : T ≤ w.reserved := by
            have lo := bounds.2.2.1
            have hi := gate_facts.2.2.1
            have z := w.reserved_large
            omega
          let E := FleetTerminalWindow.window w.support T
          have terminal : ∀ r ∈ E, ∀ q ∈ w.support, ¬q ∣ r+1 := by
            have alternatives : decide (T < 2*m) = true ∨ windowParentChecks composite s T m = true := by
              simpa only [Bool.or_eq_true] using valid.2
            rcases alternatives with width | parent
            · exact FleetTerminalWindow.all_terminal w.support m T w.primes_three floor
                (of_decide_eq_true width)
            · exact w.window_terminal_of_checks composite sound gate T m bounds.2.2.1 floor parent
          have paid : FleetTerminalWindow.oddSpend E ∣ s.budget :=
            FleetTerminalWindow.joint_odd_budget_of_terminal w.support w.p s.exponent s.budget
              T w.reserved w.primes_three w.reserved_mem small w.seed_three w.reserve_three
              terminal w.balance
          have cover : ∀ q ∈ E, ∃ c ∈ win,
              c.value=q ∧ c.oddPart = FleetOddTerminalCost.oddCost q := by
            intro q hq
            obtain ⟨member,below⟩ := FleetTerminalWindow.window_mem.mp hq
            have maxq := bounds.2.2.1
            obtain ⟨c,active,value,cost⟩ := w.window_terminal_choice composite sound gate
              q member (terminal q hq) (by omega)
            rw [live] at active
            have smallc : c.value < T := value.symm ▸ below
            exact ⟨c,List.mem_filter.mpr ⟨active,decide_eq_true smallc⟩,value,cost⟩
          have data : WindowRowsData E f rows := window_prepared_data E f s.tokens win
            (linearWeight_one_le _) w.token_primes
            (fun q hq => (w.support_primes q (FleetTerminalWindow.window_mem.mp hq).1).1)
            paid (of_decide_eq_true du) cover
          have exponent := window_picked_dyadic_finset E rows data.unique data.cover
            (fun r hr hq => (data.matching r hr hq).2.1)
          have bound := window_picked_dyadic_le (windowSelect E) rows
          rw [exponent,window_prepared_exponents] at bound
          have enough := (Nat.add_le_add_left bound s.exponent).trans bounds.2.2.2
          exact w.window_actual_path composite sound seed T tm rows bounds.1 small gate_facts.1
            (fun q hq => (min_le_right _ _).trans (floor q hq))
            (fun q hq => (min_le_left _ _).trans (linearMinimum_le s.tokens q hq))
            enough paid data bs sweep_ok

theorem window_exclusion_of_plan (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (seed : smallPureCheck composite = true)
    (s : State) (code : List ℕ)
    (accepted : windowPlan (leafOKLinearDirect composite) (windowChildren composite) code [s] = true) :
    ¬ Counterexample s :=
  windowPlan_sound Counterexample (leafOKLinearDirect composite) (windowChildren composite)
    (leafOKLinearDirect_sound composite sound seed) (windowChildren_sound composite sound seed)
    code [s] accepted s List.mem_cons_self

end FleetCertificate


#print axioms FleetCertificate.windowSuffixes_facts
#print axioms FleetCertificate.windowSweep_follows
#print axioms FleetCertificate.Witness.exists_window_residual
#print axioms FleetCertificate.window_picked_prod_finset
#print axioms FleetCertificate.window_picked_dyadic_finset
#print axioms FleetCertificate.window_picked_dyadic_le
#print axioms FleetCertificate.windowChoice_exponent
#print axioms FleetCertificate.window_prepared_data
#print axioms FleetCertificate.Witness.window_finish_actual
#print axioms FleetCertificate.Witness.window_actual_path
#print axioms FleetCertificate.windowChildren_sound
#print axioms FleetCertificate.window_exclusion_of_plan
