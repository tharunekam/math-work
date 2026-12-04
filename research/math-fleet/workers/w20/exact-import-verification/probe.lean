import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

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

def properFactor (n d : ℕ) : Bool := decide (1 < d ∧ d < n ∧ n % d = 0)

theorem properFactor_sound {n d : ℕ} (h : properFactor n d = true) : ¬ n.Prime := by
  have hd : 1 < d ∧ d < n ∧ n % d = 0 := of_decide_eq_true h
  intro hp
  have hdiv : d ∣ n := Nat.dvd_of_mod_eq_zero hd.2.2
  rcases hp.eq_one_or_self_of_dvd d hdiv with he | he <;> omega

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


theorem mersenne_one_lt (a : ℕ) (ha : 2 ≤ a) : 1 < 2 ^ a - 1 := by
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  norm_num at bound
  omega


theorem pure_price_bound (composite : ℕ → Bool) (N a : ℕ)
    (prices : purePriceChecks composite N = true)
    (ha : a ∈ smallPureExponents) (large : N ≤ 2 ^ a - 1) :
    refinedCharge composite (2 ^ a - 1) ≤
      (roundedCharge composite (2 ^ a - 1) : ℚ) / scale := by
  apply chargeCheck_bound
  have entry := all_true_of_mem _ _ prices ha
  simpa [large] using entry


theorem roundedPureFinite_filter (composite : ℕ → Bool) (N : ℕ) :
    roundedPureFinite composite N =
      (smallPureList N).foldl (fun B a =>
        ceilDiv (B * roundedCharge composite (2 ^ a - 1)) scale) scale := rfl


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


theorem pure_tail_rounding :
    (2 : ℚ) ^ 61 / ((2 : ℚ) ^ 61 - 4) ≤ (roundedPureTail : ℚ) / scale := by
  decide +kernel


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

theorem linearWeight_one_le (W : ℕ → ℕ) (q : ℕ) : 1 ≤ linearWeight W q := by
  rw [linearWeight_eq]
  exact le_add_of_nonneg_right (by positivity)

theorem linearRounded_bound (ps : List ℕ) (W : ℕ → ℕ) :
    (ps.map (linearWeight W)).prod ≤ (linearRounded ps W : ℚ) / scale :=
  FleetRoundedProduct.rounded_product_bound scale (fun n => ceilDiv n scale)
    (fun q => scale + W q) scale_positive (fun n => ceilDiv_cover n scale scale_positive) ps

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

theorem linearMinimum_le (ps : List ℕ) (q : ℕ) (hq : q ∈ ps) : linearMinimum ps ≤ q := by
  cases ps with
  | nil => simp at hq
  | cons p ps =>
    rcases List.mem_cons.mp hq with rfl | tail
    · exact fold_min_le_head ps _
    · exact fold_min_le_member ps p q tail

theorem roundedCharge_checked_of_le (composite : ℕ → Bool) (r C : ℕ)
    (large : 1 < r) (cover : roundedCharge composite r ≤ C) :
    chargeCheck composite r C = true := by
  have g := parentFloor_one_lt composite r large
  have den : 0 < chargeDen composite r :=
    Nat.mul_pos (Nat.zero_lt_one.trans large) (Nat.sub_pos_of_lt g)
  have hi := ceilDiv_cover (scale * chargeNum composite r) (chargeDen composite r) den
  apply decide_eq_true
  exact ⟨large, den, hi.trans (Nat.mul_le_mul_right _ cover)⟩

theorem dyadicFloor_one_lt_of_token (composite : ℕ → Bool) (q N : ℕ) (prime : q.Prime) :
    1 < dyadicFloor composite q N := by
  have exponent : 1 ≤ dyadicIndex composite q N := scan_ge _ 100 1
  have power : 2 ≤ 2 ^ dyadicIndex composite q N := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) exponent
  have product : 4 ≤ q * 2 ^ dyadicIndex composite q N :=
    Nat.mul_le_mul prime.two_le power
  change 1 < q * 2 ^ dyadicIndex composite q N - 1
  omega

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

theorem purePriceChecks_by_construction (composite : ℕ → Bool) (N : ℕ) :
    purePriceChecks composite N = true := by
  apply linear_all_intro
  intro a ha
  by_cases included : N ≤ 2 ^ a - 1
  · simp only [if_pos included]
    exact roundedCharge_checked_of_le composite _ _
      (mersenne_one_lt a (smallPureExponent_two_le a ha)) le_rfl
  · simp only [if_neg included]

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

end FleetCertificate

end

section

namespace W20ShortFactorDispatch
private def seedAt (i : ℕ) : ℕ :=
  let k := i / 64
  let j := i % 64
  (if k<38 then (if k<19 then (if k<9 then (if k<4 then (if k<2 then (if k<1 then ((0x1e0e162c00000400010527080215ce0100010503040102153f070007081007000c021806010b0f080806000b03240001002b3b020415011a0303050a001009 : ℕ) >>> (8*j)) % 256 else ((0x60106a000a0e00c0006800fc0004800061403004340c6500c0010000405e020700efe000002406000b81004000001c08020d8c04207000181c14000541a270300404182c80c1000 : ℕ) >>> (9*j)) % 512) else (if k<3 then ((0x20d8207b038040a00091d8323b5300400020e0202e030580002000181002051a8383808010301804030347c070280430020909a2a0900004000000024021908814000d090041a40 : ℕ) >>> (9*j)) % 512 else ((0x124c10b44144062204c022030218022c0810c4c00074081040050390000050604180220405204020c18126448820c00687000c3850571336 : ℕ) >>> (7*j)) % 128)) else (if k<6 then (if k<5 then ((0x3180006880001404070001c161a018249a000789ada15120a41801150082e052387804000d888180a05060161b06804000e0e80012050404c04100c000121100810000b008000006 : ℕ) >>> (9*j)) % 512 else ((0x1928220805460141c0304c260755024063f028002408008080400070001c03030000c02030440c0103008100307830002805804061a0a1740000030000a0000810080e3a03c0019 : ℕ) >>> (9*j)) % 512) else (if k<7 then ((0x29c104000029086187185044186e0619910721a00c1463182511a70023c80a12449a53010c40c1a49e830c010f002006 : ℕ) >>> (6*j)) % 64 else (if k<8 then ((0x10042860820001247460b0c6c5b920040371800081203c002101c080be6c203140420d1464084380918400600029640d82000040a4c14296 : ℕ) >>> (7*j)) % 128 else ((0xc00200004c6010a04f830a24f8514001013a0839e5a044048034101a0199010230dc6060410d040c036080888302000040800f000414493 : ℕ) >>> (7*j)) % 128)))) else (if k<14 then (if k<11 then (if k<10 then ((0x6201966a403d37e2d4b7000820218203451618004521031a640c0810a08a040279ea40018406164c0830400183029cc010040d1a0820181 : ℕ) >>> (7*j)) % 128 else ((0xe0200201008180c0b040840e0011818305d0202c92050580002090b810240b0280000000580208400083c840c0181c00093681005440500c06020a81c0000020580200020300e18 : ℕ) >>> (9*j)) % 512) else (if k<12 then ((0xe0d5000021f03001cb8b020018004781450c1815d02205011400c80000c7020800d2f420408913082a7429808d06001880a4c4831420205 : ℕ) >>> (7*j)) % 128 else (if k<13 then ((0xd0041c170483000011180008201027c062d028401e020180c00190b018000a2381c662121814040100830747f000c410000102c0a020a008001401814780e0d8084408004881a03 : ℕ) >>> (9*j)) % 512 else ((0x104060400000d03070202000299120000210500074c0d01001b00060d0e0d07080704080e2a011401120205300500070003060004100309000000010218101b : ℕ) >>> (8*j)) % 256))) else (if k<16 then (if k<15 then ((0x200012160309004032680802011486c08060082002250002c00052281402070281404070b80026031a85c40020603800150f04014090186a6802038000209008281809020106c0b : ℕ) >>> (9*j)) % 512 else ((0x40000070513150d0b08040f050134051600030d031206000b1c0330010702020d07000002040a2f0400080a00050418000804e41a0104071215010521aa0204 : ℕ) >>> (8*j)) % 256) else (if k<17 then ((0x3c3c280319810340003800ae000380c1818020280e0f0701800000402c2a00060200e080080c2600000100014028302c04108187208010182a06038001806000000427010200404 : ℕ) >>> (9*j)) % 512 else (if k<18 then ((0x10030180505c070080a00014050060000800e4802415004d9154040000200801000100cc060001b03c11000030b400004000140a0007e0040010005040270540502803034050582a024620480005c00 : ℕ) >>> (10*j)) % 1024 else ((0x7000ed626000200000503180e0100000f176c35270021070426032900030415572e1104021600250301000d04010a010e080700012b000006050d0003000034 : ℕ) >>> (8*j)) % 256))))) else (if k<28 then (if k<23 then (if k<21 then (if k<20 then ((0x7c858c00224e19100b5cabe61601d118b9016cf0473a384204d1441402001c27881d065c0010e7046916e5d3401018c2 : ℕ) >>> (6*j)) % 64 else ((0x7040b0603272a050001000601060b04c7030100050d030832041208071d0a0a1201113c2501000007060f12080f01000100121e031a02070f020d0005081b27 : ℕ) >>> (8*j)) % 256) else (if k<22 then ((0x6808002403010001e038000c230904056280789aee060b85808040104004000a808100c00004000300026800f0400c16080005c0200028140c050080438000f86c2404000183009 : ℕ) >>> (9*j)) % 512 else ((0x9d080e02058540207048000c07008181439108040c060108c0e0004064200800004027a1484072640000416630d810242b0b01806000301c000300800000201078120c020086001 : ℕ) >>> (9*j)) % 512)) else (if k<25 then (if k<24 then ((0x20380400018ac12030398818030c00806090c0d402030101c000b04817602d0a064060f04014b00b0d8180a0e1a820c805018082a020580c1404408001617040109c010900c0400 : ℕ) >>> (9*j)) % 512 else ((0x2a1eda108000071c906851600023162808c0ec0b0001640151000003334c38a2e0052c000c08b5e04e801224f85069c80e001c00416284a0 : ℕ) >>> (7*j)) % 128) else (if k<26 then ((0x1e02c00140a820440106020320100838001c002580013006140c1a0691c08000200006040d8380206018480c010e80c020300000080000810140306040020b0483c76000206ce40d : ℕ) >>> (9*j)) % 512 else (if k<27 then ((0x160008ab1e0204154903220900001c01010b1600000d0b020f0a1c02001e16000024090a3a07140b0731020e050f000417120012085a01081d0c05000b050401 : ℕ) >>> (8*j)) % 256 else ((0x10f133502000307120707170d05040002171400311336000600000001133f0b460e00b6001b190202003ca10a0a2201000208006d00033903080414121a001c : ℕ) >>> (8*j)) % 256)))) else (if k<33 then (if k<30 then (if k<29 then ((0x201080a042862c783853cec00b02a0001063c7850645322001c00090c07011a0018a0000a020c0c3810424a053a0c5820288080149000e : ℕ) >>> (7*j)) % 128 else ((0x30082850088f23001cd801c4028f0404080021008409000006e556830abc68a17309890194c860a180051e0da0406009036444a001420491 : ℕ) >>> (7*j)) % 128) else (if k<31 then ((0x38040a0b0202008001f8000c050302000030c8681602058001c0200808040801808360c09870040e0400001920b00c080c12804320d0081804020280810091c00400060281c0221 : ℕ) >>> (9*j)) % 512 else (if k<32 then ((0xd1580a010001c0259010081a02098000005008cc002100058022f078000c09018180103008647c070787c0a0d020180007050b4041016854000100000205b0c00c001d018ac201b : ℕ) >>> (9*j)) % 512 else ((0x5830040d0100478100394c2e030080c1204010040a020001468050102068150044008d0020b8a60a008401005008080e0205824180a000180616000d0960b0405012000e8200401 : ℕ) >>> (9*j)) % 512))) else (if k<35 then (if k<34 then ((0x1d090112030f090b12010100070410600010131208008c0e3803bafb22131401020f00030a0308011600310d14072a132708020005030504041b012b010f0048 : ℕ) >>> (8*j)) % 256 else ((0x6140211012118024a1000001c05030b07010428042c0a060200001b040708000903070002016f0806150e32032f0d040e000a03060ccf040202182f0a059e0e : ℕ) >>> (8*j)) % 256) else (if k<36 then ((0x3040001220009010905021401000220000001031c1104200c010108000b000201000036030601034900120180272003050c0006010007080600916e10020f00 : ℕ) >>> (8*j)) % 256 else (if k<37 then ((0x1d040107091110040711110e10081d0402013f010e034e02061b025e02130400050b090c060f00b01b0e000203030012000c01000b1a081401002a020b000006 : ℕ) >>> (8*j)) % 256 else ((0x745cf0004027d2140160b000c080455c1011a183b81228381082e2011a0cf80020c3800600b132a7800d044c101287038312142036000900 : ℕ) >>> (7*j)) % 128)))))) else (if k<57 then (if k<47 then (if k<42 then (if k<40 then (if k<39 then ((0x1900026110181012050686016150000304060b8000a03018241e00038000e1a038740a060a84436240380002000981c48121081c10230b054a20b058847c0f0901854ed099400001 : ℕ) >>> (9*j)) % 512 else ((0x1a10032c03032c0c14130d050e00010000150143070a00090304063800000b0b042b921e08020004010010100224000200203306000600010201061001161703 : ℕ) >>> (8*j)) % 256) else (if k<41 then ((0xe0b201315060001000000010a0001000200051b060c1d03000803030a25050807a71003020f01003012074a07140004000a0000000d1a2621120046160303 : ℕ) >>> (8*j)) % 256 else ((0x50e020e01070101c9000315060f09020d040f040802050d000a0202030c011707000101010302040300190403051e0400010307001305190c13341b350a291a : ℕ) >>> (8*j)) % 256)) else (if k<44 then (if k<43 then ((0x20028412142b00a1c91f10a41830008b81004c1882e2c58e135010e1a0480700048851a988821a28382041820c8c48102080070c0400700 : ℕ) >>> (7*j)) % 128 else ((0x207310508241300000205020001061e030b08090212000100004f090201010313070003010700080001071100141d0206000121000a031a0b120909049c1600 : ℕ) >>> (8*j)) % 256) else (if k<45 then ((0xe0000f5c0400c00000000c480910a0ca010a200080450183081818c06100980031086305058f20045130aec2f354a40002614e861024002 : ℕ) >>> (7*j)) % 128 else (if k<46 then ((0x1c6803d9a353812c20a07146410400707800200c0e0a200961228d80700044b0a39297041870028203230a24a001e0b580006c0433400500 : ℕ) >>> (7*j)) % 128 else ((0x7460428450c4040b8641f1e03c12d91c423c3f35880800060018ce7400409423627c230205330ccd1144008156f04094 : ℕ) >>> (6*j)) % 64)))) else (if k<52 then (if k<49 then (if k<48 then ((0x10104310018b509080804000601000123081b1321090c0004001012190906001e000901131802000010030ab60006001a00010112fe1d0328020e000709003c : ℕ) >>> (8*j)) % 256 else ((0x400c04090886400380b89c9c02080e8160b010082e811002c1201018000800075983020010142a3a3182024001584c020102864060609800060d020000000320042a13010045a1c : ℕ) >>> (9*j)) % 512) else (if k<50 then ((0xa000850a2c19e209878054ca00e32240000e0071102041810a00680000808402204270e0d6941e6400706302130600a011620027000c786 : ℕ) >>> (7*j)) % 128 else (if k<51 then ((0x282c380605030154c0405c1223210140c09090580e01050041e0a00860083d06848cc03000181815038d4200700818101d038e83413148201208000400e190406824040e018060c : ℕ) >>> (9*j)) % 512 else ((0x2b40000a2d21000002002a1020f202880902543800a080130c001080a0811f100400003f810a003c08e100838c1c043811a10798007c088 : ℕ) >>> (7*j)) % 128))) else (if k<54 then (if k<53 then ((0x23030a09300131471619000e57160019340802070407034b00411c0809010407090008000100581203050b00210d051704420a03002be91f0102011a1d002b : ℕ) >>> (8*j)) % 256 else ((0x701000519100e0025110001080a070a01080a001b050520040100200006020303160000001e050d04b201110fd020c950130004072a55020004020728030000 : ℕ) >>> (8*j)) % 256) else (if k<55 then ((0x64020b040020a080043c003701818002f038180a02000001a0f068002201000a400000582c10000080018000f00810032605408090485c18061082c1e000200800120300c0808 : ℕ) >>> (9*j)) % 512 else (if k<56 then ((0x6c4687b0344823c2532df9c100115244008045b7490804855c400500c1c07b1258000f041001130c02403c34803ca6a4 : ℕ) >>> (6*j)) % 64 else ((0x102010b0001022c28310301000009003000030c003908030020092b09a7000606060b13010d1801051201011001011008000c0801081003001d050a31050402 : ℕ) >>> (8*j)) % 256))))) else (if k<66 then (if k<61 then (if k<59 then (if k<58 then ((0x8140b081c0a0501060f09030c0003030459080e021a0902004c071c000003080d0a080001050200020614120400091f130d010a005400211c00000908ed0b06 : ℕ) >>> (8*j)) % 256 else ((0x1b0199015e10010000130505c50003000b010230000c00180b05170000050006000301020c00000003040308170201050f0409010d200e040b1d1b000416171a : ℕ) >>> (8*j)) % 256) else (if k<60 then ((0x2e34480002c00232082a9047ca06106c18d0c380850058a8008080800984c49040c000521010000000001a0c0a1441810102282030001202 : ℕ) >>> (7*j)) % 128 else ((0x8170904013a1600010f06065709000809060025020400051601191b00001f1d0000000d2a0515001d1a31300a00000a09020c05021503041f03021201540a8b : ℕ) >>> (8*j)) % 256)) else (if k<63 then (if k<62 then ((0x403848240a81024000a0104209920400e0f0a8003000008c01c06230c812390181c02070783c000c0284c48001e0341e04008500e02008004000020213a0101814060a070048201 : ℕ) >>> (9*j)) % 512 else ((0x13414030101be0710021100000047030014080879003100080200000502180523042401000801030b000e060d2603280009123400022f00050026060003020b : ℕ) >>> (8*j)) % 256) else (if k<64 then ((0x30106040454080900000006090b1724ab021b0c0a171400090301046109001b0b1a110a0a04010405061705060412090a0a091a1a0201011d400e040b0908 : ℕ) >>> (8*j)) % 256 else (if k<65 then ((0x100170a1110385a2319000100054a1622180000210d290201140ce4002105080153001704000003021626030301152120001518610f0256000b170b1303000b : ℕ) >>> (8*j)) % 256 else ((0x204c0529525010400701041c4493000e801604a001220786080409b100c60a319800b001860012043080864010022419c0aa41110000012 : ℕ) >>> (7*j)) % 128)))) else (if k<71 then (if k<68 then (if k<67 then ((0x147060d00803000c74298001c0811404380391c3950a14100120188e045000420bc0180806a8b004c4806114886060048c0e240184438080 : ℕ) >>> (7*j)) % 128 else ((0x309000d2a02010b320c13060f02bc2306000307064909280b03010e0003320205002e125c001608002306032805000503090b00310210271f08070d01061625 : ℕ) >>> (8*j)) % 256) else (if k<69 then ((0x10a000001030d0302010d0014a50d0b190300090026012c0402081a100b06170702052c5a08001d55100200211d08060001060120070c120c0e0b081a00021b : ℕ) >>> (8*j)) % 256 else (if k<70 then ((0x5c130b4ca0341060c70022803190c000c0c102d19d3001a00400e62830834800452422c32d224d9dc55154805b914201 : ℕ) >>> (6*j)) % 64 else ((0xdf0420c208004004041220014f1d44c355a8400802478c03002961830413000ec28b1030512d70035a605d002988173 : ℕ) >>> (6*j)) % 64))) else (if k<73 then (if k<72 then ((0x1c02008e05000b0800080f070503002608000010a300001c080103023413090819190017281c04030b022e0002051100000808140213030b1303020c9d07010b : ℕ) >>> (8*j)) % 256 else ((0x31c0808160400180b0104460c360d00020b0000191a4200000009000b350413010000040200b0130000020b0b28010500070509070d050354070704040a1412 : ℕ) >>> (8*j)) % 256) else (if k<74 then ((0xa81800020080ea41a0482c5c0801844060003868000c00008080f000742c100100818020080464230e00c160b06824700703000041303814009b0000c0207128000001268044602 : ℕ) >>> (9*j)) % 512 else (if k<75 then ((0x5825309140030002401800400009004818f00642af24100080a08000023c00028141001b2c00144285961a0548548040800c20c900624088 : ℕ) >>> (7*j)) % 128 else ((0x0 : ℕ) >>> (1*j)) % 2)))))))

private def indexAt (i : ℕ) : ℕ :=
  let k := i / 64
  let j := i % 64
  (if k<120 then (if k<60 then (if k<30 then (if k<15 then (if k<7 then (if k<3 then (if k<1 then ((0x2b801400d00100200405500300700101425304e00100602902600f01a0370040020057330010132b702a00100288300c00a00500700300300500302500200102d02900d00401a00a00900600900201300700b00400200c00d00100201500800a : ℕ) >>> (12*j)) % 4096 else (if k<2 then ((0x8008030130040c40084b0401500900108fcfc0101d02203802001046040018030044e40b8010060680b00a0420080b3e20020040e80400a0181201201000403819002008048020200140f00a00604c1880104e0080180a : ℕ) >>> (11*j)) % 2048 else ((0xc04c0183a0a40080189701805c2d81b0040106305600202c030050c200c088030111e00100800600806804002020008020880bc2915005c0040580502400c0101201812c7880401a0040180303a0940e83103a00401055 : ℕ) >>> (11*j)) % 2048)) else (if k<5 then (if k<4 then ((0x29a1cc4882d04000c038160460a0040010040400080a00e0040200e06e0700502801e0040702a8b80780a0020140543c0020060d804809036dd004805006090008d201e0483f8060180100380302e00b5102b0b90d805803 : ℕ) >>> (11*j)) % 2048 else ((0x40a40780700d4e80680100601401828100004008040dc034008050040980c0060020381109800600c1a8272ec04c040230ea009bd8010e80080304100e024030490740640c80b05601f6080d06a0103f03801c0a401005 : ℕ) >>> (11*j)) % 2048) else (if k<6 then ((0x1207c0100a01c0600200700a2d9290490560074280a01c7100080303c00407adf0040285b00e0201d4190240100100180202006c01e6b06c0542584804e0083f801037e08048041801f4178100280090985a0903ac00805 : ℕ) >>> (11*j)) % 2048 else ((0x80280a0020080140280305e0180803900400c0480808f33c0c8151482b4338020400100280363a1580081e53e0140b07d0700e80187e030038020010100080b4b502e5bc0d0100480f1d100c00ae0c1300400402c05803 : ℕ) >>> (11*j)) % 2048))) else (if k<11 then (if k<9 then (if k<8 then ((0x200720900100c07b00a02886203400500203600500411100634e00700f00300303c00201701100300a0450dc02a02100502801300104700803608702b0017ba03d24400401a00300f02003b00100302a00407f01801f49523000e006001085 : ℕ) >>> (12*j)) % 4096 else ((0x320140bc5a83624008f0718c7a00082f0065380182e0ea01c0500107800c01802003ea00d0080100340487a1260089080400e0042380107c00c06315004098198010380400b85501a0080d0060368640280300403004802 : ℕ) >>> (11*j)) % 2048) else (if k<10 then ((0x1c0010c000d00202717400300300200101500c01000d00f00d04100a00200500e05685601c00800409c0852b101d00304201300700600400800e01500200300115c0116900b900300226903805f1fa01300103a01a0f300b0010091e908600a : ℕ) >>> (12*j)) % 4096 else ((0x2ca85680aea61f802804022025c4123054598080011962a80d90200601c0501e0054980082100204c050280782981780f010030008040040044d80b00200c1481910600c028090040180080401800c010830036bc9301a : ℕ) >>> (11*j)) % 2048)) else (if k<13 then (if k<12 then ((0x69201400600500100200100508624a00100100800500a0020110010d200e84f03c00301100204000100100a00300200402c03773b0010ae0190094780010030920040c801b04d00119c14703d00500209c00a0090010000010001bc00305f002 : ℕ) >>> (12*j)) % 4096 else ((0x100500200100200252400300100a0200092e602701101b81a00b00204f0070010374f10271960000190040050030004e800301e0a004400a00202000314100100024d07a0be00c02d00200500400602b03d04600000c00666c53c0c5234003 : ℕ) >>> (12*j)) % 4096) else (if k<14 then ((0x4250f7600000800400857f6200c008080040083701a0240480104800605004822025110028040040004b80600801409001a84168088040000000180100235c008040143cc00002002b500009000202851004c8e0d801807 : ℕ) >>> (11*j)) % 2048 else ((0xe0080b11f0060500480600a0140100500c0200c00604e0200780c00c1480181602a6840000417a04004804034000068060c002013000b34168062cb000088048210060ac3e007d7a0090b80701800c068f700a0101a800 : ℕ) >>> (11*j)) % 2048)))) else (if k<22 then (if k<18 then (if k<16 then ((0x24e00800fa60060000d3bf0020d4019310300a80085c0b80081957b19c0c816dc600602c0080101e02c0f80300400c048084e600802104008130008010880d807ad7004008020080360040c0080040dc018450020141600c : ℕ) >>> (11*j)) % 2048 else (if k<17 then ((0x2500509b00705a00100400303a00302c0390bb02201d00300600200100000200a02e11c00a51072100f4e203e04000200400500333300600000060000b00906800101903100a00300004785a05100101d3580010120000070020000010002b2 : ℕ) >>> (12*j)) % 4096 else ((0x1c25fa00700100002f00d0040110030000032bc01600701c00002002c0010050330100005c700243b00000100000700d01200502800700100300903a00569600801500d00003700f8690670420000023d00010180070167b4003697031026006 : ℕ) >>> (12*j)) % 4096)) else (if k<20 then (if k<19 then ((0x2801301600005901d0000240000000510080050080020060014ae0000051590070010006d00f706800000165700000028d00e00200000003a00000134b0135e20fe17b00285f06f0ce64200f00900374300269c00200c00000100100262a000 : ℕ) >>> (12*j)) % 4096 else ((0x22008010020060080983023400af28050560600ebb90020143480a2180301495700034c25bd85ea0101a0560280980739204c00057d742a60340a00f110000d90230060f00100200000c0180002a2c2b402f00e000d1013 : ℕ) >>> (11*j)) % 2048) else (if k<21 then ((0x1c0080900f19000c01d12001f5c2300904a000010010140101281b008014030162360080206496e29c578060040200185a0060082388d0220241e815030008008ce0b5d340080c01e1980502861a008078163fe0280080c : ℕ) >>> (11*j)) % 2048 else ((0x555c01d03404800100100666100000006800700303700200a00b0eb00101f00000200800001f0011cf00103200200100200004d0100000000040010b807400401100051100202900500911900181d10b7c700000202e00d00201700501e007 : ℕ) >>> (12*j)) % 4096))) else (if k<26 then (if k<24 then (if k<23 then ((0xf0026d281b01100600300188900100301a00100a00000000509a00000200500316400802f00400b0091830030070010020030133000040300020000094c20b600f0ba0100010015e880100300200300100200700900200600d001000039000 : ℕ) >>> (12*j)) % 4096 else ((0x1c2019968000003a002807000000009a4005b50074ce0020dc0080200400cb704c02c000028ac009480138004b20840096e0864903704a0064380280502800801027000b940b8e200200c38004014aec0100d00bf8802806 : ℕ) >>> (11*j)) % 2048) else (if k<25 then ((0x60000244d012000000040042c4c880a0040140d80000a0240080502d0240000036c0040050b0020340580000409c000040040200c80a002000038160800303a8000000a80383d00e14800008a10b5c0780002225000001 : ℕ) >>> (11*j)) % 2048 else ((0x1200800108a00a00200c0320005ae50900001302300e15300900400200f00100056301701108a0011226ed0a614c05502315f32f01400501f00700c00302500700800103d01c00d00300119300400801c004001000006000032000860001871 : ℕ) >>> (12*j)) % 4096)) else (if k<28 then (if k<27 then ((0x400c120090060040a800b4203401ad1006010010290003beb380401a00c1f01a0143500181f0060404c8042700080400100a008020064e204803842e200d81000701a0000b801a0f4a24b800004c380500000201001002 : ℕ) >>> (11*j)) % 2048 else ((0x40002b81b0865380100200c00643c263be0a07802200009402da800e140090038d60040180b000001298050180040000503d250010042120100e88b00c02c0783cc500002700a29b3800e07b11400c019e7435ab47880c : ℕ) >>> (11*j)) % 2048) else (if k<29 then ((0x324004030005980b40380c00c5540b001004114028000060182980f00e0140b80a00316001807000b8c0482301563c02000000008178010e403c02008d700080000e2cc0c58300101c040000ed54602401003022004050a4 : ℕ) >>> (11*j)) % 2048 else ((0x18008020060680040b01500c238008d07da0500100104001c018064200800080601c3d403a110040000301439e054110080020200086600001002008000000020bb0021ad5f49317810c0082800e03802814008a681d88f : ℕ) >>> (11*j)) % 2048))))) else (if k<45 then (if k<37 then (if k<33 then (if k<31 then ((0x30020030021811d400000100900102804302a00601826f00717301900400402900901603300200300500000102107a01a01600201200300384300300500a0ce00202c00500202e00314a62700100700649200400c0a100701e037012004014 : ℕ) >>> (12*j)) % 4096 else (if k<32 then ((0x72680e400000a00200400100570d7f900501c81903700700803600100100f09100302500c09c00200400a00003600120b0101c61ca03f0000090022800002ce2f808101100800330700802600600700100200800301900100038300c0013b3 : ℕ) >>> (12*j)) % 4096 else ((0xf00500000706f01c00b0030050000036460040030010000010002c00150010200057302a100000706d5ea0005050066e400200301300148600b0162080000057ee24f81600801b0010683c219400185400885c2962ea25f001002000603045 : ℕ) >>> (12*j)) % 4096)) else (if k<35 then (if k<34 then ((0xb0548168079cba940680100a0a0010090020280480400c0100382a008007f180008a0180380400000c2200521c0180500400a054000040420040000c0020086881a00a00002000018010008160160000100510800001024 : ℕ) >>> (11*j)) % 2048 else ((0x141580200123c0000142a1209200300087c718268000140d8038010200103d8006d20000000e02a0140080045ee7c0480600626caa800fa40180107edfa00824803002004010040ec004011a60500400000302e0007c001 : ℕ) >>> (11*j)) % 2048) else (if k<36 then ((0x770020210252b584c1490281b300d00200182f3402ed01e00000300200000100100701503a00103f0000060510ec00001200000100000703000411700400907d01700c00d03300021504001200700740b00100a007002100003016549689059 : ℕ) >>> (12*j)) % 4096 else ((0x200100180966fdec0062301c00801000001220028004c00747a800007ea5750044ae006e09b0008004090010021840201300c308030830172880e80402a014018170041f5340080040e41a00100201c000000020000105d : ℕ) >>> (11*j)) % 2048))) else (if k<41 then (if k<39 then (if k<38 then ((0xa2bf0040080070000000db0000070040020710030200d200900500600319d00200200000700200a0e353307880c00005d00382800501a00100200400501f00b0650230001a80030090802c200500500100703c00700205802e02e0160d570e : ℕ) >>> (12*j)) % 4096 else ((0x20e51f0000040028683db0120000060140060f52700190fe26f00901600001400200b1d70011ef00000300e0020002de0290160a901900748d00500000200000500100016800000000136f00203b00e00362900200000803a10300000200e0a2 : ℕ) >>> (12*j)) % 4096) else (if k<40 then ((0x1e05c0102d6380040800100a4640700200c0140b8211f601000856036030008010280100000703e014070010040b00200b00800400cef13607018f4c0066943180103e018000039800144500c000004020970510bc0377c : ℕ) >>> (11*j)) % 2048 else ((0x200e00100387f00c00102b0a60810083d10006c719700305410500800500200100b01002200800215a0b174f34200000800102402208f0024220010000045ba30944e00500900d0600040d500910900b45900000401658c0030480110290f0 : ℕ) >>> (12*j)) % 4096)) else (if k<43 then (if k<42 then ((0x20680700005200400800000008070260140323780200e0140500e00400802fde03e0200589d1c401c0f0f62a400c0625501c04ead00b002003df8030001e409000de2004012a498ffc400b0c1da09c013e90340040200a : ℕ) >>> (11*j)) % 2048 else ((0x1d00053c139674008000020020040008502e0b800447adc000016ea0142481a0050019c80080d010010f9803fd80400206d00e00c0500000394c3d80201000c0700c02401001000028000b29ab01c06c0186500c17800010 : ℕ) >>> (11*j)) % 2048) else (if k<44 then ((0x102098008002b60e00180311401002c6502801c0406a00a008020010040b400003002004060010080800080001a00a1b800004013d2801040040030010000040180104a3bc0404603c0044000000c0300186602001000802 : ℕ) >>> (11*j)) % 2048 else ((0x201d00500204f01435600000313402800305c1a600621c4be00200233884900c00500313e09c11e00100100300010405b00e00b0010170eb00600e01900000000902d00500e00100700404f0000020470000010e329102c8787e501d7f7001 : ℕ) >>> (12*j)) % 4096)))) else (if k<52 then (if k<48 then (if k<46 then ((0x4ab00412201c0180100205c0600400c188020760026195600a03e044040011aa010f900008c00a6ecf101e0080200e0400008a8060140040500b004046eb9ca00a00032801072054050040041cc2000900201443009 : ℕ) >>> (11*j)) % 2048 else (if k<47 then ((0x1c01004ad00a220480300402046d900000004000c80000c010200308801020000003a018060101e003c50117f0145600948bfc000081700c0b0000300042df84d03ed304f1200401008010280600800 : ℕ) >>> (10*j)) % 1024 else ((0x400200200143f00204f00000300000702400200000400137a0040300100022680010010171170005f202330500000100900007013000001100600000200501300057300f00000080a00217d0bf00200800800e021000006005010004005009 : ℕ) >>> (12*j)) % 4096)) else (if k<50 then (if k<49 then ((0x80447d80400401418895b400000241f0020140a787000008040040040003201221604c0001e00002c0280502601c0006505c02a2bc040167f80080f00a034088c600a0780000000a0080000104c0c0008117580000000b : ℕ) >>> (11*j)) % 2048 else ((0x80355f503900000b8720012d100612601d0022290220060050190000c70100005ed00000000301000000200300000500200200f00176e00100600200100400300000600700601639b0005b600969a0640040030320100b401a000000001007 : ℕ) >>> (12*j)) % 4096) else (if k<51 then ((0xe13ff3039000000000930320bc5700004c0801480302800497f9a006000016cb01c0200600300a260040000163a400ddc006498000df036070008060040040280400a15c128d70100683afbb0240681980f00601400885 : ℕ) >>> (11*j)) % 2048 else ((0xbd6001a4004a71a7c008000038281480000000c0180b00402ce200098d2a0068010a4e90000020720180000500402c008b6000007c800100400c0a09c00200c0280f03a026529d60000200000a006fa80007d00e0301300b : ℕ) >>> (11*j)) % 2048))) else (if k<56 then (if k<54 then (if k<53 then ((0x83e3c0081c01000420081436014018030040000007612c0581b0050181740301500003000fa32c00000481602a2640280fda600807800012000028581e0000008000060580000600c0140e0150002f40c80200015c0008e : ℕ) >>> (11*j)) % 2048 else ((0x3c00620900171900000a02d02100101b0040370000010030030020030040030040010005ab00012c00d00081e1d904d00237800101d00308a0002b207200129d0000020040010011c900005b05306106400700885900751c71a009008011005 : ℕ) >>> (12*j)) % 4096) else (if k<55 then ((0x6000c8038015062c001170048ad407857010008b78e12c40c80800716a3b800de3afc0080101c000083668010020380000003c77434003a6cef6de015036026260e500e0080006403403c000da00012005812eda00401022 : ℕ) >>> (11*j)) % 2048 else ((0x10f80a700006b02b00a00000201001b00300200d59e00300100200200c00400f02a00285d00200000002600200600500000500804700800474000401500a0010022c000304300001004f00300300a2b200700206b00000401a012062005003 : ℕ) >>> (12*j)) % 4096)) else (if k<58 then (if k<57 then ((0x10000020010040b400900e00b0000410130003dc02584600000052b00215f00503100000047711600301004d00100400800c1e53f033100d00100000a00400500100d0895a50070bc01100061201588a00500b0260093da02900800100500a : ℕ) >>> (12*j)) % 4096 else ((0xa0084d485101e06c9c8030000001370101e0640a04e00362001053003e440f80500003cc63fe002054008460060580100200a00495837304021aa80200c1240080301226c028010013c80188100017401d8700427805c89 : ℕ) >>> (11*j)) % 2048) else (if k<59 then ((0x4616100e00900017c00100602500301604500400100400300400300001234700501f00100000105900a09e0092350c70001370050250a700603d00403d01502700000f00000400c00000200b03002e00301d2ac003002001007820001038470 : ℕ) >>> (12*j)) % 4096 else ((0x6f20390f536d06800200200601707200703a0d000203c00e00782300506903a0050150d30064f61ac0130013a905a12c00200400200100100600400f7fc7b701034300400401814701501700051700700500000078405500000305f00b0011bd : ℕ) >>> (12*j)) % 4096)))))) else (if k<90 then (if k<75 then (if k<67 then (if k<63 then (if k<61 then ((0x400d00700a0051ee00e00010900000000b08800200c65083609000157100300901600300205e0110020046dd0036f901800000f0120040010220a200100100500302601903600800513101b43200400800400f00d2b600600203500a001006 : ℕ) >>> (12*j)) % 4096 else (if k<62 then ((0x70051ad00271e00300203400f00400001c0020000190eb3910011f85c36b601208721402f00600400600100201001100103100807a00801202200c2530c50011920bf80000000606d03a00007300201678800100100e01700d00a028002008 : ℕ) >>> (12*j)) % 4096 else ((0xd60105005800011070f80020200050000167eb67b00204c01000888e0021d10020110c700605302f0020002616ba05800432000f00405b01200100001208300200a00100101100a0e300e2640230033590a325900e20a02e001000004331001 : ℕ) >>> (12*j)) % 4096)) else (if k<65 then (if k<64 then ((0x200004b00300700150200e00213300111f00100901645003c46e0050140010020000531f705005b0020093630000ee00700700085e0d20020030080000000f401417713c00059200600e01302201300e00102710b00553900100200a003119 : ℕ) >>> (12*j)) % 4096 else ((0x402500c0010412c700a00101e0830000084110240091b400200000104d0190000000080003d60000001a000000002d14705505309b03d00188500300e3cf0034820020000020f300101148100310a00402100500c04a00002700300000467c : ℕ) >>> (12*j)) % 4096) else (if k<66 then ((0x3ee74a5db1b8004008030200301f1e5000014000a10040000a00a17004c7a8050000000309102e2740801300e00c420100040101380600206c7e8029faf7c1f006006094aa8020040248c8f300e0680e80b0011d400012 : ℕ) >>> (11*j)) % 2048 else ((0x1e00200529202400100200d00200103e07f70900200429200000184a0020070130010020022c800100200200901000903201c0030020220000010b702600f0014b80750020010001730000181025aa00804500202f00100200300c001149000 : ℕ) >>> (12*j)) % 4096))) else (if k<71 then (if k<69 then (if k<68 then ((0x4780683700209c0000400600c0100101a0100200d3e5d8820811b9c0440080902e008060020480080500c00a00c1485ab6604c000030140680011b02200d810000080c86b0010041d0010150100182c0009da01c02239 : ℕ) >>> (11*j)) % 2048 else ((0x400586c08804101b23200063a00000000200532500000001800100051d0000090065d40030060032e90273af00c23109065e00400000101001000d00700f0d33770010271de00f0020001fa01a00100f00409501400680e005001016000795 : ℕ) >>> (12*j)) % 4096) else (if k<70 then ((0x1ba010408090000a40400800a02c489fd010010000005ac0001000100a19845800002000f80000025b4050200000040009b000004018310142b8040010035283f00001daf8590dd2100080736c00a0500100604604810008 : ℕ) >>> (11*j)) % 2048 else ((0xd600c1b81b6825c802050001d2a070120067176e00402a0041180b000838018010000000051b5b447c0480000a0140002b27e0880380808600802d9b00e13c09802a5400002006006000fd80bd92110018cb02c0dc01498 : ℕ) >>> (11*j)) % 2048)) else (if k<73 then (if k<72 then ((0x14f06100100001000900404c0130ba0055d00000020130055620d10000340002ff0002e400200a01a0042e40002d10010020080070018420060030a400100f0020020030030d80003fa4d700000000438000a00358400000800503555e000009 : ℕ) >>> (12*j)) % 4096 else ((0x13a00000801024014000480060e42e80100000011006b162740280700800004002b5800000842030018070036c8000060010000000029cc820080200013904400800002e9c0000900600400007c1200003805fb99d80004a : ℕ) >>> (11*j)) % 2048) else (if k<74 then ((0x100e0d200388d00123a03d00400238b4d30014a00116510181cc00100e00100b04200202e07500000100100100030100100200400a0020200078050000e900007100300759302303c00200300000000300000000c06614f22701a7716497f6 : ℕ) >>> (12*j)) % 4096 else ((0x2e00c978000040080d81f00801c03887016d50008550040040980c0220000200300600c00d7c5ec02c018040080f80080025400c0182c01e0087f0050320040700300a000001570040247500500200c0000300a00003811 : ℕ) >>> (11*j)) % 2048)))) else (if k<82 then (if k<78 then (if k<76 then ((0x80060e80b00000800835cce0240180859e054000b608575400f2a010005138003bc01c068010001180000000000402011010008040270040340881900800fd5806098017c00780620001280e01e00c04017110000c0002 : ℕ) >>> (11*j)) % 2048 else (if k<77 then ((0x5400384500335700300a0060200022674df16604300c00300200b0010dd00f0065b800003300200211500300612d01900021601400125e0610c200057d00000400700083100605500a2c40004b300000062d00100201b3110290281e40d5 : ℕ) >>> (12*j)) % 4096 else ((0xc40241282905a004000000160714580b00e034020020044b80355d0020d4160010068cc2e00300c0880480200a00000001000f4c1600400b3e80184c004030018001b6bed22803014005a88370080080000500e04009803 : ℕ) >>> (11*j)) % 2048)) else (if k<80 then (if k<79 then ((0x4bc00000204500400405900b65f02f04c00700200912b00200e04400200400604883a4c100000100000502f00900437500e00102400100026200401101c00b0040040122dd8880530010260f100a00f24117503400100000300f003004028400 : ℕ) >>> (12*j)) % 4096 else ((0x1200800a01900100100200624700000301200600100200000200702b0020fa00123b0cc6e518300000179609000101300800500d00900000907802300d01606400201b0bc0020011d800200d00285700d05a0060c030d012002000002010002 : ℕ) >>> (12*j)) % 4096) else (if k<81 then ((0x1d01300d00000700b00500501100f4af00200203802d3fb0020000471cb0010000001f105a0017f00002020022f300400301100118c4420180020037b000f00002100100000000d32900100933e00a80203500109701400174e003055729002 : ℕ) >>> (12*j)) % 4096 else ((0x20640116825c01c168000020500100200400c0073d0061e01c80f72601c00800000b640280001a09c000000060100b8000040043d0050000000b8240020000100013801006001000000020181bef900000500600401004 : ℕ) >>> (11*j)) % 2048))) else (if k<86 then (if k<84 then (if k<83 then ((0x100a801827012044005510040c402839001dcc17142d800080401f0000080085202200002000000010008020020000183903801c010000ce0bc0a8080320100000001a5fc01086000048018050000240501a008bc4fdf9e : ℕ) >>> (11*j)) % 2048 else ((0x8803b00c6360552180040020040ff0060010000080020c800000600300500300500112f00e0c000000000046d0000004a70050031ec0022ae02103e0091a30081e300e6de00063380d27340c1c37d01010160822fd0000000210050035f1000 : ℕ) >>> (12*j)) % 4096) else (if k<85 then ((0x10270065f87450030132700000043d90244fd02c00d03200643000000000000100317c71d0030a50040140000000050c20000020010050050000000f70020060052e100400100000405900501700701a0010008144ad000000034001002002 : ℕ) >>> (12*j)) % 4096 else ((0xb05d0110ec01c00418f00306900800001700100300002501400400000805700003a3a600304b01200386700c15e00f00112e00031300000400004d84e0320214a60000030018840160080050330003bc00186a00101400a05b7c4008013001 : ℕ) >>> (12*j)) % 4096)) else (if k<88 then (if k<87 then ((0x203200700100c1e0010160080053a9e30120023b004584004028010040080600b0200033d0f100000c0112107e01802386008004008015301000d00500601c006efcb00130087601c000018530020140580300c02c7f015 : ℕ) >>> (11*j)) % 2048 else ((0x47100100001500c00345314300600200f00421f01600100901100700000000100100901103c00605823632100101a00000300912903900c00581702f09200600500200100102d7c50001a900400200501d04401a00f0d51d00010f22dc281001 : ℕ) >>> (12*j)) % 4096) else (if k<89 then ((0x300300257800300100201300c00700000300802900e2e93be02600704300200700203801608c01400100c83000005200000500118a00200400000802b1ae00105100101500300000067301b00750f01300303b0040000000040050050254ab : ℕ) >>> (12*j)) % 4096 else ((0x29e014040010020a40283122a2a0010e10920bfd6027004084008090020082580924001c0300c000004728040040ec0280600004c0080454c0640103800a0040f84d0c20140780400211d1783328e0000000301202000001 : ℕ) >>> (11*j)) % 2048))))) else (if k<105 then (if k<97 then (if k<93 then (if k<91 then ((0x561a00200712c4b100300900d01d01f49301500500200000c0000020030040004fb03a00100087a01c00500300056400002b0041090020af05012c0000010190030170000051c70070030b700200804d78500600100801b01c00a001006 : ℕ) >>> (12*j)) % 4096 else (if k<92 then ((0x12c0103a8020160000880d00806402803006004128f501e1280000e2a802c000a34480081b80f006004008030340c0092110160240000a04a000020260160e36a8040da00002803002001708050140191501600f81c01318 : ℕ) >>> (11*j)) % 2048 else ((0x3400002836000550020170040402b92a000004c780300e10c0402fbda014850a50100003080203c194008040920780e80d00611c0180403c0044500207e8d855d1a36601000814006014060030120700880200603c21843 : ℕ) >>> (11*j)) % 2048)) else (if k<95 then (if k<94 then ((0x20000030073d200113200102700100c02d00016a01d08700000387e00505700000300100000300300108d00400067000200903b0140048747cd00026500000605b00c00f0790000ce37d00200100300069300000200a00000d6b405451e7fd : ℕ) >>> (12*j)) % 4096 else ((0x12400001802007ce4068070d81105d8c70d20d412fc00020040f8041ea0040286a00600545001f1b0042600200205c05009000478d009a0d805c2802c07a008014de05e0140001e0020001381c0020040001800400235017 : ℕ) >>> (11*j)) % 2048) else (if k<96 then ((0x3008c000020260180200301aaa40080a000010018050de0f6660030001280d06305608c00005020000003cc01001c0100a06c0081c8020100143a01c00a0100181100009403802000005ec9395d5ef00b03d000032d1806 : ℕ) >>> (11*j)) % 2048 else ((0x7202c3e8e901c00001804134010000000140381377201e020008060400000281201683f202480000105c9dc03600000005002008018020280e85e8704bc0100181000800227805124000060040060000082f02407c02804 : ℕ) >>> (11*j)) % 2048))) else (if k<101 then (if k<99 then (if k<98 then ((0x1b0000034d832700005b0935d900301308000800000106905700100100200200009200000100b0000090010040010080014d000303714b00000100400600301800485500200000e00100300251600000d09a00000000081062b002179000000 : ℕ) >>> (12*j)) % 4096 else ((0x100a29900000d00101f00500001513700200600477401727958d00401000700001209208702600000901501a16c7b20031f53dc88101600a0410453d200000000600300431a0240ba04a00c42c00100600404600000030b0711b0005001 : ℕ) >>> (12*j)) % 4096) else (if k<100 then ((0x63440d0000120012c00c00600003806008038009e100151020857001414038010000008d0200080180c00300087400044b900219a80201000802813000008158010160340100001c0077480003801420012b140001f80c : ℕ) >>> (11*j)) % 2048 else ((0x1400800220002188217b0061db806000007b6000014a081780e5ac0040000cc22004000040041242b04e000000026b7c3600400001fa804400800ece0040080600a4c80000410200c0003900e4100180100c00409802 : ℕ) >>> (11*j)) % 2048)) else (if k<103 then (if k<102 then ((0x2f28c322460020140eb5a05802c000030160d7bcf250880000002a00008001000004038040010dc0100500000a03c118060085900003eebe03c010050000040080700015c0200303a010098070003a06a02105a02001802 : ℕ) >>> (11*j)) % 2048 else ((0x10020020020330000150e400c01001600158e01b00100000e0030060003a382408000100100400003200a03709300400400200000000200128800200081c01800300000203b00000d00546940801000b00025a00078b008005000004002503 : ℕ) >>> (12*j)) % 4096) else (if k<104 then ((0x2202c8825d832400600400903c03100402100600100c00201f0020030d107d00200200300400467f2a900901c0350000ef0300042ba00724401e00101d00114c02802300302447e02875400b001000002001003000026001000016619002 : ℕ) >>> (12*j)) % 4096 else ((0x2601416900000002200003600201041672f09103d11900000100800001a00100800004104500400e0013c40000583ae03d87004e00d0003f708401800200200200100261f10700400900100600202000200300100e00201501f01e004000001 : ℕ) >>> (12*j)) % 4096)))) else (if k<112 then (if k<108 then (if k<106 then ((0x101780300200e0141c96100a0878200117602000813010c10300320020300400800000000001004050058000060067a043002000010ec02401401000e642440500202c00003045000054008900000b4270195d674c00001 : ℕ) >>> (11*j)) % 2048 else (if k<107 then ((0x4db0310052e606500234600200000400916b03516c00900700502400400a00000256f0215550020020133b700c00505b00000502600301a09f84800245e0010010390040e04800100010030010000070d40173e800e00001b52900837b002 : ℕ) >>> (12*j)) % 4096 else ((0x6e60081980513e014000440b40000081b5f69380f3e601e0a8000020040280200300000011803010060470820180140228c09c0760000c24005c0000000400801a0700a0041d819002024058010080180000a02e00001806 : ℕ) >>> (11*j)) % 2048)) else (if k<110 then (if k<109 then ((0xdc0037f00402c000030000062e80b00a500014150043a405001be000000010cde01ef30050180100080100c470920720124514f01312c2089800801fbec0180602c0041d81400002c0800a01e0006c8000280300b802 : ℕ) >>> (11*j)) % 2048 else ((0xc00500500900300d01303e00000200307e00501100500300733c02108301d00603d80b00000800400e04814a00000700100467e67801201d00700102b03100431900300600006900072b00908d00400000c83e0ac00a0001ea00c016001000 : ℕ) >>> (12*j)) % 4096) else (if k<111 then ((0xc0500400694802001f1407cb182c0241f826807149da4d30130c20000187801e00801038059b14002510003901500e00e0000100000404c0105c00201c6280200005804008003d6800715017abc0680908624407009 : ℕ) >>> (11*j)) % 2048 else ((0x300100000100402f00303d00100001053000a0070330000000001a400901600201e00372800000200100000001b01c00d86600027600300200300400404402900d00000104c00200e00002602800000113a0010190050050020d386e041010 : ℕ) >>> (12*j)) % 4096))) else (if k<116 then (if k<114 then (if k<113 then ((0x400403200100900000000125800601e76301a00300200001d0170000680000010034b607200301d00000000200300600507b03300051500503588000300001100186f1ea00059500000000600700000300000000013d00200200302505c001 : ℕ) >>> (12*j)) % 4096 else ((0x20008078dc0a7a440180500000002800068004010011e4000000010060380380100000b7b0020120000700000600404022dbe13c000090060180100795825011000b6ee381181a02e00c0902f00001400800000000da041 : ℕ) >>> (11*j)) % 2048) else (if k<115 then ((0x20c900001100000c00700100000200000604e00b00609000c0010110da0040060030090040700020080146f70013c70205f400001e00017b0000030120036a304700500005f00300000a0008380020000234b401434a0000000010020004aa : ℕ) >>> (12*j)) % 4096 else ((0x10c00200b00124300a00500700a1eb00a0890e100f0010300060035f600100300100558201300126f01e84700405c35e00300000a10d00300200200200000f01c00000e00500e00e07e00400000000400e00a0000010000000bc0010050021f2 : ℕ) >>> (12*j)) % 4096)) else (if k<118 then (if k<117 then ((0x5c40051300001800c9201d0100bc070011520041703300400002000038000000770060000080000275094811dea091082b610c22f2d00194a0941a0023380080a8030040141a80600c0380a81c01403c0e80901c00414d50 : ℕ) >>> (11*j)) % 2048 else ((0x7e074059cc05400403a7a0d20170e033000004000030000094b80500002632f4900000000003177b0c068041f00002a00f02695c010060062140a0050000014a808002008bd00300e0043184d0240b81180900e01802004 : ℕ) >>> (11*j)) % 2048) else (if k<119 then ((0xe0093000a06e00c010bf00a01c0581a014008031a6000008291560020581983300201ece80700a03801801005ac19c81701e7680100124606c000580000243080500e00c02802002f9c1480500c16c0180c0295300182b : ℕ) >>> (11*j)) % 2048 else ((0x283b01201966d0051150020020000030050040000000080162d433f0010040010002d100700500202e00301900200200107000e01c0000010010d70030005ea00228e00601527b35f00b0060040b800100220c00202201b00a1700d103a020 : ℕ) >>> (12*j)) % 4096))))))) else (if k<180 then (if k<150 then (if k<135 then (if k<127 then (if k<123 then (if k<121 then ((0x7d60300583c41416acb0020440080280904000461e5b0020302e94d01a0141342c0420348f80489e01c2400001385a708100234f4038fe0020200d00d11000d9180006b1a00d8060260100800a18a0040200301cd840d802 : ℕ) >>> (11*j)) % 2048 else (if k<122 then ((0x150210b201403400300a0d901328b01682103600100001500300401400000d00c00000902305101341e40600009205e01203503200200600100401900d01528400104501a02c00000005400000200c0055cc7ed001239012000007005001203 : ℕ) >>> (12*j)) % 4096 else ((0x5a004041ce16207400f6b0120140a81c0793a80500100002801803ab203000bac0080041c8090020007382400e9740005ac4b64400800032004008030447fc024f8006090058036cb2c80034d006002a71be0000dbcc812 : ℕ) >>> (11*j)) % 2048)) else (if k<125 then (if k<124 then ((0x2038000021bc06c0180502a00007c230038c0000010182b412810001ef81b000006fd96c000948000a8a54008004530110191200fc620045580b097000010018060010840006b00c0100000604200c0180b0000240a004 : ℕ) >>> (11*j)) % 2048 else ((0x304d0010a60a000500900100100200414303700a68f00205300d0090200290bf00444a00401e11c00500200100e00a01500000302c00500101300300100100b01788f0010030090020000040025656ab5a7001000016002003001001004001 : ℕ) >>> (12*j)) % 4096) else (if k<126 then ((0x400600000409552500501700002a00109e0080020b800088c0020012b501a0110020037af81801d00301604702500000a0100026e700303926a0000140000ab00000303300313e00209f00000100400205800802e00102b01800c044005002 : ℕ) >>> (12*j)) % 4096 else ((0x40e68340120000343c801007de0041460020080180000a06c00003040066ef00504e31409002c62000000000c0050007d901088400003002034000010120bc0080f000000008340380500001600200c1400e01000463afa : ℕ) >>> (11*j)) % 2048))) else (if k<131 then (if k<129 then (if k<128 then ((0x4910020043a500832a03007902400332600501000600710165500a2dc0016750014fe0090057ef04e00201305200300000066354687303f0070010000012cd00c48a0c200400000007a00700500000f06b1f90060000600016ca39e02541c014 : ℕ) >>> (12*j)) % 4096 else ((0x600a00504500300000200206f00337800200475200700000183200000f0000090187b500100b0000070002ad4cd0220000031c213001b09e03c00501301200001b00533901508700000101101f4da02a2e10064202bc001013270002012015 : ℕ) >>> (12*j)) % 4096) else (if k<130 then ((0x20000001eb00c00400800149b0041d70180010050000850010010000030120030190260330050016a17030072500097bd83500000000c31b03200604332500008109405f02b00000f03400000a01f00100000200300001d12e00000245b000 : ℕ) >>> (12*j)) % 4096 else ((0x40305c0110140740380b00602c0080000c0153b81e00400027bcb0060180000103fb800c0050020059480a003a740184801c0ac3b8645a60000000400000c000030017f4000072780e805000003c9c0500400400c047e8 : ℕ) >>> (11*j)) % 2048)) else (if k<133 then (if k<132 then ((0x7c10020d000281f00203400b00148c0005dd0004143b803200e0013f400000704500718c03f39c3990050020280180065d229400d0340560050060000090030010e92e60060f70623e000501101100a00300300201b00a0050040060e6000 : ℕ) >>> (12*j)) % 4096 else ((0x4a01e0300180010b601466e00500200400000100200100300000600031100300200400c04400a23d0787a200000000132800800087b00800b0010000100020040020000023a800000303a0d200e00500700000800701500a00200000a01e000 : ℕ) >>> (12*j)) % 4096) else (if k<134 then ((0x17f80e600200507300276801100300300900f00c00200400302105000700c00100101d0002b413300402002a00002c00202500082e06401700d00200e0020010230000240000005ee30d00449a00c04d00d48404b00500400008f07900a01c : ℕ) >>> (12*j)) % 4096 else ((0x49d26d00202301400100200703600b00f0920030a600100500a00100500800800e2ce4f700282d00304000100a00200b00a4260103850450d800107f00100059800a00100002800000c2b300304900000200111000200302e00702b1180940d6 : ℕ) >>> (12*j)) % 4096)))) else (if k<142 then (if k<138 then (if k<136 then ((0x6c00402000012034000040200005680201029001006000008000170022d803002000008010000200100200800a1d90a822002365f78000121580000bea01a01f0010000046a80403403957802000c382b00900861c00000 : ℕ) >>> (11*j)) % 2048 else (if k<137 then ((0x280a00020020010010f300d06800300101f00600001100002c09c00300300201d2163c100702700c89004100200d0530000003f80000000051fe00203c01100001e0070040036ac00100700600200001e0300250020770000116486a739f006 : ℕ) >>> (12*j)) % 4096 else ((0x3600000801500800000103e00500100117336700100100200704200000100003500200b0010015cb52f00000300d0060110a200900200400001800100800046400277a0010270020450b200400400200d83700200b013103003013005586001 : ℕ) >>> (12*j)) % 4096)) else (if k<140 then (if k<139 then ((0xc058010001000b4028050015042301601800c040500066a80400301a000328270002d008827a329bf1301411c005c680000014410dd10e207019007aa80000a00000431c0080808800c008030000800100218a0020982c : ℕ) >>> (11*j)) % 2048 else ((0x3400c02000006008017c800d6edc08070000a40080502c0080284500042c000010067ac0e800544d480183d050e48018470146380a001000008000219224c0000000000000b02b39e00887cfc00e02c01803002004e5003 : ℕ) >>> (11*j)) % 2048) else (if k<141 then ((0x1006c0200327e7741282f06e040007f301400c000c501f8d40003e2d40e402d5304c0042c80400002c000190080680200a0060080083a0013500002f00201c0001b044014010e80020003b801001a28050d701003c0907c : ℕ) >>> (11*j)) % 2048 else ((0x60006e600281100015000200003441800000a48d0ee00200e00006d0000020c44c500e04009d00000400600002400101f03300000000000000300300203700000f00007500200001000601000100007300006200400100d28602c000017000 : ℕ) >>> (12*j)) % 4096))) else (if k<146 then (if k<144 then (if k<143 then ((0xa0b14780c0140040a818001ba04d0060542e39d00201000c78000002d8048812794004011f401a3680300100a0590a8450100c80001b00e080048030562301b0086e00140180001e0140b0010187800a8040000d001000 : ℕ) >>> (11*j)) % 2048 else ((0x40001083e00c03056003000014070020374dc000f90020351680400a00805000f860e80180800e3ac100ae04000007002019c141d9fa008000808020043d404805b680180f8010001238300000e0000a0820061400d04f : ℕ) >>> (11*j)) % 2048) else (if k<145 then ((0x8a034b08030080000181c006038008020040140100200a044007c90080940000e0020282e8010f20040400000805c0300a7dc0000063bba600d5400300c014cf0df00a008193c90000c40600100004c0380000404400800 : ℕ) >>> (11*j)) % 2048 else ((0x100000000b00000000101203842b00100000201301d00000323e00000903100000901100400600b0016c800500200102e02100900582506300100201443501200100501b0006240012e663d00000530302b00200100932c0100380030012a0 : ℕ) >>> (12*j)) % 4096)) else (if k<148 then (if k<147 then ((0xd00400c66900d00005b00204400000300055f0010100031c803700000100000001c87d00204a8500010260000070bf0c35c900606200100000800072600039800d0000000180010010030495fe84d01300100315700200202b009417424001 : ℕ) >>> (12*j)) % 4096 else ((0x2014044960000b0d900b01858c0380a00801c071f3016000048210071ec010110041140000a3044a400044044000058030000128601014c8fd4d80e000000fe01300c0006d806fac0082301f0020dcad0080060083600a : ℕ) >>> (11*j)) % 2048) else (if k<149 then ((0x6a900f04400300026c01c0b900300303e00802a00203200407a00100001d7610190350020662ed0020403360020010057ff00100a00c85b00177d00000600200100101300200552300b00500700400500000100a00104300200100012d00000e : ℕ) >>> (12*j)) % 4096 else ((0xcb200800f97002004028060173ac0c01900000c0480f000038138440080000109300801c5500100601800c3d200174078001080065e81400d48400801201840010120000100d804018018016f300402208006055104004a9 : ℕ) >>> (11*j)) % 2048))))) else (if k<165 then (if k<157 then (if k<153 then (if k<151 then ((0x1256f01700b0060210036b300400200700200100700500054f02000100600201a00f00500672202303f01b00100000600301501300302600200000900207300500d0070005ef5cd00500001782b02500300004100200000c0026a0000081004 : ℕ) >>> (12*j)) % 4096 else (if k<152 then ((0x160001000000208ccc8151b600c06001001434678030020e80707f089f9c0000205e0000085501600002803000014000330040380080003a00c0180d03405c0081c02200b0400d0d420c00802092ae40100605c0184d800 : ℕ) >>> (11*j)) % 2048 else ((0x440303f0090246ec0080600a7480028725802c0300000803c0200a2400bc0a08e020bdc0083600a64000800004a000c03600e01ca48011d6008038030140000200200c0000480000601400800006008f16bb0020500c017 : ℕ) >>> (11*j)) % 2048)) else (if k<155 then (if k<154 then ((0x2496c0400700200c0a87e09c0000e80000400c0000029c000000820100034000100221c5c00000205c0101215e006730589381c80100a04000c140010000040881200a014081fe0099580090600c0040382200d6418a036 : ℕ) >>> (11*j)) % 2048 else ((0xc01e00000302503459f00000000000002759900802b00200200117e00742700001900401201004d00207054d00000c0000027f500803a00300100000a01600200109d04c00301700000802c89100403200300401000b00400118603419c00c : ℕ) >>> (12*j)) % 4096) else (if k<156 then ((0x1600000300500e0455c000202303386b3c85b500403201204203535b02b7ca3de0d10000000020040130010054c800200300200419f4730200014f30030210000260010020026fc00100100f54303500106500200101300200001e018012113 : ℕ) >>> (12*j)) % 4096 else ((0x2e0017e8020060140783403400400439288008002a7a7c0640000200400bd030a00e0040453f000058cb2f0084034010000004810281001a0180b0020320180229000b198000000060540080101a00c0080100000400804 : ℕ) >>> (11*j)) % 2048))) else (if k<161 then (if k<159 then (if k<158 then ((0x100000000000005600086300002700600000300300922d00001500100500200000200200223600300001300000700100b0030010020041ad01c00000101200302401f02800769500000300005501700600100000427e00b3c600900c01a018 : ℕ) >>> (12*j)) % 4096 else ((0x3aa0000074f003801000200500105902d0e100d00085263705f05500701e0fc05300100100228d00100f0030030320080031450130010b000001b0040140430030007b600400b666046002017004002000001010807008024000002000008000 : ℕ) >>> (12*j)) % 4096) else (if k<160 then ((0x1400c030080e20000000d023ea818edb12e00c0000a0001dc0180c000030220000520203c80200e6b40000200220c028db016008010160120a4d180b0000040086a0bc654040b6006004012ee7e69780100500801801866 : ℕ) >>> (11*j)) % 2048 else ((0x44605c0600041b9901100c00000402756000360ada7d00003c01c9f0000000407700d5580000a01003c0000100603c0e0350160080480500401802001004012898a96c40058f811eff6a40003d02416007000276008af000 : ℕ) >>> (11*j)) % 2048)) else (if k<163 then (if k<162 then ((0x201c0003400800000d3402c02c008460c00500000a01204c0f4e300207c7a02100cb040f0c43d403800004016055578000580001a8001b001c0382c0740022fae5022124030040080080000300c00c0000200400049606 : ℕ) >>> (11*j)) % 2048 else ((0x33200200201700400000700601b2ec00000103000000332d6b90bd0000110040000080060030020eb00200359702100b36b0020020da00500001107f00400901400200000000101b04100100b00a00984100000200c00000200000a0042bd458 : ℕ) >>> (12*j)) % 4096) else (if k<164 then ((0x19a2f001828004044a116200850802815300305f600d006bf98b96c372000019ac0059c40300102204c01022014024008b1eec348000020100100081301030c050ad0000d80180209e178000030b6008028080220049b330 : ℕ) >>> (11*j)) % 2048 else ((0x1ac08809fe8638230610040640280b00f4040ac850340040b800000000080220040040280eede8a00b0030051d00180401592c0100000e00400ab70180100f9a40280240400b0dc039020ff1fd6c00780201481814800 : ℕ) >>> (11*j)) % 2048)))) else (if k<172 then (if k<168 then (if k<166 then ((0x300000500038452e87700513100003903e00000003700600700900d5700000040041ce00157f00000200300145649e0ac66202e00300d3bb00c00000b00100d6fa00400c00345700300400908b00300000000400e000000003006013005007 : ℕ) >>> (12*j)) % 4096 else (if k<167 then ((0xe8e0117000005a4d82c00305c00002a9900a0a00201e00401402000004018018350ca00017840004000468020040047247c0022900c8020e40470f06800a0083d82b0063800180000800347188000078de7db00000402000 : ℕ) >>> (11*j)) % 2048 else ((0xe00701b05034f0010020034c30ab0103d403600000210100c01455701100000500000000022b00000400000900000200000300302c00e00001800509600202700900300000402c0720050d64630510010df00a833019003014000000010001 : ℕ) >>> (12*j)) % 4096)) else (if k<170 then (if k<169 then ((0xb0120610080070000005770030011b506c00503300700b0042490911850033820620021c403f00879888b00003801101506103d0040041a80003fc15800501816100053b0020050040000025480030a30600010014d500300d2ca3180050f3 : ℕ) >>> (12*j)) % 4096 else ((0x403c040b002006011801000ea417e5d003a340501e972018082efd040880dbe102600000802002004020270004000080100400800003034ae07880200016c0280a00200409f5f0020356b01b0020040203f000e8400806 : ℕ) >>> (11*j)) % 2048) else (if k<171 then ((0x300d00e00900273401842900002b61765203500e00000400a0480040170050240010151920000490020224400f81130040023ce0008044345e902f5b202b00300100186d36805d0028220da0010050de0050191180380ad00022c46700205c : ℕ) >>> (12*j)) % 4096 else ((0x4008020080fc3c8000240100280633000c0281d01c72c1b80000a0000e8000040400281d0040000455b10383da60070e602c50003002004010321ee00004f2d000088018b1a8e02a7680006f84c0000103e00000001 : ℕ) >>> (11*j)) % 2048))) else (if k<176 then (if k<174 then (if k<173 then ((0x15983dd00201f01902000400000002f2400012b40000006203d90020011f100600100002204a00400a00740a00900131c0480000010000040050050640030028610010211570790180003940010090015df0021be48f0b40004570090362f2 : ℕ) >>> (12*j)) % 4096 else ((0x800fb20190040040580200a03e1700000613800b5179400017803090018302a500a00803854014048d3e9e0080f804fb30100cc0f005e100245480a00603c0d002004004190000fc4a801018004019cb8180021e802068 : ℕ) >>> (11*j)) % 2048) else (if k<175 then ((0xb000278e0096e202d00d83c00056c00978929a54070f00100401005700500400001600000000282a06200c74800500002a06d00800200301034900105d0540050010000014e401c0020830a600504d00000200600101308b00d0050c4139003 : ℕ) >>> (12*j)) % 4096 else ((0x83f6b50273ff00600001509600201800101d02300a00f59400600f0051420153dc00100300a11700000035300100500639600000800300001a0097ae00074200a02500b27500700000600200000a6bf0094c90100080210060081050d3015030 : ℕ) >>> (12*j)) % 4096)) else (if k<178 then (if k<177 then ((0x100019600160200d84b00b0df00001e00100027261d00f0000020138867d50080001b000100062802300134f03100800101146c00000000323510102e0060130060080a004d2f40010050030020d100200507e00b002000008002005018 : ℕ) >>> (12*j)) % 4096 else ((0xcb1040040010048151726cc06060c6b202400902501a00a00002c01100200600000006102405c0000017cc00100014501b00e6340240b94c200200100e00a08501d00301414b02924f03900100a07302d0020057860000855f300107d014003 : ℕ) >>> (12*j)) % 4096) else (if k<179 then ((0x1986100102100c00000052004c22d316e0120080080c07a01c07fdf42ad140180200602001003004020168010460a00080103c0c40c02600b3440080001c1f81a80105a00002808000003a88060000040980c06801412000 : ℕ) >>> (11*j)) % 2048 else ((0x700300464d01003e0050010010010171a900101500001400100100000900247d07a7fe4550000894ee00300200300000104b00002401102500300100722500200000600c00300a00000000900101f000834032004059001002000005004 : ℕ) >>> (12*j)) % 4096)))))) else (if k<210 then (if k<195 then (if k<187 then (if k<183 then (if k<181 then ((0x100087500a0260a44d800d1813403805016070048010e8000018000180001180703a000018010440000381200b8cb6300201e0483600b0020940d0009d2080110000101140281001a0080380107c0040000500202c00806 : ℕ) >>> (11*j)) % 2048 else (if k<182 then ((0x180281329c0b40180001600003005018008548ff03e07400005042118008000018e00081e0109fc0080b0020000180800009c7b000058110018020321600480c05f10400807001560018001e603000ecf49c000c1805 : ℕ) >>> (11*j)) % 2048 else ((0x4060030150000043600a00c08403f66109dd40108400200019c5d0261d80800400c1ac0f00d00a0880280000c00c0600203a0046f145002008333fd0002f005800010034000030060080289103269c0100100e62c00002 : ℕ) >>> (11*j)) % 2048)) else (if k<185 then (if k<184 then ((0x20001d880800200000807004004008000000041b01d003be00a8010006ec000030560800300088c02a7c82f0000240073500e0000080f00200c05800014134b38012500879600005c04c1903a440041f200500406800846 : ℕ) >>> (11*j)) % 2048 else ((0x25ad0660000080020000397ce00700f1010040010010030a60016c202201700000067d00502200404a04d00500900175b35c00101a1b405001003c0d700501502c00100800201f00300400f00302637901765c887001007022169781000000 : ℕ) >>> (12*j)) % 4096) else (if k<186 then ((0x300147f00000c05603400052700000078c0008640b300105220007601900200b00300000308e07600d11e0070000000161d50000090000020000040008400011e700801100100700001303500103f0d90200630055bf009001808000039006 : ℕ) >>> (12*j)) % 4096 else ((0xe0f00700f0f3e840901300b0941a80107014ab901400001439001096000010009ce3f42980c0040580280e0185b803002004084030000200bdca89a00200402801010010008050007cc268ca0020078980700000801806 : ℕ) >>> (11*j)) % 2048))) else (if k<191 then (if k<189 then (if k<188 then ((0x80007e01501a0023007735e04000829001670040040063871e64f11e008aa0000040040b002fd40081409d00401403002009bc00081311c4181a00200003c06002cee040000006cc0626520f0024540181a00000007004 : ℕ) >>> (11*j)) % 2048 else ((0x6200180019800210b220071de02c0480005a00c00001b0608c075bd00200c0080b00601c0083c0540340404203d690128400a4000aa0050060000080501a2c400be203600c6c9a6092000010600031500000c0056e40605c : ℕ) >>> (11*j)) % 2048) else (if k<190 then ((0x37c00186500602c1c973100100300701813100100b1150000020030010002b700400510e7110080010010000000001f80730010c300000b01100b01a00400701300d03500300500167600000500277005e0000010030d500500e02a00000d008 : ℕ) >>> (12*j)) % 4096 else ((0x201004809010112ff83907219803805036010010021f406c000caf24118002e80ce004020050a20200d805004241c7a2e79201c0208902c0140501a01601a0900000000ba300578000c2b0190000000200002a00e28800 : ℕ) >>> (11*j)) % 2048)) else (if k<193 then (if k<192 then ((0x26340680800a0040648e0120180101abac028080011660f019804948004008030040280f00000400400890016000090021a805f858030004680180324c020008190160000080f000028060010060180400101602000881 : ℕ) >>> (11*j)) % 2048 else ((0x8040668154aa039937fa0178bc2c801004004000551b0000f7803008097420d9044040090190340040325000c004019411340080180800000c0000208400001002f3a0040000000e01c028050dc8f8096d600000000036 : ℕ) >>> (11*j)) % 2048) else (if k<194 then ((0x1840500100800100200d00000700102e0000016450040754727f20000178530017c600000c0000010070480070151f600001900505307700762e00700200307f00000943f00b416000001002001407009002058004000015004757000007 : ℕ) >>> (12*j)) % 4096 else ((0xd03f82601100100200605e01a00410000043800301300500a0c400a0140031af00000100e00400a0004cb00400201d00200600e00000700311400000800800100a0006680030050300030200070e139004c00b00679c05300700125c009004 : ℕ) >>> (12*j)) % 4096)))) else (if k<202 then (if k<198 then (if k<196 then ((0x2000010d900000c11815735c800000900201c00001001af00080905eb18000b6008000000189320041700b003310890070168ec0200000204c088030040040d0300155b4040024f8003e58070060108100b00000002805 : ℕ) >>> (11*j)) % 2048 else (if k<197 then ((0x760141980210000c00001cf20780280a00001c1a0030320400001a0000084c33c0060bc01900d060180575d00800a3f0010000040100a0040b9fa8010080e403b4b9fe08c00dc40137b0015e701cd4c438008c40c001007 : ℕ) >>> (11*j)) % 2048 else ((0x5890061e900620100500702100400000e76500100600056a00100100012548302200500100304f00c00152c00002518d0000020020030070002630ea00000300600402500f72300087900500100300900400702201800400000000200200100d : ℕ) >>> (12*j)) % 4096)) else (if k<200 then (if k<199 then ((0xa0040e00eac1c6c0200431892c0481b0020001e0000020000600003e00c8887101815c010020140000302806400c008190020000000200bd798b006004003ae0020180040300c00c2280980200001c0080803e00526002 : ℕ) >>> (11*j)) % 2048 else ((0x9e90e800700a0140000008e00400000fba00403dda0016f80100fe7c0204b000002000000020000007c06400005c01800ff6004000150080082b82303d42b4d80b007cd80080026a000000060021b00001c018000059cd : ℕ) >>> (11*j)) % 2048) else (if k<201 then ((0x20000580100a014045e10020140003a044006e780c07a00d55c5207004058c28668004b08140060280180a01c0180011701c0200d0020160940001101200187a5b0003340001d0aa09c008030060040001401e00819008 : ℕ) >>> (11*j)) % 2048 else ((0x10ab57000f3e004000040044640a8e800a044048030020000000d00000c1d000a1c0082b00d00600016800013ddc06856000000070500040001e00b002185ef80000c0100180000a0b80103801271c0380b00800e2c001 : ℕ) >>> (11*j)) % 2048))) else (if k<206 then (if k<204 then (if k<203 then ((0x4a28f694b00e1f8000030000580080001600c008048a60fc003d50a000c0089d092198010130200003000001e008008210f200c030020020042000600403401014000870018150300384003f11c0d00000a00200812006 : ℕ) >>> (11*j)) % 2048 else ((0x20040000500e03003028bee000001ba01201c9c8035dc000040201e52c0d600101601c0000300c000011c029d9a8028010080080300022e000000020120080300302a0040000400a04c0b2d20080002900e00600802a61 : ℕ) >>> (11*j)) % 2048) else (if k<205 then ((0xac2000000180042980081500c000038000000340880001401400003002018000420040554486b00400c0080280400ea2de600800801007001c49870000c2000000260161c00380002c2bc0000b00c0023c80200345001040 : ℕ) >>> (11*j)) % 2048 else ((0x820040683300009c6280900400c000030040000300000000b8000b00600c4680f7ca2180000d00401c0a806018171580000101b40101b000018078890160000180007e00b068010143300281f0095980082c19200014d85 : ℕ) >>> (11*j)) % 2048)) else (if k<208 then (if k<207 then ((0xfe00801801004000000398660040100200000c19801f280040000d01c5040180000c0100b80050c00c7b86401400005815064e280168702e31b620080000039e1b0005eb7a580500e0000300406c054010011e404001bb4 : ℕ) >>> (11*j)) % 2048 else ((0x40f0288020160002d80502824c01a19f3600002000e0400c0000705400c00ac300062c008000a20ac000000000000086f00003c0300000058c0000500a008690000000200100008600c3f0020160374580a05400011a18 : ℕ) >>> (11*j)) % 2048) else (if k<209 then ((0x625400200200200200356d0015f90040060020030000021bf10a0060010170030225fc0f700000c0030060250000041b700200a00100b0076b100387500000100200318e15d00232201682976000800800500000400901001800b001032002 : ℕ) >>> (12*j)) % 4096 else ((0x5c200500302300202900367400350700a0020040060b300700000500700000000480f0e818e00000857500701f00202d0030010000033f10065220010010110037e400100227000c03300000100600012b81348b0020010007c200148317001c : ℕ) >>> (12*j)) % 4096))))) else (if k<225 then (if k<217 then (if k<213 then (if k<211 then ((0x21b8c483320c018028350500300100102e0037700103600e8c00b0080000787600c0a81800100a00c358045aa014020050000140180500211400be347800001c4001c004000060060040100a0640c002dca0240100481b : ℕ) >>> (11*j)) % 2048 else (if k<212 then ((0x801502104300600000300002106800400801483964c00100800400c03d06f00301307101f0010020e20031ff00106800201b02900101300505d01f02c00b2160030000052db00064300615e00107c00000c11e01400614800400400f009001 : ℕ) >>> (12*j)) % 4096 else ((0x98018020300080000300400c06001051bff4cc24000014018090000140000583403c0981401200c1081201a0097c8040080280180300e000008040560040a00126d714008054960040280700e018000071020000601d : ℕ) >>> (11*j)) % 2048)) else (if k<215 then (if k<214 then ((0x2002a02211800000900501a00001900603c23824100000100f00000400600701600001300005400000301400362201b00200000082c00a00000600844902a0190c100901a00400203864e00000000006162c02b00158100106400101b615000 : ℕ) >>> (12*j)) % 4096 else ((0xe0010010060075500166e000010100140000000400200807016002000028428f400c00800001cdc0300209c554050030040480100304c0240100002c05c023f20100f4004f505fbac0082c008010008020760000180c : ℕ) >>> (11*j)) % 2048) else (if k<216 then ((0x100a7170020030060011ae00f85100034400d00800a00800b00400100000a2ac61400d00d6a81aa09300200a00000b7cf1250070be05b01406d00d05505700101501000f00100135602d00800b53505b1be00000971f00566001800e002 : ℕ) >>> (12*j)) % 4096 else ((0x16168012c5eb20007105ccca284048120475ac0e80200c04c0180e00a00404002fa203c01005022028000050140201d81d0820040088b059f84000070043c0200040621648881a00000005a160000045680e6a004806098 : ℕ) >>> (11*j)) % 2048))) else (if k<221 then (if k<219 then (if k<218 then ((0x5320050010027e002703254600400d3ad00006400201300100102800009b00121e0000000010020050063f900700100000400300a00400400d0050850010030030000951a00fc00700a00400702100201c84402900676a00200000000201f001 : ℕ) >>> (12*j)) % 4096 else ((0xc300200310301f15005800e380101000500c0040600700601400002d9c008008010080880500200c054030041680040f00100200c0081109408000000000000039b100c50173811000024038030001d80000400400c0081a : ℕ) >>> (11*j)) % 2048) else (if k<220 then ((0x1c0dc1782c044048078030020a00837e02bdf8008430a000c020030021c800001002848008330060100807e76a0058c000010000350000aa000020054d66800b0170020f8047d30020a09c0110140200180500000400005 : ℕ) >>> (11*j)) % 2048 else ((0x1a000010820240070580000e0003b00030e008006817640001e85805400efd800a96015fe007002118000010040ac000040080081102a3460200880a00a010058250023f4010fa01918800003058004b4809005e4c0b724 : ℕ) >>> (11*j)) % 2048)) else (if k<223 then (if k<222 then ((0x60000580106a00c0880288a008028b70066e20caae00c004008010200000000500a0244580392001d5c8010860180580b16c058110bf000024068040032e80581e00006c0680400a00c014f20afb6000000d0c1b802801 : ℕ) >>> (11*j)) % 2048 else ((0x2200849009006e30000000420e46d00f63c02c0605b00a0080000500500c0400900e3500383600817c008010240d80100374007c1dcd247a0140680009600c08003007bf80a800da20707601702e0000623700400400a6e : ℕ) >>> (11*j)) % 2048) else (if k<224 then ((0x2300500f80304d06511b00509300200100101000116400271611200401200a01400500200000400201a09100204603a63901c00400829e00800536a00000000400f00518c7e900000005f0650056040a84dc12f00e03308500e00b0010ac129 : ℕ) >>> (12*j)) % 4096 else ((0x4a100043800800a01e0161db0000020000048120410010040002aa05402e00503400268801c09904001a01e00300702902a0000d20031cb00d00700001110d02e01b7386e30000250020020887d86f47830b500b00b02f0001360bc00563f741 : ℕ) >>> (12*j)) % 4096)))) else (if k<233 then (if k<229 then (if k<227 then (if k<226 then ((0x1a40040083a01005c77805002008018010000a80080015c00c0080300c00c608080100580c8570ba0080000207201c00c3c00406c008256e12ee834bf02802800808000055a000800203c7880000400000a160000106a0a5 : ℕ) >>> (11*j)) % 2048 else ((0x3688020057860030700800e0110006b0020e402001874008010020dc0000280c044ed81e8010c818c00003d300003780a0040001481d00e064000dc01e1cc0e27700200400000002100010150042300857a0340440000c : ℕ) >>> (11*j)) % 2048) else (if k<228 then ((0x7c0000281d006004040026760080100001a0000481f000dda6c80c0004a0008770100180100800a0a8000024a60140780900002802803001b68020688860200080502e03400802032004d085300017c0e00300200c19809 : ℕ) >>> (11*j)) % 2048 else ((0x1c0000bf0058760016e100a00300904d00900201901a02a0010030150ba01d0000010020012c90040092730035790020050050057b84ec08700060500101d00700c00100600200211d00b01e0e810900c00000d00000100900101801200201b : ℕ) >>> (12*j)) % 4096)) else (if k<231 then (if k<230 then ((0x60002c36e01813c03f2e0a40100580a00400401002000028008010180080783401a00802000083410018030080181b00300614c0089300e018565e000e0040200905403d1100304007c0c80d0020001900200011000001 : ℕ) >>> (11*j)) % 2048 else ((0x1600101400108202300202100101e00100504802f16300c87c00200054d0074042d004900400003300823b02500100101f00285801d00101600000000100000600300e01f017005002017030020002001001001001020001004036827006055 : ℕ) >>> (12*j)) % 4096) else (if k<232 then ((0x300301500d70a0050080070350110e70160000010020710013b00270020ea01a00000102802403d00100003f00200600303100600a0510010080030060020190010d73ba00e02983d00133d27407e00600339e00503900500400207a19b015 : ℕ) >>> (12*j)) % 4096 else ((0x400c010004cc007a200201a0040400002800607cd61700180580500003c2037200600d3c80438a06c4e8040023842480009e0000419d00001c0403200a01400b8700336c0580200800c0080f022018040271c600000802 : ℕ) >>> (11*j)) % 2048))) else (if k<237 then (if k<235 then (if k<234 then ((0xca0a804805001d540007e0000041b804024014bc00503818c2106f00608c0b804001791ce94702a03c00000000000e9802757950000040020180300109d928620063fa5c4010010321c00200001805c06809d48008049ce : ℕ) >>> (11*j)) % 2048 else ((0x220040180c0040085b00304865805819002012a900941c018af9bb03a0a811829004000048170020136bea609c02813151526004918092c14b40a83a0020f407806db209c0100100000c6702200000800800e181040001f : ℕ) >>> (11*j)) % 2048) else (if k<236 then ((0x406c00900408100100500b06d00225600456900100100126d1900013cd02b01300902000500401b00303800932b2851e600000401101e00100600100500101200400535d00180900202100601a04b0970a50360100161cc00a01602701a025 : ℕ) >>> (12*j)) % 4096 else ((0x6e0784900400400c1406700200c00004001d600c801017c30020010300500180401606fd389d0020201a81f00200c1b002006000b6007000018028390020e4010000064580080f010008013a685a0040104a0060042340d : ℕ) >>> (11*j)) % 2048)) else (if k<239 then (if k<238 then ((0x3c1bc00a4202c0201000301801c0681100c0780200101b884008060a6018de07b0000080111f00000c018610170100101200413c0300500804002002005c500280003c0148780c0180141000000a01401afc0100001d802 : ℕ) >>> (11*j)) % 2048 else ((0x80000c0233857010a9000020100205001004000040600004013d70000705400014040041c00826030080380737d5e3e00f025371c80302403008021a0020140d1300201c0532801038010081936804 : ℕ) >>> (10*j)) % 1024) else (if k<240 then ((0xfb43415887f5b255625801390004f2005006061c480433400c01d31008000898160015d80002200400402f1806a019b8803c7c014008040e201c00006032000e080965c00800831010008020000420000002400e00c0b003 : ℕ) >>> (11*j)) % 2048 else ((0xc07a00000004600403902b00480600200700000200a0060010010934610000040190440001475b100200100206b00100c00500700100400100401800200400016f00318000301e00400700000100a : ℕ) >>> (12*j)) % 4096))))))))

private def factorAt (i : ℕ) : ℕ :=
  let k := i / 64
  let j := i % 64
  (if k<17 then (if k<8 then (if k<4 then (if k<2 then (if k<1 then ((0xa5cf6733799c9637198ac3e1b0780bede2ef74b95c6df69b1d8ac15fad566ad53a8d3a974aa2d12833f9c4da6b33994c2592993c9247218f47635178ac52250f8742e13088341600 : ℕ) >>> (9*j)) % 512 else ((0xb8eddb5ecfb16bdaceaba96a1a5693a3687a0e819de6b9a66597e5995e5192e418ee398ce2d88e1d82e097f5f77cdeb79ddf74dcf735c9705bb6ddb16bda568d996458d6157f5ed755bd675855d56d51 : ℕ) >>> (10*j)) % 1024) else (if k<3 then ((0x94727649c8b9031fe34c638bb15627c4988b10e1fc2d84f0960dc1981f02603bfd7f6fd5f8be57bef5de8bcb78eee5d9bad752e85cbb8f716dddb9b716dad7dadb596aad1d9eb3b66ecd595b2963ac4d82b015f2bd577ae7 : ℕ) >>> (11*j)) % 2048 else ((0xccb96f2ae53c9b92723e41c7b8bf15e23c3f85f08e0dc0f7eef9de7bb7756e8dcfb97726dfdb3b5b6aed3d9fb33656c9d8fb035deb2d5daaf54697d29a4f46e8bd15a2342e84d039ff3f675ce19ab33e66cc79832f658ca9 : ℕ) >>> (11*j)) % 2048)) else (if k<6 then (if k<5 then ((0x87186985f85d85985385184183f82982782382181580f7f77ed7eb7e17db7d37cf7cd7c97c37bb7b579f79d78d78b77977376175775575174f74b74573772771f7137096fd6fb6f76f16df6d96d36cd6c56bb6b96ad6a36a169d68568367f679 : ℕ) >>> (12*j)) % 4096 else ((0xa8ba85a81a7fa7ba75a6fa67a63a61a57a49a3da39a31a21a1fa139fd9f79f59ef9eb9e39d99c79ad9a99a399b98f98998597797195f95995594f94d94994393592f92b92592391d9079058f98f58ef8e98e18db8cb8c38bf8bd8ad8a589b883 : ℕ) >>> (12*j)) % 4096) else (if k<7 then ((0xd21d1fd13d0fd03d01cf1ce5ce3cc7cbbcb3c9dc95c89c77c73c61c5fc5bc41c31c2fc25c11c0bc07bfbbf5be9be1bddbcfbcbbb9bb7b99b93b8db7bb65b5db57b51b47b3fb23b1bb15b11b03af3af1ae7ae5ad9acfac1abdab5aabaa9a9fa93 : ℕ) >>> (12*j)) % 4096 else ((0xfbbfb5fb3fadfa7fa3fa1f95f7ff6bf67f5bf59f53f4ff4df47f43f31f29f0bef9eefeeded5ec3eb9eb7eb1e9be95e8fe7de71e5de59e4be3be2fe27e21e1de17e09dffdfdde7de5ddbdc9dc7dbddabda3d8dd8bd87d81d79d4fd3fd3dd2dd2b : ℕ) >>> (12*j)) % 4096))) else (if k<12 then (if k<10 then (if k<9 then ((0x9a2cd0e66f32d993cc6660f2df968cb0657f2b5959cabe52f273938c97e48f237918c8ae4532238fdc7d63cf1c38d3c66e3071698b1c57e2b31478a2c4e625b12787ec3ce1e30e7860c2c615f0a5851c24610f07b83cc1a607b039815c09601f0037fdbfa5fb2fd1 : ℕ) >>> (13*j)) % 8192 else ((0xb57da7ed27675b37d9b6cd3645b19d856c2760fb04d75eb8b5bbadad66eb2f583abed59eacb549aa1d4f6a6f52ba94d496a3f511a82d39e9c74d5a65d2f6963499a46d1be8d7459a26d11687742fa10d06e7e73eb9e1ceee75f39f9c9ce467173819b4cd9e6bb349 : ℕ) >>> (13*j)) % 8192) else (if k<11 then ((0xd17e8b7447a21d08e7b739f9b1cd1e547293945c98e4571fb8f5c75e3971bf8d9c68e31f1738a7c4ee1df0e3867c2ae10f077837c1ae07700f7ffbfadfcefd37e1beadf2ef7f7b9bcdde56ef7777baedc9ee4770fb84dbe6def6edb72db86db36d3b67db0ed7b6b5 : ℕ) >>> (13*j)) % 8192 else ((0xf27f927c7be25f09f81fc03ddbeebf6dfb67da7ed2f667b13d87ebdf5c7ac7d53ea5f4e7a47d21e8df3e79e7cc9e4cf237903c73e27f11787bc2de15f04f813befdecef4778bba7dc1edff6d7b59daaecef66fb31d97ec175ffaf3d64eac755baabd44e9a74a3a4d : ℕ) >>> (13*j)) % 8192)) else (if k<14 then (if k<13 then ((0x8d4632f8ca630b8c263038bb62e18a8e29189d6267898e22b882620387ee1f587a61e5871e1c186d61a1865e18585ce15984d60ff839e0e382c60ab828608981f6069817e04d80ce02d80a5fe77f85fd37ebdf9d7e65f757d9df4b7c3defd7bddeef7b75ecb7b1dec17ab5ea17a3de89 : ℕ) >>> (14*j)) % 16384 else ((0xa68698fa61e983a5a6965a3de8eda19e861a176851a0f6831a08681ba00e7ef9f8e7d19e6e7959dfe76b9d7e7539cde6ef9b2e6c99ace6ad9a0e681999663598a65f9973e59f965e58195ce50794064f7937e4d9935e485917e44190663e38f763c58ec63ad8e9e3958e3e36b8d8e353 : ℕ) >>> (14*j)) % 16384) else (if k<15 then ((0xc006fb3be96f75bc46f05bb4eecdba96e93ba16e7fb9bee5bb8fee37b8cee03b806da9b596d4db4eed1db386cdbb33ecb7b2cecadb24ec81b1dec59b15ec35b08ebfdafaebbdaea6b99ae5eb8dadbeb4bacfeb33abeeaf1abaeae3aae6a9daa5ea89aa0ea73a9aea5fa8be9f3a70e9ab : ℕ) >>> (14*j)) % 16384 else (if k<16 then ((0xe7bf9cde6cf99be5f796be49784bde3774fdc6f701dbdf6d1daef6afd9af63bd8c7611d8175efd7775c3d66758dd60757dd5c7551d45f4c9d29748bd117437d06f419cff73ebce8737fcde7373cdaf32fcbcf2d1cadf2a7c9af217c7ff1b1c64715dc50f121c3f70bfc257085c16f055 : ℕ) >>> (14*j)) % 16384 else ((0x8487087e103c1cb836f06ae0b2c0f981b702f605bc0b1810f0186015bff17f9afe2df9ebf377e16fbfdf64bec57d72fa85f2bbe237c3af73dee0bdb57b56f675ecbbd797aeaf50de8fbcdf797ef2d5e4bbc53789ef10de0bbbe37796ee6ddc4bb5f768aec8dd88bafd75caeb85d52ba6774b6e92dd0fba13 : ℕ) >>> (15*j)) % 32768))))) else (if k<26 then (if k<21 then (if k<19 then (if k<18 then ((0x96db2cee585cadb95872a3e53eca579473280e4efc99792c7251648fc90391df228644bc86b90631fee3a6c7398e5f1ca6382c6d38d9f1b26358c6a98d1b1916313c5f58bdf16ee2d7c5ad8b4715f62bbc5498a8314c627dc4d7897b1166229c44b88770ea61d2c39386af0ce619bc31f85e30b1615ac25b : ℕ) >>> (15*j)) % 32768 else ((0xb3b765eecaed94db237640ec78d8dfb17b6176c13d803afa75f46bc4d707ade75a3eb2ed633ac2f583ea09d39fa577490e913d21ba3eb478e8efd1b9a343463e891d10da1db4356850d09fa0a740a67e7cfb79f4b3db6774cecd9d6b38de70ecdfb9bc3375e6d8cd959aa334a668dccfd986730365f4cbb5 : ℕ) >>> (15*j)) % 32768) else (if k<20 then ((0xd857b0675afeb41d61fa77f4e9e9c1d32fa52748be90bd1c3a347462e8b1d0e3a00f3f2e751cdeb9a272f9e55fca9b9307246e485c8078faf1e0e377c4cb87370c5e11bc1777ecef88deafbd4b7a7ef39de69bc57775eee9dd67baab74f6e6edc51b8737026df9dbf1b7ab6e8edbcdb3db63f6c3ed42da2f : ℕ) >>> (15*j)) % 32768 else ((0x83b1835d835383418321815380bd804b803f80217f437ed37e9b7e917e797e477db77d8f7d757d597c1b7bef7bd37b7179937957793f7925787977cf770376df766f760f756b754d753d7525750773ab737f732172fd72f572ef72d972cd715d711570a5704f7033701f6fd36f8f6ef96ee36ebd6e336d7f6d256cfd6cb36c5b : ℕ) >>> (16*j)) % 65536)) else (if k<23 then (if k<22 then ((0xa58ba535a4e1a3c7a3a9a397a379a24da1fba1b7a0f1a0d99f8f9f739f619f2f9e8f9e3b9d979d319d019c2f9b639a4f99f198fb988197a596fb953994e7924791f991f391bd9199905390418ff98f1d8eeb8dd38cb18c478bfd8bf78b218ad78a3589b38909884387f787c787bb87a98771871d855184e38495848b843b83ed : ℕ) >>> (16*j)) % 65536 else ((0xc719c6cdc691c665c5a7c4f7c455c39dc37fc2a7c18dc18bc17bc12bc115c09bbee7be8dbcffbc45bb69bb43ba2bb9a1b91bb885b7cbb713b6efb6a5b69fb69bb66fb659b587b56fb4e3b3e3b3cbb31db2b7b053afcfaf6daee5ae59adffadf5acafacabac37abc5ab71aa4daa3baa35a9a3a8d7a88fa76fa70fa6d5a6bba65d : ℕ) >>> (16*j)) % 65536) else (if k<24 then ((0xf743f6dff607f5d1f5b7f551f47ff2b3f277f241f18df0cbf08feedfeed5edf5ed5becddec21eab3e801e747e6cbe6b7e545e521e43be2ffe2fde287e177e0d5e017dff1de97de5bdc85dbafdac9dabdda77da0bd855d77bd69dd591d513d4e7d315d1c3cfefcfcdcf9dcf89cf65ced7ce15cdf7cc61c9cbc881c7e1c775c731 : ℕ) >>> (16*j)) % 65536 else (if k<25 then ((0xa193d0c2e856b429fa125d024e80b33e379e85cf03677a33b799b63ccf366723337998b7cbc1659ef2b69942ec9cfe4b4324879113c850e41bf2095900ec7cce3ddb1d658deac6b9632eb187f8c13c534e244f0fb58786c3c1e1ba30d2d862dc2de6148308f5846cc1d4e0e1f06eb8339c17a609330079801fbfcbdfb0afc957de1be9b5f13ef82d : ℕ) >>> (17*j)) % 131072 else ((0xdebceef5776d3ba09db68ed4576833b22dd8c0eaf87516fa809d3f8e99af47739cdbcc7ae5eff235b8f9bc756e28c70ba3853bc263e11bf07738017bf9adfa5efc9f7bbdbd74de4b6ea276f9fb762db1eed21f68c1b2e3d94a6c717618fafbfd7caebb5f5a0fac0ed5c0eaadf5091a82fd3d1e96674a97a514d218e8f6746e9a367d17268a934545 : ℕ) >>> (17*j)) % 131072)))) else (if k<30 then (if k<28 then (if k<27 then ((0x8d6f634d18cd7e2f9f8b9f62bbf8ae5e261f894ae218d8836e1ca386e0619a785eae16af852461277841c60c6382f060a5b81a6e0533813ee03817fc65fcff7f21dfb017e7ddf8cd7df2df72d7d78df2d77ca85f0d57b825ec7f7a5dde8cb79a85e44b78c75e26578905de9f76d5ddb217610dd7a3751e5d36573ae5ce8b735bdcd2372635c8a7720d5c43970c3dc0d5 : ℕ) >>> (18*j)) % 262144 else ((0xc52cf0d49c33ef0cadc208707abc0e8efe2bbf7a6f02dbadb6ead5ba526e7b7b8fb6d763b5576d301b41e6cee7b284ec64db083ec1fbafbbeb777ab616a979a862ea12ba6e069a3da4fbe913da36ae82d99e7be79dd9e57e77e19de4e6f659a2d6663f9913664139832e5fc99459650799370e4d6992f8649d191a9e43cd8ff463f8d8fd663eeb8e69638e58dc663603 : ℕ) >>> (18*j)) % 262144) else (if k<29 then ((0x8faa71dcd6388fc6b078ce1f13ca6233bc32df8599b0a6b61407c23498370b0351e0459c01dd800aeffe85fc56bf7a97df8af856deaa1bcc2f768daec7c5d7ffbaf15754a2ea35dd3a2b9e6972962e46f5c5c6b8ad970d1ae195dc251b82f96e1bedbfbdb3f5b65d76b31ad4115a69db43d9686c6cee859b02b35516635ecba1d9544b2a3165096ca11593f2b26536494ec8f0d8e61b16fd : ℕ) >>> (19*j)) % 524288 else ((0xd44fba783f4cf2e9493d25cfa46c73d32e74b9cbf3795397264fe4a75c82538dd471b6ce30adc4ceb87c270e57e1c2dc323784cc7063ee0a1bc066f80afefcebdf8b7bc3ab76c26db3adae11b3373663b6c6e4d85afaf93b5da8eb551d6575a94575236ea063d3261a461b4582e8643d0bb7a11233f93e79a5cf2cd9bfa33648e69d0ccbd9972272d9364fbcc8a81913fb2252642d5c807d : ℕ) >>> (19*j)) % 524288)) else (if k<32 then (if k<31 then ((0xaac93aa1e9aa0cba82e7a704da5737a2155a1d9b9ec6b9e16b9d6099c0eb9b9c399641977db975419715f9677394b379361f9312b92afb922f991a5d8ffb78f0098cdef8c00b899838886187e53863f58609f8462b836ab8287981f3581cf580e73802a37f1517ebb97e8c57da4f7a1297a04579b3d778bb76b95766ed7650175c6775365752cf71f3b718b571663704ed6e1b56c5db6bbdb6a8c16a42f6a2c1 : ℕ) >>> (20*j)) % 1048576 else ((0xa28dfd0f75e843d33e7df9c356cde71665e2f2e78994ac0c9eace4f407214878e017c5a5be28fa713cdd86e94c2f5e616e870af75856efc27ef6105d307b197d913be04bded9a6f4f757a255bce47de2b5eed019756fcba05bdcfdc6e5c6772893b89fbdb5516da7956c713b62aedae052d67176904bb3a58d967ceca03364208b1c8bd805dabf54b5f021af7dfd724f2b92435c8d6ae3bbd69c42b22bb5886cabcc355b19eab5cf : ℕ) >>> (21*j)) % 2097152) else (if k<33 then ((0xb1d93eb0c93a801668e545a00f367fa639fbbae7b1a19b11de6873397d5de5eb89978dce5d63596af7e56fdb9393de4a60f917b4e44c138ef7e638fab8c3b961f9b586d3d61a14180da65f8a197c29ade4cdf78c515df50376a44dd6d71741a25cccb17233edc716771bbd5c2e4d7090fdb9f6b6d1805b3e4b69925d9dfdd654fd587d3b5f24757b27f5cd1dd695415a2e0d6513d59056563ee35837455b089559e2d543d354839d50ea753b7254c2fd : ℕ) >>> (22*j)) % 4194304 else (if k<34 then ((0x8442fb844291837e4b820c338054057fae9d7f60a97bf68b7b0341798bed7714b176708d7507397321516c762d66eba964bc0b60f5d75dad055bc0e15a927b59884757bcef52ea2552a56f51ab974eb06b4ced2b4c4d854c3dc94bb4bf491611490f45487d3b4614a3446f214376fb4264b74151a54114c740e46940908d405ed74028a53df8d93d42e53d27fd3cf72d3b46953b0b213a8fcd394ac937a147374b8d35faa3355ec734ac39327d6f31c25f2f76fb2ef5cb2db1cd2da8cb2d8947 : ℕ) >>> (24*j)) % 16777216 else ((0x31879f750949980873fc00f94dff5a8ae8589f70f784b705b25af539acd31f95bf974adbc15d40b4da9bfe4f49df28a399e3d17dcea8862ad : ℕ) >>> (25*j)) % 33554432))))))

private def candidate (n : ℕ) : ℕ :=
  let q := n / 4801
  let s := seedAt (n % 4801)
  factorAt (indexAt ((q % 15413 + (q / 15413 % 15412 + 1) * s) % 15413))

private def shortTrial (n : ℕ) : Bool := ([3, 5, 7] : List ℕ).any (W20CompositeOracle.properFactor n)

def isComposite (n : ℕ) : Bool := shortTrial n || W20CompositeOracle.properFactor n (candidate n)

theorem isComposite_sound {n : ℕ} (h : isComposite n = true) : ¬ n.Prime := by
  have hh : shortTrial n = true ∨ W20CompositeOracle.properFactor n (candidate n) = true := by
    simpa only [isComposite, Bool.or_eq_true] using h
  rcases hh with h | h
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
    exact W20CompositeOracle.properFactor_sound hd
  · exact W20CompositeOracle.properFactor_sound h

end W20ShortFactorDispatch

end

section

namespace FleetCertificate

/-- Traverse candidates once. An active invalid candidate rejects the whole
    branch; a valid active candidate is prepended to the checked suffix. -/
def collectValidChildren {α β : Type*} (active valid : α → Bool) (child : α → β) :
    List α → Option (List β)
  | [] => some []
  | x :: xs =>
      if active x then
        if valid x then (collectValidChildren active valid child xs).map
          (fun rest => child x :: rest)
        else none
      else collectValidChildren active valid child xs

/-- The fused traversal has exactly the old validation and filter-map result,
    even for malformed inputs, duplicate choices, or arbitrary predicates. -/
theorem collectValidChildren_eq {α β : Type*} (active valid : α → Bool)
    (child : α → β) (xs : List α) :
    collectValidChildren active valid child xs =
      if xs.all (fun x => if active x then valid x else true) then
        some ((xs.filter active).map child) else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases ha : active x <;> cases hv : valid x <;>
      cases ht : xs.all (fun y => if active y then valid y else true) <;>
      simp [collectValidChildren, List.all_cons, List.filter_cons, ha, hv, ih, ht]

def childrenFused (composite : ℕ → Bool) (s : State) : Option (List State) :=
  if stepGate s then
    collectValidChildren (choiceActive composite s) (choiceValid s)
      (fun c => c.child s) (rawChoices s)
  else none

theorem childrenFused_eq (composite : ℕ → Bool) (s : State) :
    childrenFused composite s = children composite s := by
  cases gate : stepGate s <;>
    simp [childrenFused, children, branchChecks, childList, gate, collectValidChildren_eq]

end FleetCertificate

end

section

namespace FleetCertificate

/-- Expose the outer constructor of a natural before invoking the continuation.
    The successor case deliberately does not recurse on its predecessor. -/
def forceChildNat {α : Type*} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceChildNat_eq {α : Type*} (n : ℕ) (k : ℕ → α) :
    forceChildNat n k = k n := by
  cases n <;> rfl

/-- Traverse the complete token-list spine and expose each token. -/
def forceChildTokens {α : Type*} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | q :: qs, k => forceChildNat q (fun q' =>
      forceChildTokens qs (fun qs' => k (q' :: qs')))

theorem forceChildTokens_eq {α : Type*} (ps : List ℕ) (k : List ℕ → α) :
    forceChildTokens ps k = k ps := by
  induction ps generalizing k with
  | nil => rfl
  | cons q qs ih =>
    simp only [forceChildTokens, forceChildNat_eq, ih]

def forceChildState {α : Type*} (s : State) (k : State → α) : α :=
  forceChildTokens s.tokens (fun ps => forceChildNat s.exponent (fun v =>
    forceChildNat s.lower (fun N => k ⟨ps, v, N⟩)))

theorem forceChildState_eq {α : Type*} (s : State) (k : State → α) :
    forceChildState s k = k s := by
  cases s with
  | mk ps v N => simp only [forceChildState, forceChildTokens_eq, forceChildNat_eq]

def forceChildStates {α : Type*} : List State → (List State → α) → α
  | [], k => k []
  | s :: ss, k => forceChildState s (fun s' =>
      forceChildStates ss (fun ss' => k (s' :: ss')))

theorem forceChildStates_eq {α : Type*} (ss : List State) (k : List State → α) :
    forceChildStates ss k = k ss := by
  induction ss generalizing k with
  | nil => rfl
  | cons s ss ih => simp only [forceChildStates, forceChildState_eq, ih]

/-- This wrapper is generic so the ordinary and fused child enumerators can be
    benchmarked with precisely the same forcing policy. -/
def eagerChildrenWith (next : State → Option (List State)) (s : State) :
    Option (List State) :=
  match next s with
  | none => none
  | some cs => forceChildStates cs (fun cs' => some cs')

theorem eagerChildrenWith_eq (next : State → Option (List State)) (s : State) :
    eagerChildrenWith next s = next s := by
  cases h : next s with
  | none => simp only [eagerChildrenWith, h]
  | some cs => simp only [eagerChildrenWith, h, forceChildStates_eq]

def eagerChildren (composite : ℕ → Bool) (s : State) : Option (List State) :=
  eagerChildrenWith (children composite) s

theorem eagerChildren_eq (composite : ℕ → Bool) (s : State) :
    eagerChildren composite s = children composite s :=
  eagerChildrenWith_eq (children composite) s

end FleetCertificate

end

section

namespace FleetCertificate

private theorem bounded_any_eq_mem (a : ℕ) (xs : List ℕ) :
    xs.any (fun b => a == b) = true ↔ a ∈ xs := by
  constructor
  · intro h
    obtain ⟨b, hb, eq⟩ := List.any_eq_true.mp h
    rw [LawfulBEq.eq_of_beq eq]
    exact hb
  · intro h
    exact List.any_eq_true.mpr ⟨a, h, by simp⟩

private theorem bounded_seen_eq (keep : ℕ → Bool) (a : ℕ)
    (hit : keep a = true) (xs : List ℕ) :
    (xs.filter keep).any (fun b => a == b) = xs.any (fun b => a == b) := by
  cases left : (xs.filter keep).any (fun b => a == b) with
  | true =>
    have member := (List.mem_filter.mp ((bounded_any_eq_mem _ _).mp left)).1
    exact ((bounded_any_eq_mem _ _).mpr member).symm
  | false =>
    cases right : xs.any (fun b => a == b) with
    | false => rfl
    | true =>
      have member := (bounded_any_eq_mem _ _).mp right
      have yes := (bounded_any_eq_mem a (xs.filter keep)).mpr
        (List.mem_filter.mpr ⟨member, hit⟩)
      rw [left] at yes
      contradiction

/-- Filtering leaves all retained first occurrences in exactly the original
    order. The accumulator invariant also permits an already-seen prefix. -/
theorem bounded_eraseDups_filter (keep : ℕ → Bool) (xs : List ℕ) :
    (xs.filter keep).eraseDups = xs.eraseDups.filter keep := by
  have inv (as acc : List ℕ) :
      List.eraseDupsBy.loop (fun a b : ℕ => a == b) (as.filter keep) (acc.filter keep) =
      (List.eraseDupsBy.loop (fun a b : ℕ => a == b) as acc).filter keep := by
    induction as generalizing acc with
    | nil => simp only [List.filter_nil, List.eraseDupsBy.loop, List.filter_reverse]
    | cons a as ih =>
      cases hk : keep a with
      | true =>
        have same := bounded_seen_eq keep a hk acc
        cases seen : acc.any (fun b => a == b) with
        | true =>
          simpa only [List.filter_cons_of_pos hk, List.eraseDupsBy.loop, same, seen]
            using ih acc
        | false =>
          simpa only [List.filter_cons_of_pos hk, List.eraseDupsBy.loop, same, seen]
            using ih (a :: acc)
      | false =>
        have miss : ¬ keep a = true := by
          intro h
          rw [hk] at h
          contradiction
        cases seen : acc.any (fun b => a == b) with
        | true =>
          simpa only [List.filter_cons_of_neg miss, List.eraseDupsBy.loop, seen]
            using ih acc
        | false =>
          simpa only [List.filter_cons_of_neg miss, List.eraseDupsBy.loop, seen]
            using ih (a :: acc)
  exact inv xs []

private theorem bounded_flatMap_filter {α β : Type*} (keep : α → Bool)
    (f : α → List β) (vanish : ∀ a, keep a = false → f a = []) (xs : List α) :
    (xs.filter keep).flatMap f = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : keep a with
    | true => simp only [List.filter_cons_of_pos h, List.flatMap_cons, ih]
    | false =>
      have miss : ¬ keep a = true := by
        intro e
        rw [h] at e
        contradiction
      simp only [List.filter_cons_of_neg miss, List.flatMap_cons, vanish a h, List.nil_append, ih]

def boundedDivisorFit (U d : ℕ) : Bool := decide (d * 2 - 1 ≤ U)

theorem choiceRange_fails_first (d N U : ℕ) (miss : boundedDivisorFit U d = false) :
    choiceRange d N U exponentLimit 1 = [] := by
  have outside : ¬ d * 2 - 1 ≤ U := by
    intro inside
    have yes : boundedDivisorFit U d = true := decide_eq_true inside
    rw [miss] at yes
    contradiction
  change choiceRange d N U (59+1) 1 = []
  rw [choiceRange, if_neg (by simpa only [pow_one] using outside)]

def rawChoicesBounded (s : State) : List Choice :=
  let U := cutoff s
  (((divisorList s.tokens).filter (boundedDivisorFit U)).eraseDups).flatMap
    (fun d => choiceRange d s.lower U exponentLimit 1)

theorem rawChoicesBounded_eq (s : State) : rawChoicesBounded s = rawChoices s := by
  let U := cutoff s
  let ds := divisorList s.tokens
  let keep := boundedDivisorFit U
  let generate := fun d => choiceRange d s.lower U exponentLimit 1
  change ((ds.filter keep).eraseDups).flatMap generate = ds.eraseDups.flatMap generate
  exact (congrArg (fun zs : List ℕ => zs.flatMap generate)
    (bounded_eraseDups_filter keep ds)).trans
      (bounded_flatMap_filter keep generate
        (fun d missed => choiceRange_fails_first d s.lower U missed) ds.eraseDups)

def childrenFusedBounded (composite : ℕ → Bool) (s : State) : Option (List State) :=
  if stepGate s then
    collectValidChildren (choiceActive composite s) (choiceValid s)
      (fun c => c.child s) (rawChoicesBounded s)
  else none

theorem childrenFusedBounded_eq (composite : ℕ → Bool) (s : State) :
    childrenFusedBounded composite s = children composite s := by
  have e : childrenFusedBounded composite s = childrenFused composite s := by
    unfold childrenFusedBounded childrenFused
    rw [rawChoicesBounded_eq]
  exact e.trans (childrenFused_eq composite s)

end FleetCertificate

end

section

namespace FleetCertificate.ShortPureTable
open W20ShortFactorDispatch

def pureRepresentative (N : ℕ) : ℕ :=
  if N ≤ 3 then 0 else if N ≤ 7 then 4 else if N ≤ 31 then 8 else
  if N ≤ 127 then 32 else if N ≤ 8191 then 128 else
  if N ≤ 131071 then 8192 else if N ≤ 524287 then 131072 else
  if N ≤ 2147483647 then 524288 else 2147483648

def concretePureTable (N : ℕ) : ℕ :=
  if N ≤ 3 then 3494202089383865483683727 else
  if N ≤ 7 then 1747101044691932741841866 else
  if N ≤ 31 then 1310325783518949556381398 else
  if N ≤ 127 then 1228430422049015209107560 else
  if N ≤ 8191 then 1209236196704499346465254 else
  if N ≤ 131071 then 1208940973023663287054494 else
  if N ≤ 524287 then 1208930431894922497579682 else
  if N ≤ 2147483647 then 1208925820191309617168542 else
  1208925819614629176803329

theorem roundedPure_congr_threshold (composite : ℕ → Bool) (N M : ℕ)
    (same : ∀ a ∈ smallPureExponents, N ≤ 2^a-1 ↔ M ≤ 2^a-1) :
    roundedPure composite N = roundedPure composite M := by
  have equalFilter (xs : List ℕ)
      (agree : ∀ a ∈ xs, N ≤ 2^a-1 ↔ M ≤ 2^a-1) :
      xs.filter (fun a => decide (N ≤ 2^a-1)) =
      xs.filter (fun a => decide (M ≤ 2^a-1)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have head := agree a List.mem_cons_self
      have tail : ∀ x ∈ xs, N ≤ 2^x-1 ↔ M ≤ 2^x-1 :=
        fun x hx => agree x (List.mem_cons_of_mem _ hx)
      have tail_eq := ih tail
      by_cases hit : N ≤ 2^a-1
      · have left := decide_eq_true hit
        have right := decide_eq_true (head.mp hit)
        rw [List.filter_cons_of_pos (p := fun i => decide (N ≤ 2^i-1)) left,
            List.filter_cons_of_pos (p := fun i => decide (M ≤ 2^i-1)) right, tail_eq]
      · have left : ¬ decide (N ≤ 2^a-1) = true := fun h => hit (of_decide_eq_true h)
        have right : ¬ decide (M ≤ 2^a-1) = true := fun h => hit (head.mpr (of_decide_eq_true h))
        rw [List.filter_cons_of_neg (p := fun i => decide (N ≤ 2^i-1)) left,
            List.filter_cons_of_neg (p := fun i => decide (M ≤ 2^i-1)) right, tail_eq]
  have eq : roundedPureFinite composite N = roundedPureFinite composite M := by
    unfold roundedPureFinite
    rw [equalFilter smallPureExponents same]
  exact congrArg (fun x => ceilDiv (x * roundedPureTail) scale) eq

theorem pureRepresentative_preserves (N a : ℕ) (ha : a ∈ smallPureExponents) :
    N ≤ 2^a-1 ↔ pureRepresentative N ≤ 2^a-1 := by
  simp [smallPureExponents] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num only [Nat.reducePow, Nat.reduceSub] <;>
    unfold pureRepresentative <;> split_ifs <;> omega

private theorem pureEntry0 : roundedPure isComposite 0 = 3494202089383865483683727 := by decide +kernel
private theorem pureEntry1 : roundedPure isComposite 4 = 1747101044691932741841866 := by decide +kernel
private theorem pureEntry2 : roundedPure isComposite 8 = 1310325783518949556381398 := by decide +kernel
private theorem pureEntry3 : roundedPure isComposite 32 = 1228430422049015209107560 := by decide +kernel
private theorem pureEntry4 : roundedPure isComposite 128 = 1209236196704499346465254 := by decide +kernel
private theorem pureEntry5 : roundedPure isComposite 8192 = 1208940973023663287054494 := by decide +kernel
private theorem pureEntry6 : roundedPure isComposite 131072 = 1208930431894922497579682 := by decide +kernel
private theorem pureEntry7 : roundedPure isComposite 524288 = 1208925820191309617168542 := by decide +kernel
private theorem pureEntry8 : roundedPure isComposite 2147483648 = 1208925819614629176803329 := by decide +kernel

theorem roundedPure_eq_concretePureTable (N : ℕ) :
    roundedPure isComposite N = concretePureTable N := by
  rw [roundedPure_congr_threshold isComposite N (pureRepresentative N)
    (pureRepresentative_preserves N)]
  by_cases h0 : N ≤ 3
  · simpa only [pureRepresentative, concretePureTable, if_pos h0] using pureEntry0
  by_cases h1 : N ≤ 7
  · simpa only [pureRepresentative, concretePureTable, if_neg h0, if_pos h1] using pureEntry1
  by_cases h2 : N ≤ 31
  · simpa only [pureRepresentative, concretePureTable, if_neg h0, if_neg h1, if_pos h2] using pureEntry2
  by_cases h3 : N ≤ 127
  · simpa only [pureRepresentative, concretePureTable, if_neg h0, if_neg h1, if_neg h2, if_pos h3] using pureEntry3
  by_cases h4 : N ≤ 8191
  · simpa only [pureRepresentative, concretePureTable, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4] using pureEntry4
  by_cases h5 : N ≤ 131071
  · simpa only [pureRepresentative, concretePureTable, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5] using pureEntry5
  by_cases h6 : N ≤ 524287
  · simpa only [pureRepresentative, concretePureTable, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6] using pureEntry6
  by_cases h7 : N ≤ 2147483647
  · simpa only [pureRepresentative, concretePureTable, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7] using pureEntry7
  simpa only [pureRepresentative, concretePureTable, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7] using pureEntry8

def leafOKLinearTable (s : State) : Bool :=
  let nonpure := linearRounded s.tokens (linearIncrement isComposite s.lower (linearMinimum s.tokens))
  let cap := ceilDiv (nonpure * concretePureTable s.lower) scale
  decide (cap * s.needDen < scale * s.needNum)

theorem leafOKLinearTable_sound (small : smallPureCheck isComposite = true)
    (s : State) (accepted : leafOKLinearTable s = true) : ¬ Counterexample s := by
  apply leafOKLinearDirect_sound isComposite (@W20ShortFactorDispatch.isComposite_sound) small s
  simpa only [leafOKLinearTable, leafOKLinearDirect, roundedPure_eq_concretePureTable] using accepted

end FleetCertificate.ShortPureTable

#print axioms FleetCertificate.ShortPureTable.roundedPure_eq_concretePureTable
#print axioms FleetCertificate.ShortPureTable.leafOKLinearTable_sound

end

section

namespace FleetCertificate.SharedPrice

private theorem scan_raise_same (f g : ℕ → Bool)
    (cover : ∀ i, f i = true → g i = true) :
    ∀ fuel start, (g (scan f fuel start) = true → f (scan f fuel start) = true) →
      scan g fuel start = scan f fuel start := by
  intro fuel
  induction fuel with
  | zero => intro start h; rfl
  | succ fuel ih =>
    intro start hs
    by_cases h : f start = true
    · have hg := cover start h
      simp only [scan, h, hg, if_true] at hs ⊢
      exact ih (start+1) hs
    · have hf : f start = false := by cases e : f start <;> simp_all
      simp only [scan, hf, Bool.false_eq_true, if_false] at hs ⊢
      have hg : g start = false := by cases e : g start <;> simp_all
      simp [hg]

/-- Raising the lower bound cannot change a scan whose old result still fits. -/
theorem floor_eq_in_interval (bad : ℕ → Bool) (q lo n : ℕ) (order : lo ≤ n)
    (fits : n ≤ dyadicFloor bad q lo) : dyadicFloor bad q n = dyadicFloor bad q lo := by
  let e : ℕ → ℕ → Bool := fun k i => decide (q * 2^i - 1 < k) ||
    (decide (q * 2^i - 1 < scanLimit) && bad (q * 2^i - 1))
  have h : ∀ i, e lo i = true → e n i = true := by
    intro i hi
    simp only [e, Bool.or_eq_true, decide_eq_true_eq] at hi ⊢
    exact hi.imp (fun h => lt_of_lt_of_le h order) id
  have hgood : ¬ q * 2^(scan (e lo) 100 1) - 1 < n := Nat.not_lt.mpr fits
  have hstop : e n (scan (e lo) 100 1) = true → e lo (scan (e lo) 100 1) = true := by
    intro hit
    simp only [e, Bool.or_eq_true, decide_eq_true_eq] at hit ⊢
    exact Or.inr (hit.resolve_left hgood)
  exact congrArg (fun a : ℕ => q * 2^a - 1) (scan_raise_same (e lo) (e n) h 100 1 hstop)

structure PriceBand where
  low : ℕ
  high : ℕ
  price : ℕ

private def bandValid (bad : ℕ → Bool) (q : ℕ) (b : PriceBand) : Bool :=
  decide (dyadicFloor bad q b.low = b.high ∧ roundedCharge bad b.high = b.price)

private def pickBand (n : ℕ) : List PriceBand → Option ℕ
  | [] => none
  | b :: rest => if b.low ≤ n ∧ n ≤ b.high then some b.price else pickBand n rest

private theorem pickBand_ok (bad : ℕ → Bool) (q n v : ℕ) (bands : List PriceBand)
    (valid : bands.all (bandValid bad q) = true) (found : pickBand n bands = some v) :
    roundedCharge bad (dyadicFloor bad q n) = v := by
  induction bands with
  | nil => simp [pickBand] at found
  | cons b rest ih =>
    have both : bandValid bad q b = true ∧ rest.all (bandValid bad q) = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using valid
    by_cases h : b.low ≤ n ∧ n ≤ b.high
    · have hv : b.price = v := Option.some.inj (by simpa only [pickBand, if_pos h] using found)
      have val : dyadicFloor bad q b.low = b.high ∧ roundedCharge bad b.high = b.price :=
        of_decide_eq_true both.1
      rw [floor_eq_in_interval bad q b.low n h.1 (h.2.trans (le_of_eq val.1.symm)), val.1, val.2, hv]
    · exact ih both.2 (by simpa only [pickBand, if_neg h] using found)

inductive PriceTree where
  | nil
  | node (q : ℕ) (bands : List PriceBand) (left right : PriceTree)

def treeValid (bad : ℕ → Bool) : PriceTree → Bool
  | .nil => true
  | .node k bands l r => bands.all (bandValid bad k) && treeValid bad l && treeValid bad r

def query (q n : ℕ) : PriceTree → Option ℕ
  | .nil => none
  | .node k bands l r => if q < k then query q n l else if k < q then query q n r else pickBand n bands

theorem query_ok (bad : ℕ → Bool) (q n v : ℕ) (t : PriceTree)
    (valid : treeValid bad t = true) (found : query q n t = some v) :
    roundedCharge bad (dyadicFloor bad q n) = v := by
  induction t with
  | nil => simp [query] at found
  | node k bands l r il ir =>
    simp only [treeValid, Bool.and_eq_true] at valid
    by_cases h : q < k
    · exact il valid.1.2 (by simpa only [query, if_pos h] using found)
    · by_cases h' : k < q
      · exact ir valid.2 (by simpa only [query, if_neg h, if_pos h'] using found)
      · have eq : q = k := by omega
        subst k
        exact pickBand_ok bad q n v bands valid.1.1 (by simpa only [query, if_neg h, if_neg h'] using found)

def cached (bad : ℕ → Bool) (t : PriceTree) (q n : ℕ) : ℕ :=
  match query q n t with
  | some v => v
  | none => roundedCharge bad (dyadicFloor bad q n)

theorem cached_eq (bad : ℕ → Bool) (t : PriceTree) (valid : treeValid bad t = true) (q n : ℕ) :
    cached bad t q n = roundedCharge bad (dyadicFloor bad q n) := by
  unfold cached
  cases h : query q n t with
  | none => rfl
  | some v => exact (query_ok bad q n v t valid h).symm

def cachedLeaf (bad : ℕ → Bool) (t : PriceTree) (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let W := fun q => max (cached bad t q s.lower - scale) (ceilDiv scale (linearLower s.lower m q - 1))
  let combined := ceilDiv (linearRounded s.tokens W * roundedPure bad s.lower) scale
  decide (combined * s.needDen < scale * s.needNum)

theorem cachedLeaf_eq (bad : ℕ → Bool) (t : PriceTree) (valid : treeValid bad t = true) (s : State) :
    cachedLeaf bad t s = leafOKLinearDirect bad s := by
  simp only [cachedLeaf, cached_eq bad t valid, leafOKLinearDirect]
  rfl

end FleetCertificate.SharedPrice

end

section

namespace FleetCertificate.SharedPrice
open W20ShortFactorDispatch
private def hotTable : PriceTree := (.node 786431 [⟨786432,1688847712780287,1208925819614630606363762⟩] (.node 16381 [⟨16382,33548287,1208925857365996855101857⟩,⟨33554168,2251387496824831,1208925819614630248644645⟩] (.node 3371 [⟨4464,3619583688703,1208925819614977087017942⟩] (.node 761 [⟨864,3191865343,1208925820031256525397566⟩] (.node 281 [⟨3348,77240691851263,1208925819614646782543632⟩] (.node 127 [⟨648,4261412863,1208925819929841747132756⟩] (.node 3 [⟨6144,786431,1208927613050741335958803⟩,⟨786432,51539607551,1208925819639202386959194⟩] .nil .nil) .nil) (.node 751 [⟨6092,6152191,1208926065243761288057257⟩] .nil .nil)) (.node 1523 [⟨6144,24952831,1208925872100443000386561⟩] (.node 1123 [⟨190392,588775423,1208925821961244631965566⟩,⟨773850368,1234751557992447,1208925819614631132874703⟩] (.node 991 [⟨8192,2029567,1208926613824112062435363⟩] .nil .nil) .nil) (.node 2251 [⟨73092,1237500337061887,1208925819614631128525151⟩] .nil .nil))) (.node 6737 [⟨126944,1808449667071,1208925819615464783958695⟩] (.node 6007 [⟨6008,49209343,1208925845474626852225283⟩] (.node 4603 [⟨4604,1265263005663231,1208925819614631085654041⟩] (.node 3967 [⟨131072,2031103,1208926563622914584337210⟩,⟨2096894,519962623,1208925822520909757964286⟩] .nil .nil) .nil) (.node 6143 [⟨26948,1572607,1208926844601440553376134⟩,⟨1724928,25161727,1208925874524592865802789⟩,⟨100650624,1688574982356991,1208925819614630606594997⟩] .nil .nil)) (.node 7933 [⟨72032,1015423,1208927307819689104953424⟩,⟨1048448,2180606435786751,1208925819614630283503986⟩] (.node 7927 [⟨7928,16624123903,1208925819689489207549509⟩] .nil .nil) (.node 8191 [⟨17828,262111,1208935044183089856322099⟩,⟨278744,1048447,1208928125743546857885233⟩,⟨1048574,1125762467889151,1208925819614631322452001⟩] .nil .nil)))) (.node 131071 [⟨131072,4194271,1208926179905455540239796⟩,⟨4523384,67108351,1208925842132799530998034⟩,⟨73110144,68718952447,1208925819633574750374500⟩] (.node 48767 [⟨48768,3121087,1208926239234355534195291⟩,⟨3145328,3272697970687,1208925819615012253395747⟩] (.node 26951 [⟨26952,1808650993663,1208925819615520392026968⟩] (.node 26947 [⟨26948,13796863,1208925919755474411542971⟩,⟨16121888,56511954943,1208925819643152362312318⟩] (.node 24571 [⟨24572,786271,1208927576807453478986889⟩,⟨786432,206116487167,1208925819621080955540668⟩] .nil .nil) .nil) (.node 36857 [⟨761568,37741567,1208925856222264288549407⟩] .nil .nil)) (.node 72031 [⟨194912,1237483157192703,1208925819614631128552275⟩] (.node 63487 [⟨63488,2181396709769215,1208925819614630283102292⟩] (.node 63463 [⟨63464,2180572076048383,1208925819614630283521457⟩] .nil .nil) .nil) (.node 126943 [⟨126944,16248703,1208925904644770982219545⟩,⟨16777184,259979263,1208925824523052833948050⟩] .nil .nil))) (.node 524287 [⟨524288,1048573,1208927356848188717715658⟩,⟨1140852,16777183,1208925915691612113091396⟩,⟨18253688,281474439839743,1208925819614634901340161⟩] (.node 262111 [⟨524288,549686607871,1208925819616928443007671⟩] (.node 195071 [⟨195072,12484543,1208925927207748333149727⟩,⟨12581358,818187075583,1208925819616173903327480⟩] (.node 143743 [⟨1179422,19292858875903,1208925819614693925262586⟩] .nil .nil) .nil) (.node 524221 [⟨524222,274842779647,1208925819619760884762484⟩] .nil .nil)) (.node 780287 [⟨780288,199753471,1208925826531302523121238⟩] (.node 589711 [⟨1521984,301932031,1208925823747756165900757⟩] .nil .nil) (.node 786271 [⟨786272,1610283007,1208925820472633328167120⟩] .nil .nil))))) (.node 16248703 [⟨16248704,2079833983,1208925820260474430497769⟩] (.node 2096893 [⟨2096894,2251521714552831,1208925819614630248580625⟩] (.node 1149943 [⟨1149944,9199543,1208925994829979679032576⟩,⟨9361932,37681332223,1208925819647995374312918⟩] (.node 1048573 [⟨1048574,2147477503,1208925820208855825927951⟩,⟨2147483648,8796067856383,1208925819614770328629803⟩] (.node 1048447 [⟨1048448,2096893,1208926588324024005997287⟩,⟨2281712,8588877823,1208925819766211271957160⟩] (.node 1015423 [⟨1015424,8123383,1208925976267775108622012⟩,⟨9199544,2180604288303103,1208925819614630283505078⟩] .nil .nil) .nil) (.node 1140967 [⟨1140968,584175103,1208925822373906462391723⟩] .nil .nil)) (.node 1724927 [⟨1724928,28261203967,1208925819671665000027727⟩] (.node 1572607 [⟨1572608,12882796543,1208925819739749608571683⟩] (.node 1179421 [⟨3022854,37741471,1208925855205476034847368⟩] .nil .nil) .nil) (.node 2031103 [⟨2031104,16248823,1208925898975508393239712⟩,⟨16777184,2180880239951871,1208925819614630283364779⟩] .nil .nil))) (.node 6291437 [⟨6291438,402651967,1208925823617840946310187⟩] (.node 3145721 [⟨3145722,201326143,1208925825859634586889603⟩] (.node 3121087 [⟨3121088,1675620824121343,1208925819614630617664872⟩] (.node 2358841 [⟨24373248,77294501887,1208925819631833741255062⟩] .nil .nil) .nil) (.node 4194271 [⟨4194272,33554167,1208925867653405068991702⟩,⟨35717622,137437872127,1208925819626357391011315⟩] .nil .nil)) (.node 8123383 [⟨8123384,2180604019867647,1208925819614630283505214⟩] (.node 6899663 [⟨6899664,1852114183651327,1208925819614630480161132⟩] .nil .nil) (.node 9199543 [⟨9199544,1234741760098303,1208925819614631132890242⟩] .nil .nil)))) (.node 66572383 [⟨66572384,2233798498451455,1208925819614630257100869⟩] (.node 33292033 [⟨33292034,279273814360063,1208925819614634946464966⟩] (.node 18870727 [⟨18870728,1266393051824127,1208925819614631083948837⟩] (.node 16777183 [⟨16777184,2251795384500223,1208925819614630248450113⟩] (.node 16248823 [⟨16248824,2180880105734143,1208925819614630283364847⟩] .nil .nil) .nil) (.node 25161727 [⟨25161728,1688574915248127,1208925819614630606595054⟩] .nil .nil)) (.node 33554167 [⟨33554168,1073733343,1208925820787450841299524⟩,⟨1168231424,2251782029836287,1208925819614630248456481⟩] (.node 33548287 [⟨33548288,2251387429715967,1208925819614630248644677⟩] .nil .nil) (.node 49938431 [⟨49938432,1675655687176191,1208925819614630617634851⟩] .nil .nil))) (.node 1073733343 [⟨1073733344,35184094183423,1208925819614665825383256⟩] (.node 536866807 [⟨536866808,70368206127103,1208925819614648263595671⟩] (.node 100646911 [⟨100646912,12882804607,1208925819716289463585564⟩] (.node 67108351 [⟨67108352,536866807,1208925822039662901214212⟩,⟨579875904,2199006445567,1208925819615224748057294⟩] .nil .nil) .nil) (.node 588775423 [⟨588775424,1234751555895295,1208925819614631132874707⟩] .nil .nil)) (.node 2147483647 [⟨2147483648,2251799812636671,1208925819614630248448001⟩] (.node 2147477503 [⟨2147477504,70368542818303,1208925819614652081263969⟩] .nil .nil) (.node 4261412863 [⟨4261412864,2234207627116543,1208925819614630256902661⟩] .nil .nil))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hotTable_valid : treeValid isComposite hotTable = true := by decide +kernel
def hotLeaf : State → Bool := cachedLeaf isComposite hotTable
theorem hotLeaf_eq (s : State) : hotLeaf s = leafOKLinearDirect isComposite s :=
  cachedLeaf_eq _ _ hotTable_valid s
def hotPureLeaf (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let W := fun q => max (cached isComposite hotTable q s.lower - scale)
    (ceilDiv scale (linearLower s.lower m q - 1))
  let combined := ceilDiv (linearRounded s.tokens W * ShortPureTable.concretePureTable s.lower) scale
  decide (combined * s.needDen < scale * s.needNum)

theorem hotPureLeaf_eq (s : State) :
    hotPureLeaf s = leafOKLinearDirect isComposite s := by
  calc
    hotPureLeaf s = hotLeaf s := by
      simp only [hotPureLeaf, hotLeaf, cachedLeaf, ShortPureTable.roundedPure_eq_concretePureTable]
    _ = leafOKLinearDirect isComposite s := hotLeaf_eq s

theorem hotPureLeaf_sound (small : smallPureCheck isComposite = true) (s : State)
    (accepted : hotPureLeaf s = true) : ¬ Counterexample s :=
  leafOKLinearDirect_sound isComposite (@W20ShortFactorDispatch.isComposite_sound) small s
    ((hotPureLeaf_eq s).symm.trans accepted)

end FleetCertificate.SharedPrice

#print axioms FleetCertificate.SharedPrice.hotTable_valid
#print axioms FleetCertificate.SharedPrice.hotPureLeaf_eq
#print axioms FleetCertificate.SharedPrice.hotPureLeaf_sound

end

section

namespace FleetCertificate.ForestChunks
open W20ShortFactorDispatch
private def Safe (s : State) : Prop := ¬ Counterexample s
private def Every (xs : List State) : Prop := ∀ s ∈ xs, Safe s
private theorem singleton {s : State} (h : Safe s) : Every [s] := by
  intro t ht
  rcases List.mem_singleton.mp ht with rfl
  exact h
private theorem join {xs ys : List State} (a : Every xs) (b : Every ys) :
    Every (xs ++ ys) := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact a s h
  · exact b s h
private def B := eagerChildrenWith (childrenFusedBounded isComposite)
private def L := SharedPrice.hotPureLeaf
private theorem B_sound (s : State) (cs : List State)
    (accepted : B s = some cs) (bad : Counterexample s) : ∃ t ∈ cs, Counterexample t := by
  have eq : B s = children isComposite s :=
    (eagerChildrenWith_eq (childrenFusedBounded isComposite) s).trans (childrenFusedBounded_eq isComposite s)
  exact children_sound isComposite (@W20ShortFactorDispatch.isComposite_sound)
    s cs (eq.symm.trans accepted) bad
private theorem sm : smallPureCheck isComposite = true := by decide +kernel
private theorem block (ops : List ℕ) (xs : List State)
    (h : checkPlan L L B ops xs = true) : Every xs :=
  checkPlan_sound Counterexample L L B
    (SharedPrice.hotPureLeaf_sound sm)
    (SharedPrice.hotPureLeaf_sound sm)
    B_sound ops xs h
private theorem split (s : State) {xs : List State} (h : Every xs)
    (v : B s = some xs) : Safe s := by
  intro bad
  obtain ⟨t, ht, next⟩ := B_sound s xs v bad
  exact h t ht next
#print axioms singleton
#print axioms join
#print axioms B_sound
#print axioms sm
#print axioms block
#print axioms split


private def a0 : State := no383Initial
private def a1 : State := ⟨[751,3,3,3,3,31,127],31,752⟩
private def a2 : State := ⟨[991,751,3,3,3,3,127],36,992⟩
private def a3 : State := ⟨[3967,751,3,3,3,3,127],38,3968⟩
private def a4 : State := ⟨[761,751,3,3,3,31],32,762⟩
private def a5 : State := ⟨[991,761,751,3,3,3],37,992⟩
private def a6 : State := ⟨[8191,991,761,751,3,3,3],50,8192⟩
private def a7 : State := ⟨[6143,991,761,751,3,3],48,6144⟩
private def a8 : State := ⟨[1151,991,761,751,3],44,1152⟩
private def a9 : State := ⟨[8191,1151,991,761,751,3],57,8192⟩
private def a10 : State := ⟨[6143,1151,991,761,751],55,6144⟩
private def a11 : State := ⟨[6007,1151,991,761,3],47,6008⟩
private def a12 : State := ⟨[8191,6007,1151,991,761,3],60,8192⟩
private def a13 : State := ⟨[6143,6007,1151,991,761],58,6144⟩
private def a14 : State := ⟨[8191,6143,6007,1151,991,761],71,8192⟩
private def a15 : State := ⟨[131071,8191,6143,6007,1151,991,761],88,131072⟩
private def a16 : State := ⟨[24571,8191,6007,1151,991,761],73,24572⟩
private def a17 : State := ⟨[131071,24571,8191,6007,1151,991,761],90,131072⟩
private def a18 : State := ⟨[2029567,131071,24571,8191,6007,1151,761],101,2029568⟩
private def a19 : State := ⟨[1178623,131071,24571,8191,6007,991,761],100,1178624⟩
private def a20 : State := ⟨[1751821,131071,24571,8191,6007,991],91,1751822⟩
private def a21 : State := ⟨[4562563,131071,24571,8191,6007,761],92,4562564⟩
private def a22 : State := ⟨[1048447,131071,24571,6007,1151,991,761],97,1048448⟩
private def a23 : State := ⟨[28029151,1048447,131071,24571,6007,991],102,28029152⟩
private def a24 : State := ⟨[4562563,1048447,131071,24571,6007,761],99,4562564⟩
private def a25 : State := ⟨[49209343,1048447,131071,24571,1151,991,761],110,49209344⟩
private def a26 : State := ⟨[18285307,1048447,131071,24571,1151,991],99,18285308⟩
private def a27 : State := ⟨[4194271,1048447,24571,6007,1151,991,761],102,4194272⟩
private def a28 : State := ⟨[4194271,24571,8191,6007,1151,991,761],95,4194272⟩
private def a29 : State := ⟨[524287,24571,8191,6007,1151,991,761],92,524288⟩
private def a30 : State := ⟨[1178623,24571,8191,6007,991,761],83,1178624⟩
private def a31 : State := ⟨[1751821,24571,8191,6007,991],74,1751822⟩
private def a32 : State := ⟨[262111,24571,6007,1151,991,761],78,262112⟩
private def a33 : State := ⟨[1048447,24571,6007,1151,991,761],80,1048448⟩
private def a34 : State := ⟨[786271,8191,6007,1151,991,761],78,786272⟩
private def a35 : State := ⟨[262111,6143,6007,1151,991,761],76,262112⟩
private def a36 : State := ⟨[7927,6143,6007,1151,761],61,7928⟩
private def a37 : State := ⟨[24571,6007,1151,991,761],60,24572⟩
private def a38 : State := ⟨[36527,6007,1151,991],51,36528⟩
private def a39 : State := ⟨[7927,6007,1151,761,3],50,7928⟩
private def a40 : State := ⟨[9011,1151,991,761],46,9012⟩
private def a41 : State := ⟨[7927,1151,761,751,3],47,7928⟩
private def a42 : State := ⟨[4603,991,761,751,3],46,4604⟩
private def a43 : State := ⟨[6911,991,761,751],45,6912⟩
private def a44 : State := ⟨[6007,991,761,3,3,3],40,6008⟩
private def a45 : State := ⟨[9011,991,761,3,3],39,9012⟩
private def a46 : State := ⟨[7927,761,751,3,3,3],40,7928⟩
private def a47 : State := ⟨[3967,761,751,3,3,3],39,3968⟩
private def a48 : State := ⟨[6143,761,751,3,3,31],43,6144⟩
private def a49 : State := ⟨[1487,761,751,3,3],36,1488⟩
private def a50 : State := ⟨[1151,761,751,3,31],39,1152⟩
private def a51 : State := ⟨[4463,761,751,3],36,4464⟩
private def a52 : State := ⟨[863,761,751,31],37,864⟩
private def a53 : State := ⟨[3347,761,751],34,3348⟩
private def a54 : State := ⟨[6007,761,3,3,3,31],35,6008⟩
private def a55 : State := ⟨[1523,751,3,3,3,31],33,1524⟩
private def a56 : State := ⟨[1487,751,3,3,3,127],35,1488⟩
private def a57 : State := ⟨[1151,751,3,3,31,127],38,1152⟩
private def a58 : State := ⟨[4463,751,3,3,127],35,4464⟩
private def a59 : State := ⟨[863,751,3,31,127],36,864⟩
private def a60 : State := ⟨[3347,751,3,127],33,3348⟩
private def a61 : State := ⟨[2591,751,31,127],36,2592⟩
private def a62 : State := ⟨[991,3,3,3,3,47,127],32,992⟩
private def a63 : State := ⟨[761,3,3,3,31,47],28,762⟩
private def a64 : State := ⟨[1523,3,3,3,31,47],29,1524⟩
private def a65 : State := ⟨[563,3,3,3,31,127],29,564⟩
private def a66 : State := ⟨[991,563,3,3,3,127],34,992⟩
private def a67 : State := ⟨[6143,991,563,3,3,127],45,6144⟩
private def a68 : State := ⟨[1523,991,563,3,3],36,1524⟩
private def a69 : State := ⟨[1151,991,563,3,127],41,1152⟩
private def a70 : State := ⟨[6911,991,563,127],42,6912⟩
private def a71 : State := ⟨[6857,991,563],35,6858⟩
private def a72 : State := ⟨[2251,991,3,3,3,127],36,2252⟩
private def a73 : State := ⟨[3967,563,3,3,3,127],36,3968⟩
private def a74 : State := ⟨[761,563,3,3,31],30,762⟩
private def a75 : State := ⟨[991,761,563,3,3],35,992⟩
private def a76 : State := ⟨[8191,991,761,563,3,3],48,8192⟩
private def a77 : State := ⟨[6143,991,761,563,3],46,6144⟩
private def a78 : State := ⟨[1151,991,761,563],42,1152⟩
private def a79 : State := ⟨[2251,991,761,3,3],37,2252⟩
private def a80 : State := ⟨[8191,2251,991,761,3,3],50,8192⟩
private def a81 : State := ⟨[6143,2251,991,761,3],48,6144⟩
private def a82 : State := ⟨[8191,6143,2251,991,761,3],61,8192⟩
private def a83 : State := ⟨[36527,6143,2251,991],52,36528⟩
private def a84 : State := ⟨[7927,6143,2251,761,3],51,7928⟩
private def a85 : State := ⟨[8191,7927,6143,2251,761,3],64,8192⟩
private def a86 : State := ⟨[131071,8191,7927,6143,2251,761,3],81,131072⟩
private def a87 : State := ⟨[36527,8191,7927,6143,2251],68,36528⟩
private def a88 : State := ⟨[72031,8191,7927,6143,761,3],69,72032⟩
private def a89 : State := ⟨[27011,8191,7927,6143,761],66,27012⟩
private def a90 : State := ⟨[24571,8191,7927,2251,761,3],66,24572⟩
private def a91 : State := ⟨[131071,24571,8191,7927,2251,761,3],83,131072⟩
private def a92 : State := ⟨[524287,24571,8191,7927,2251,761,3],85,524288⟩
private def a93 : State := ⟨[36527,24571,8191,7927,2251],70,36528⟩
private def a94 : State := ⟨[292223,24571,8191,7927,2251],73,292224⟩
private def a95 : State := ⟨[72031,24571,8191,7927,761,3],71,72032⟩
private def a96 : State := ⟨[131071,72031,24571,8191,7927,761,3],88,131072⟩
private def a97 : State := ⟨[524287,131071,72031,24571,8191,7927,761,3],107,524288⟩
private def a98 : State := ⟨[786431,131071,72031,24571,8191,7927,761],106,786432⟩
private def a99 : State := ⟨[292223,131071,72031,24571,8191,7927],95,292224⟩
private def a100 : State := ⟨[584447,131071,72031,24571,8191,7927],96,584448⟩
private def a101 : State := ⟨[1521983,131071,72031,24571,8191,761],94,1521984⟩
private def a102 : State := ⟨[262111,131071,72031,24571,7927,761,3],93,262112⟩
private def a103 : State := ⟨[524287,262111,131071,72031,24571,7927,761,3],112,524288⟩
private def a104 : State := ⟨[786431,524287,262111,131071,72031,24571,7927,761],130,786432⟩
private def a105 : State := ⟨[584447,524287,262111,131071,72031,24571,7927],120,584448⟩
private def a106 : State := ⟨[1521983,524287,262111,131071,72031,24571,761],118,1521984⟩
private def a107 : State := ⟨[786271,524287,262111,131071,72031,7927,761,3],117,786272⟩
private def a108 : State := ⟨[1521983,786271,524287,262111,131071,72031,761],123,1521984⟩
private def a109 : State := ⟨[4194271,786271,524287,262111,72031,7927,761,3],122,4194272⟩
private def a110 : State := ⟨[1048573,786271,262111,131071,72031,7927,761,3],118,1048574⟩
private def a111 : State := ⟨[16777183,786271,262111,131071,72031,7927,761,3],122,16777184⟩
private def a112 : State := ⟨[3145721,786271,262111,131071,72031,7927,761],118,3145722⟩
private def a113 : State := ⟨[4717631,524287,262111,131071,72031,7927,761],118,4717632⟩
private def a114 : State := ⟨[4194271,524287,262111,72031,24571,7927,761,3],117,4194272⟩
private def a115 : State := ⟨[1048573,262111,131071,72031,24571,7927,761,3],113,1048574⟩
private def a116 : State := ⟨[3145721,262111,131071,72031,24571,7927,761],113,3145722⟩
private def a117 : State := ⟨[786431,262111,131071,72031,24571,7927,761],111,786432⟩
private def a118 : State := ⟨[292223,262111,131071,72031,24571,7927],100,292224⟩
private def a119 : State := ⟨[584447,262111,131071,72031,24571,7927],101,584448⟩
private def a120 : State := ⟨[1521983,262111,131071,72031,24571,761],99,1521984⟩
private def a121 : State := ⟨[786271,262111,131071,72031,7927,761,3],98,786272⟩
private def a122 : State := ⟨[4194271,262111,72031,24571,7927,761,3],98,4194272⟩
private def a123 : State := ⟨[524221,131071,72031,24571,7927,761,3],94,524222⟩
private def a124 : State := ⟨[1048447,131071,72031,24571,7927,761,3],95,1048448⟩
private def a125 : State := ⟨[196583,131071,72031,24571,7927,761],91,196584⟩
private def a126 : State := ⟨[786271,131071,72031,8191,7927,761,3],93,786272⟩
private def a127 : State := ⟨[144061,131071,24571,8191,7927,761,3],89,144062⟩
private def a128 : State := ⟨[524287,72031,24571,8191,7927,761,3],90,524288⟩
private def a129 : State := ⟨[786431,72031,24571,8191,7927,761],89,786432⟩
private def a130 : State := ⟨[292223,72031,24571,8191,7927],78,292224⟩
private def a131 : State := ⟨[584447,72031,24571,8191,7927],79,584448⟩
private def a132 : State := ⟨[262111,72031,24571,7927,761,3],76,262112⟩
private def a133 : State := ⟨[196583,72031,24571,7927,761],74,196584⟩
private def a134 : State := ⟨[786271,72031,8191,7927,761,3],76,786272⟩
private def a135 : State := ⟨[144061,24571,8191,7927,761,3],72,144062⟩
private def a136 : State := ⟨[524287,144061,24571,8191,7927,761,3],91,524288⟩
private def a137 : State := ⟨[786431,144061,24571,8191,7927,761],90,786432⟩
private def a138 : State := ⟨[292223,144061,24571,8191,7927],79,292224⟩
private def a139 : State := ⟨[584447,144061,24571,8191,7927],80,584448⟩
private def a140 : State := ⟨[1521983,144061,24571,8191,761],78,1521984⟩
private def a141 : State := ⟨[262111,144061,24571,7927,761,3],77,262112⟩
private def a142 : State := ⟨[524287,262111,144061,24571,7927,761,3],96,524288⟩
private def a143 : State := ⟨[786431,262111,144061,24571,7927,761],95,786432⟩
private def a144 : State := ⟨[292223,262111,144061,24571,7927],84,292224⟩
private def a145 : State := ⟨[584447,262111,144061,24571,7927],85,584448⟩
private def a146 : State := ⟨[1521983,262111,144061,24571,761],83,1521984⟩
private def a147 : State := ⟨[786271,262111,144061,7927,761,3],82,786272⟩
private def a148 : State := ⟨[524221,144061,24571,7927,761,3],78,524222⟩
private def a149 : State := ⟨[1048447,144061,24571,7927,761,3],79,1048448⟩
private def a150 : State := ⟨[196583,144061,24571,7927,761],75,196584⟩
private def a151 : State := ⟨[786271,144061,8191,7927,761,3],77,786272⟩
private def a152 : State := ⟨[262111,24571,7927,2251,761,3],71,262112⟩
private def a153 : State := ⟨[196583,24571,7927,2251,761],69,196584⟩
private def a154 : State := ⟨[36857,8191,7927,2251,761],65,36858⟩
private def a155 : State := ⟨[16381,7927,6143,2251,761,3],65,16382⟩
private def a156 : State := ⟨[196583,7927,6143,2251,761],67,196584⟩
private def a157 : State := ⟨[36527,7927,6143,2251],55,36528⟩
private def a158 : State := ⟨[72031,7927,6143,761,3],56,72032⟩
private def a159 : State := ⟨[27011,7927,6143,761],53,27012⟩
private def a160 : State := ⟨[24571,7927,2251,761,3],53,24572⟩
private def a161 : State := ⟨[36857,7927,2251,761],52,36858⟩
private def a162 : State := ⟨[27011,6143,991,761],50,27012⟩
private def a163 : State := ⟨[24571,2251,991,761,3],50,24572⟩
private def a164 : State := ⟨[36857,2251,991,761],49,36858⟩
private def a165 : State := ⟨[13697,2251,991],38,13698⟩
private def a166 : State := ⟨[7927,2251,761,3,3],40,7928⟩
private def a167 : State := ⟨[17837,2251,761],38,17838⟩
private def a168 : State := ⟨[27011,991,761,3],39,27012⟩
private def a169 : State := ⟨[9007,991,761,3,3],39,9008⟩
private def a170 : State := ⟨[10133,991,761],36,10134⟩
private def a171 : State := ⟨[13697,991,563],36,13698⟩
private def a172 : State := ⟨[7927,761,563,3,3],38,7928⟩
private def a173 : State := ⟨[3967,761,563,3,3],37,3968⟩
private def a174 : State := ⟨[6143,761,563,3,31],41,6144⟩
private def a175 : State := ⟨[1487,761,563,3],34,1488⟩
private def a176 : State := ⟨[1151,761,563,31],37,1152⟩
private def a177 : State := ⟨[8191,1151,761,563,31],50,8192⟩
private def a178 : State := ⟨[3967,1151,761,563],44,3968⟩
private def a179 : State := ⟨[2251,1151,761,31],39,2252⟩
private def a180 : State := ⟨[8191,2251,1151,761,31],52,8192⟩
private def a181 : State := ⟨[3967,2251,1151,761],46,3968⟩
private def a182 : State := ⟨[8191,3967,2251,1151,761],59,8192⟩
private def a183 : State := ⟨[4603,3967,2251,761],48,4604⟩
private def a184 : State := ⟨[8191,4603,3967,2251,761],61,8192⟩
private def a185 : State := ⟨[72031,4603,3967,761],53,72032⟩
private def a186 : State := ⟨[7933,4603,2251,761],49,7934⟩
private def a187 : State := ⟨[7933,2251,1151,761],47,7934⟩
private def a188 : State := ⟨[4603,2251,761,31],41,4604⟩
private def a189 : State := ⟨[9007,1151,761,31],41,9008⟩
private def a190 : State := ⟨[4603,761,563,31],39,4604⟩
private def a191 : State := ⟨[4463,761,563],34,4464⟩
private def a192 : State := ⟨[2251,761,3,3,31],32,2252⟩
private def a193 : State := ⟨[1523,563,3,3,31],31,1524⟩
private def a194 : State := ⟨[743,563,3,3,127],32,744⟩
private def a195 : State := ⟨[6143,743,563,3,127],43,6144⟩
private def a196 : State := ⟨[761,743,563,3],33,762⟩
private def a197 : State := ⟨[8191,761,743,563,3],46,8192⟩
private def a198 : State := ⟨[6143,761,743,563],44,6144⟩
private def a199 : State := ⟨[8191,6143,761,743,563],57,8192⟩
private def a200 : State := ⟨[9007,8191,6143,761,743],61,9008⟩
private def a201 : State := ⟨[11887,9007,8191,6143,761],65,11888⟩
private def a202 : State := ⟨[24571,11887,9007,8191,761],67,24572⟩
private def a203 : State := ⟨[16381,11887,9007,6143,761],66,16382⟩
private def a204 : State := ⟨[18013,11887,8191,6143,761],66,18014⟩
private def a205 : State := ⟨[131071,18013,11887,8191,6143,761],83,131072⟩
private def a206 : State := ⟨[24571,18013,11887,8191,761],68,24572⟩
private def a207 : State := ⟨[131071,24571,18013,11887,8191,761],85,131072⟩
private def a208 : State := ⟨[524287,131071,24571,18013,11887,8191,761],104,524288⟩
private def a209 : State := ⟨[262111,131071,24571,18013,11887,761],90,262112⟩
private def a210 : State := ⟨[1048447,131071,24571,18013,11887,761],92,1048448⟩
private def a211 : State := ⟨[380383,131071,24571,18013,8191,761],90,380384⟩
private def a212 : State := ⟨[786271,131071,18013,11887,8191,761],90,786272⟩
private def a213 : State := ⟨[524287,24571,18013,11887,8191,761],87,524288⟩
private def a214 : State := ⟨[262111,24571,18013,11887,761],73,262112⟩
private def a215 : State := ⟨[1048447,24571,18013,11887,761],75,1048448⟩
private def a216 : State := ⟨[380383,24571,18013,8191,761],73,380384⟩
private def a217 : State := ⟨[144103,24571,11887,8191,761],71,144104⟩
private def a218 : State := ⟨[786271,18013,11887,8191,761],73,786272⟩
private def a219 : State := ⟨[23773,18013,8191,6143,761],67,23774⟩
private def a220 : State := ⟨[131071,23773,18013,8191,6143,761],84,131072⟩
private def a221 : State := ⟨[524287,131071,23773,18013,8191,6143,761],103,524288⟩
private def a222 : State := ⟨[1572607,131071,23773,18013,8191,761],92,1572608⟩
private def a223 : State := ⟨[1048447,131071,23773,18013,6143,761],91,1048448⟩
private def a224 : State := ⟨[3042943,131071,18013,8191,6143,761],91,3042944⟩
private def a225 : State := ⟨[4194271,23773,18013,8191,6143,761],89,4194272⟩
private def a226 : State := ⟨[524287,23773,18013,8191,6143,761],86,524288⟩
private def a227 : State := ⟨[262111,23773,18013,6143,761],72,262112⟩
private def a228 : State := ⟨[1048447,23773,18013,6143,761],74,1048448⟩
private def a229 : State := ⟨[144103,23773,8191,6143,761],70,144104⟩
private def a230 : State := ⟨[144103,11887,8191,6143,761],69,144104⟩
private def a231 : State := ⟨[23773,9007,8191,6143,761],66,23774⟩
private def a232 : State := ⟨[24571,9007,8191,761,743],63,24572⟩
private def a233 : State := ⟨[16381,9007,6143,761,743],62,16382⟩
private def a234 : State := ⟨[18013,8191,6143,761,743],62,18014⟩
private def a235 : State := ⟨[11887,8191,6143,761,563],61,11888⟩
private def a236 : State := ⟨[24571,8191,761,743,563],59,24572⟩
private def a237 : State := ⟨[16381,6143,761,743,563],58,16382⟩
private def a238 : State := ⟨[9007,6143,761,743],48,9008⟩
private def a239 : State := ⟨[11887,6143,761,563],48,11888⟩
private def a240 : State := ⟨[24571,761,743,563],46,24572⟩
private def a241 : State := ⟨[2251,761,743,3],35,2252⟩
private def a242 : State := ⟨[8191,2251,761,743,3],48,8192⟩
private def a243 : State := ⟨[131071,8191,2251,761,743,3],65,131072⟩
private def a244 : State := ⟨[524287,131071,8191,2251,761,743,3],84,524288⟩
private def a245 : State := ⟨[786431,131071,8191,2251,761,743],83,786432⟩
private def a246 : State := ⟨[190207,131071,8191,2251,761,3],73,190208⟩
private def a247 : State := ⟨[524287,190207,131071,8191,2251,761,3],92,524288⟩
private def a248 : State := ⟨[786431,190207,131071,8191,2251,761],91,786432⟩
private def a249 : State := ⟨[292223,190207,131071,8191,2251],80,292224⟩
private def a250 : State := ⟨[584447,190207,131071,8191,2251],81,584448⟩
private def a251 : State := ⟨[262111,190207,131071,2251,761,3],78,262112⟩
private def a252 : State := ⟨[1048447,190207,131071,2251,761,3],80,1048448⟩
private def a253 : State := ⟨[196583,190207,131071,2251,761],76,196584⟩
private def a254 : State := ⟨[1141241,131071,8191,2251,761],74,1141242⟩
private def a255 : State := ⟨[292223,131071,8191,2251,743],72,292224⟩
private def a256 : State := ⟨[584447,131071,8191,2251,743],73,584448⟩
private def a257 : State := ⟨[262111,131071,2251,761,743,3],70,262112⟩
private def a258 : State := ⟨[1048447,131071,2251,761,743,3],72,1048448⟩
private def a259 : State := ⟨[196583,131071,2251,761,743],68,196584⟩
private def a260 : State := ⟨[524287,8191,2251,761,743,3],67,524288⟩
private def a261 : State := ⟨[190207,8191,2251,761,3],56,190208⟩
private def a262 : State := ⟨[71327,8191,2251,761],53,71328⟩
private def a263 : State := ⟨[292223,8191,2251,743],55,292224⟩
private def a264 : State := ⟨[584447,8191,2251,743],56,584448⟩
private def a265 : State := ⟨[72031,8191,761,743,3],53,72032⟩
private def a266 : State := ⟨[131071,72031,8191,761,743,3],70,131072⟩
private def a267 : State := ⟨[524287,72031,8191,761,743,3],72,524288⟩
private def a268 : State := ⟨[786431,72031,8191,761,743],71,786432⟩
private def a269 : State := ⟨[190207,72031,8191,761,3],61,190208⟩
private def a270 : State := ⟨[292223,72031,8191,743],60,292224⟩
private def a271 : State := ⟨[584447,72031,8191,743],61,584448⟩
private def a272 : State := ⟨[262111,72031,761,743,3],58,262112⟩
private def a273 : State := ⟨[1048447,72031,761,743,3],60,1048448⟩
private def a274 : State := ⟨[196583,72031,761,743],56,196584⟩
private def a275 : State := ⟨[144061,8191,761,743,3],54,144062⟩
private def a276 : State := ⟨[262111,2251,761,743,3],53,262112⟩
private def a277 : State := ⟨[196583,2251,761,743],51,196584⟩
private def a278 : State := ⟨[11887,2251,761,3],39,11888⟩
private def a279 : State := ⟨[71327,2251,761],40,71328⟩
private def a280 : State := ⟨[36527,2251,743],39,36528⟩
private def a281 : State := ⟨[72031,761,743,3],40,72032⟩
private def a282 : State := ⟨[27011,761,743],37,27012⟩
private def a283 : State := ⟨[9007,761,743,3],37,9008⟩
private def a284 : State := ⟨[2971,761,563,3],35,2972⟩
private def a285 : State := ⟨[8191,2971,761,563,3],48,8192⟩
private def a286 : State := ⟨[9007,8191,2971,761,3],52,9008⟩
private def a287 : State := ⟨[131071,9007,8191,2971,761,3],69,131072⟩
private def a288 : State := ⟨[524287,131071,9007,8191,2971,761,3],88,524288⟩
private def a289 : State := ⟨[786431,131071,9007,8191,2971,761],87,786432⟩
private def a290 : State := ⟨[292223,131071,9007,8191,2971],76,292224⟩
private def a291 : State := ⟨[584447,131071,9007,8191,2971],77,584448⟩
private def a292 : State := ⟨[380287,131071,9007,8191,761,3],76,380288⟩
private def a293 : State := ⟨[142607,131071,9007,8191,761],73,142608⟩
private def a294 : State := ⟨[1140863,131071,9007,8191,761],76,1140864⟩
private def a295 : State := ⟨[262111,131071,9007,2971,761,3],74,262112⟩
private def a296 : State := ⟨[1048447,131071,9007,2971,761,3],76,1048448⟩
private def a297 : State := ⟨[196583,131071,9007,2971,761],72,196584⟩
private def a298 : State := ⟨[524287,9007,8191,2971,761,3],71,524288⟩
private def a299 : State := ⟨[292223,9007,8191,2971],59,292224⟩
private def a300 : State := ⟨[584447,9007,8191,2971],60,584448⟩
private def a301 : State := ⟨[95071,9007,8191,761,3],57,95072⟩
private def a302 : State := ⟨[131071,95071,9007,8191,761,3],74,131072⟩
private def a303 : State := ⟨[524287,95071,9007,8191,761,3],76,524288⟩
private def a304 : State := ⟨[786431,95071,9007,8191,761],75,786432⟩
private def a305 : State := ⟨[292223,95071,9007,8191],64,292224⟩
private def a306 : State := ⟨[584447,95071,9007,8191],65,584448⟩
private def a307 : State := ⟨[262111,95071,9007,761,3],62,262112⟩
private def a308 : State := ⟨[1048447,95071,9007,761,3],64,1048448⟩
private def a309 : State := ⟨[196583,95071,9007,761],60,196584⟩
private def a310 : State := ⟨[760567,9007,8191,761,3],60,760568⟩
private def a311 : State := ⟨[1140851,9007,8191,761],59,1140852⟩
private def a312 : State := ⟨[380287,9007,8191,761,3],59,380288⟩
private def a313 : State := ⟨[142607,9007,8191,761],56,142608⟩
private def a314 : State := ⟨[262111,9007,2971,761,3],57,262112⟩
private def a315 : State := ⟨[196583,9007,2971,761],55,196584⟩
private def a316 : State := ⟨[36527,8191,2971,563],52,36528⟩
private def a317 : State := ⟨[23767,8191,761,563,3],51,23768⟩
private def a318 : State := ⟨[95071,8191,761,563,3],53,95072⟩
private def a319 : State := ⟨[16381,2971,761,563,3],49,16382⟩
private def a320 : State := ⟨[6143,2971,761,563],46,6144⟩
private def a321 : State := ⟨[9007,2971,761,3],39,9008⟩
private def a322 : State := ⟨[36527,2971,563],39,36528⟩
private def a323 : State := ⟨[23767,761,563,3],38,23768⟩
private def a324 : State := ⟨[11887,761,563,3],37,11888⟩
private def a325 : State := ⟨[4457,761,563],34,4458⟩
private def a326 : State := ⟨[8191,4457,761,563],47,8192⟩
private def a327 : State := ⟨[9007,8191,4457,761],51,9008⟩
private def a328 : State := ⟨[17827,9007,8191,761],53,17828⟩
private def a329 : State := ⟨[16381,9007,4457,761],52,16382⟩
private def a330 : State := ⟨[18013,8191,4457,761],52,18014⟩
private def a331 : State := ⟨[17827,8191,761,563],49,17828⟩
private def a332 : State := ⟨[16381,4457,761,563],48,16382⟩
private def a333 : State := ⟨[9007,4457,761],38,9008⟩
private def a334 : State := ⟨[17827,761,563],36,17828⟩
private def a335 : State := ⟨[1523,743,563,3],34,1524⟩
private def a336 : State := ⟨[8191,1523,743,563,3],47,8192⟩
private def a337 : State := ⟨[6143,1523,743,563],45,6144⟩
private def a338 : State := ⟨[2251,1523,743,3],36,2252⟩
private def a339 : State := ⟨[8191,2251,1523,743,3],49,8192⟩
private def a340 : State := ⟨[6143,2251,1523,743],47,6144⟩
private def a341 : State := ⟨[2971,2251,1523,3],38,2972⟩
private def a342 : State := ⟨[8191,2971,2251,1523,3],51,8192⟩
private def a343 : State := ⟨[6143,2971,2251,1523],49,6144⟩
private def a344 : State := ⟨[6091,2971,2251,3],40,6092⟩
private def a345 : State := ⟨[8191,6091,2971,2251,3],53,8192⟩
private def a346 : State := ⟨[6143,6091,2971,2251],51,6144⟩
private def a347 : State := ⟨[8191,6143,6091,2971,2251],64,8192⟩
private def a348 : State := ⟨[131071,8191,6143,6091,2971,2251],81,131072⟩
private def a349 : State := ⟨[524287,131071,8191,6143,6091,2971,2251],100,524288⟩
private def a350 : State := ⟨[380287,131071,8191,6143,6091,2251],88,380288⟩
private def a351 : State := ⟨[194911,131071,8191,6143,2971,2251],86,194912⟩
private def a352 : State := ⟨[524287,194911,131071,8191,6143,2971,2251],105,524288⟩
private def a353 : State := ⟨[380287,194911,131071,8191,6143,2251],93,380288⟩
private def a354 : State := ⟨[1572607,194911,131071,8191,2971,2251],94,1572608⟩
private def a355 : State := ⟨[1048447,194911,131071,6143,2971,2251],93,1048448⟩
private def a356 : State := ⟨[4194271,194911,8191,6143,2971,2251],91,4194272⟩
private def a357 : State := ⟨[1572607,131071,8191,6091,2971,2251],89,1572608⟩
private def a358 : State := ⟨[262111,131071,6143,6091,2971,2251],86,262112⟩
private def a359 : State := ⟨[524287,262111,131071,6143,6091,2971,2251],105,524288⟩
private def a360 : State := ⟨[380287,262111,131071,6143,6091,2251],93,380288⟩
private def a361 : State := ⟨[1572607,262111,131071,6091,2971,2251],94,1572608⟩
private def a362 : State := ⟨[524221,131071,6143,6091,2971,2251],87,524222⟩
private def a363 : State := ⟨[1048447,131071,6143,6091,2971,2251],88,1048448⟩
private def a364 : State := ⟨[524287,8191,6143,6091,2971,2251],83,524288⟩
private def a365 : State := ⟨[72031,8191,6143,6091,2971],69,72032⟩
private def a366 : State := ⟨[95071,8191,6143,6091,2251],69,95072⟩
private def a367 : State := ⟨[380287,8191,6143,6091,2251],71,380288⟩
private def a368 : State := ⟨[194911,8191,6143,2971,2251],69,194912⟩
private def a369 : State := ⟨[262111,6143,6091,2971,2251],69,262112⟩
private def a370 : State := ⟨[72031,6143,6091,2971],56,72032⟩
private def a371 : State := ⟨[23767,6143,6091,2251],54,23768⟩
private def a372 : State := ⟨[24571,6091,2971,2251],53,24572⟩
private def a373 : State := ⟨[27011,6091,2971],42,27012⟩
private def a374 : State := ⟨[23767,6091,2251,3],43,23768⟩
private def a375 : State := ⟨[9137,2971,2251],39,9138⟩
private def a376 : State := ⟨[23767,2251,1523,3],41,23768⟩
private def a377 : State := ⟨[11887,2251,1523,3],40,11888⟩
private def a378 : State := ⟨[4457,2251,1523],37,4458⟩
private def a379 : State := ⟨[6091,2251,743,3],38,6092⟩
private def a380 : State := ⟨[9137,2251,743],37,9138⟩
private def a381 : State := ⟨[9007,1523,743,3],38,9008⟩
private def a382 : State := ⟨[2971,1523,563,3],36,2972⟩
private def a383 : State := ⟨[4457,1523,563],35,4458⟩
private def a384 : State := ⟨[6091,743,563,3],36,6092⟩
private def a385 : State := ⟨[9137,743,563],35,9138⟩
private def a386 : State := ⟨[1151,743,563,127],39,1152⟩
private def a387 : State := ⟨[8191,1151,743,563,127],52,8192⟩
private def a388 : State := ⟨[2251,1151,743,127],41,2252⟩
private def a389 : State := ⟨[8191,2251,1151,743,127],54,8192⟩
private def a390 : State := ⟨[2971,2251,1151,127],43,2972⟩
private def a391 : State := ⟨[11887,2251,1151,127],45,11888⟩
private def a392 : State := ⟨[4603,2251,743,127],43,4604⟩
private def a393 : State := ⟨[9007,1151,743,127],43,9008⟩
private def a394 : State := ⟨[2971,1151,563,127],41,2972⟩
private def a395 : State := ⟨[4603,743,563,127],41,4604⟩
private def a396 : State := ⟨[2251,743,3,3,127],34,2252⟩
private def a397 : State := ⟨[2971,563,3,3,127],34,2972⟩
private def a398 : State := ⟨[4457,563,3,127],33,4458⟩
private def a399 : State := ⟨[1487,563,3,3,127],33,1488⟩
private def a400 : State := ⟨[1151,563,3,31,127],36,1152⟩
private def a401 : State := ⟨[4463,563,3,127],33,4464⟩
private def a402 : State := ⟨[863,563,31,127],34,864⟩
private def a403 : State := ⟨[3347,563,127],31,3348⟩
private def a404 : State := ⟨[2251,3,3,3,31,127],31,2252⟩
private def a405 : State := ⟨[743,3,3,3,47,127],30,744⟩
private def a406 : State := ⟨[751,743,3,3,3,127],34,752⟩
private def a407 : State := ⟨[6143,751,743,3,3,127],45,6144⟩
private def a408 : State := ⟨[761,751,743,3,3],35,762⟩
private def a409 : State := ⟨[1523,751,743,3,3],36,1524⟩
private def a410 : State := ⟨[1151,751,743,3,127],41,1152⟩
private def a411 : State := ⟨[8191,1151,751,743,3,127],54,8192⟩
private def a412 : State := ⟨[6143,1151,751,743,127],52,6144⟩
private def a413 : State := ⟨[1523,1151,751,743],43,1524⟩
private def a414 : State := ⟨[8191,1523,1151,751,743],56,8192⟩
private def a415 : State := ⟨[2971,1523,1151,751],45,2972⟩
private def a416 : State := ⟨[8191,2971,1523,1151,751],58,8192⟩
private def a417 : State := ⟨[6007,2971,1523,1151],48,6008⟩
private def a418 : State := ⟨[4603,2971,1523,751],47,4604⟩
private def a419 : State := ⟨[6091,2971,1151,751],47,6092⟩
private def a420 : State := ⟨[23767,1523,1151,751],48,23768⟩
private def a421 : State := ⟨[11887,1523,1151,751],47,11888⟩
private def a422 : State := ⟨[6007,1523,1151,743],46,6008⟩
private def a423 : State := ⟨[4603,1523,751,743],45,4604⟩
private def a424 : State := ⟨[6091,1151,751,743],45,6092⟩
private def a425 : State := ⟨[2971,1151,751,3,127],43,2972⟩
private def a426 : State := ⟨[4457,1151,751,127],42,4458⟩
private def a427 : State := ⟨[6007,1151,743,3,127],44,6008⟩
private def a428 : State := ⟨[9011,1151,743,127],43,9012⟩
private def a429 : State := ⟨[4603,751,743,3,127],43,4604⟩
private def a430 : State := ⟨[863,751,743,127],39,864⟩
private def a431 : State := ⟨[2971,751,3,3,3,127],36,2972⟩
private def a432 : State := ⟨[4457,751,3,3,127],35,4458⟩
private def a433 : State := ⟨[6007,743,3,3,3,127],37,6008⟩
private def a434 : State := ⟨[761,743,3,3,47],31,762⟩
private def a435 : State := ⟨[1523,743,3,3,47],32,1524⟩
private def a436 : State := ⟨[1151,743,3,47,127],37,1152⟩
private def a437 : State := ⟨[863,743,47,127],35,864⟩
private def a438 : State := ⟨[2971,3,3,3,47,127],32,2972⟩
private def a439 : State := ⟨[1487,3,3,3,47,127],31,1488⟩
private def a440 : State := ⟨[1151,3,3,31,47,127],34,1152⟩
private def a441 : State := ⟨[557,3,3,47,127],28,558⟩
private def a442 : State := ⟨[751,557,3,3,127],32,752⟩
private def a443 : State := ⟨[761,557,3,47],29,762⟩
private def a444 : State := ⟨[1523,557,3,47],30,1524⟩
private def a445 : State := ⟨[563,557,3,127],30,564⟩
private def a446 : State := ⟨[1151,557,47,127],35,1152⟩
private def a447 : State := ⟨[431,3,31,47,127],31,432⟩
private def a448 : State := ⟨[751,431,3,31,127],35,752⟩
private def a449 : State := ⟨[8191,751,431,3,31,127],48,8192⟩
private def a450 : State := ⟨[991,751,431,3,127],40,992⟩
private def a451 : State := ⟨[8191,991,751,431,3,127],53,8192⟩
private def a452 : State := ⟨[6143,991,751,431,127],51,6144⟩
private def a453 : State := ⟨[8191,6143,991,751,431,127],64,8192⟩
private def a454 : State := ⟨[131071,8191,6143,991,751,431,127],81,131072⟩
private def a455 : State := ⟨[27583,8191,6143,991,751,127],70,27584⟩
private def a456 : State := ⟨[190753,8191,6143,991,431],65,190754⟩
private def a457 : State := ⟨[24571,8191,991,751,431,127],66,24572⟩
private def a458 : State := ⟨[131071,24571,8191,991,751,431,127],83,131072⟩
private def a459 : State := ⟨[27583,24571,8191,991,751,127],72,27584⟩
private def a460 : State := ⟨[524287,27583,24571,8191,991,751,127],91,524288⟩
private def a461 : State := ⟨[2029567,27583,24571,8191,751,127],83,2029568⟩
private def a462 : State := ⟨[1488481,27583,24571,8191,127],73,1488482⟩
private def a463 : State := ⟨[1048447,27583,24571,991,751,127],79,1048448⟩
private def a464 : State := ⟨[786271,27583,8191,991,751,127],77,786272⟩
private def a465 : State := ⟨[3530623,24571,8191,991,751,127],79,3530624⟩
private def a466 : State := ⟨[218947,24571,8191,991,751],68,218948⟩
private def a467 : State := ⟨[190753,24571,8191,991,431],67,190754⟩
private def a468 : State := ⟨[262111,24571,991,751,431,127],71,262112⟩
private def a469 : State := ⟨[16381,6143,991,751,431,127],65,16382⟩
private def a470 : State := ⟨[27583,6143,991,751,127],57,27584⟩
private def a471 : State := ⟨[7927,6143,751,431,127],54,7928⟩
private def a472 : State := ⟨[24571,991,751,431,127],53,24572⟩
private def a473 : State := ⟨[27583,991,751,3,127],46,27584⟩
private def a474 : State := ⟨[5171,991,751,127],42,5172⟩
private def a475 : State := ⟨[10343,991,751,127],43,10344⟩
private def a476 : State := ⟨[6007,991,431,3,127],43,6008⟩
private def a477 : State := ⟨[8191,6007,991,431,3,127],56,8192⟩
private def a478 : State := ⟨[131071,8191,6007,991,431,3,127],73,131072⟩
private def a479 : State := ⟨[48767,8191,6007,991,431],63,48768⟩
private def a480 : State := ⟨[195071,8191,6007,991,431],65,195072⟩
private def a481 : State := ⟨[27583,8191,6007,991,3,127],62,27584⟩
private def a482 : State := ⟨[190271,8191,6007,431,127],62,190272⟩
private def a483 : State := ⟨[144167,8191,991,431,127],59,144168⟩
private def a484 : State := ⟨[16381,6007,991,431,3,127],57,16382⟩
private def a485 : State := ⟨[131071,16381,6007,991,431,3,127],74,131072⟩
private def a486 : State := ⟨[524287,131071,16381,6007,991,431,3,127],93,524288⟩
private def a487 : State := ⟨[786431,131071,16381,6007,991,431,127],92,786432⟩
private def a488 : State := ⟨[195071,131071,16381,6007,991,431],83,195072⟩
private def a489 : State := ⟨[780287,131071,16381,6007,991,431],85,780288⟩
private def a490 : State := ⟨[218947,131071,16381,6007,991,3],76,218948⟩
private def a491 : State := ⟨[524287,218947,131071,16381,6007,991,3],95,524288⟩
private def a492 : State := ⟨[786431,524287,218947,131071,16381,6007,991],113,786432⟩
private def a493 : State := ⟨[2029567,524287,218947,131071,16381,6007,3],106,2029568⟩
private def a494 : State := ⟨[761087,524287,218947,131071,16381,6007],103,761088⟩
private def a495 : State := ⟨[1153343,524287,218947,131071,16381,991],101,1153344⟩
private def a496 : State := ⟨[4194271,524287,218947,16381,6007,991,3],100,4194272⟩
private def a497 : State := ⟨[7006303,524287,131071,16381,6007,991,3],100,7006304⟩
private def a498 : State := ⟨[1048573,218947,131071,16381,6007,991,3],96,1048574⟩
private def a499 : State := ⟨[3145721,218947,131071,16381,6007,991],96,3145722⟩
private def a500 : State := ⟨[786431,218947,131071,16381,6007,991],94,786432⟩
private def a501 : State := ⟨[2029567,218947,131071,16381,6007,3],87,2029568⟩
private def a502 : State := ⟨[761087,218947,131071,16381,6007],84,761088⟩
private def a503 : State := ⟨[576671,218947,131071,16381,991],81,576672⟩
private def a504 : State := ⟨[1153343,218947,131071,16381,991],82,1153344⟩
private def a505 : State := ⟨[393143,218947,131071,6007,991],79,393144⟩
private def a506 : State := ⟨[4194271,218947,16381,6007,991,3],81,4194272⟩
private def a507 : State := ⟨[328421,131071,16381,6007,991],75,328422⟩
private def a508 : State := ⟨[2029567,131071,16381,6007,431,3,127],85,2029568⟩
private def a509 : State := ⟨[190271,131071,16381,6007,431,127],80,190272⟩
private def a510 : State := ⟨[761087,131071,16381,6007,431,127],82,761088⟩
private def a511 : State := ⟨[144167,131071,16381,991,431,127],77,144168⟩
private def a512 : State := ⟨[576671,131071,16381,991,431,127],79,576672⟩
private def a513 : State := ⟨[1153343,131071,16381,991,431,127],80,1153344⟩
private def a514 : State := ⟨[393143,131071,6007,991,431,127],77,393144⟩
private def a515 : State := ⟨[524287,16381,6007,991,431,3,127],76,524288⟩
private def a516 : State := ⟨[786431,16381,6007,991,431,127],75,786432⟩
private def a517 : State := ⟨[195071,16381,6007,991,431],66,195072⟩
private def a518 : State := ⟨[780287,16381,6007,991,431],68,780288⟩
private def a519 : State := ⟨[218947,16381,6007,991,3],59,218948⟩
private def a520 : State := ⟨[328421,16381,6007,991],58,328422⟩
private def a521 : State := ⟨[190271,16381,6007,431,127],63,190272⟩
private def a522 : State := ⟨[761087,16381,6007,431,127],65,761088⟩
private def a523 : State := ⟨[144167,16381,991,431,127],60,144168⟩
private def a524 : State := ⟨[576671,16381,991,431,127],62,576672⟩
private def a525 : State := ⟨[393143,6007,991,431,127],60,393144⟩
private def a526 : State := ⟨[196583,6007,991,431,127],59,196584⟩
private def a527 : State := ⟨[6143,6007,991,431,127],54,6144⟩
private def a528 : State := ⟨[48767,6007,991,431],50,48768⟩
private def a529 : State := ⟨[27583,6007,991,3,127],49,27584⟩
private def a530 : State := ⟨[10343,6007,991,127],46,10344⟩
private def a531 : State := ⟨[7927,6007,431,3,127],46,7928⟩
private def a532 : State := ⟨[9011,991,431,127],42,9012⟩
private def a533 : State := ⟨[7927,751,431,3,127],43,7928⟩
private def a534 : State := ⟨[8191,7927,751,431,3,127],56,8192⟩
private def a535 : State := ⟨[131071,8191,7927,751,431,3,127],73,131072⟩
private def a536 : State := ⟨[48767,8191,7927,751,431],63,48768⟩
private def a537 : State := ⟨[27583,8191,7927,751,3,127],62,27584⟩
private def a538 : State := ⟨[10343,8191,7927,751,127],59,10344⟩
private def a539 : State := ⟨[9011,8191,7927,431,127],58,9012⟩
private def a540 : State := ⟨[16381,7927,751,431,3,127],57,16382⟩
private def a541 : State := ⟨[131071,16381,7927,751,431,3,127],74,131072⟩
private def a542 : State := ⟨[48767,16381,7927,751,431],64,48768⟩
private def a543 : State := ⟨[195071,16381,7927,751,431],66,195072⟩
private def a544 : State := ⟨[27583,16381,7927,751,3,127],63,27584⟩
private def a545 : State := ⟨[131071,27583,16381,7927,751,3,127],80,131072⟩
private def a546 : State := ⟨[524287,131071,27583,16381,7927,751,3,127],99,524288⟩
private def a547 : State := ⟨[786431,131071,27583,16381,7927,751,127],98,786432⟩
private def a548 : State := ⟨[195071,131071,27583,16381,7927,751],89,195072⟩
private def a549 : State := ⟨[780287,131071,27583,16381,7927,751],91,780288⟩
private def a550 : State := ⟨[190753,131071,27583,16381,7927,3],81,190754⟩
private def a551 : State := ⟨[288383,131071,27583,16381,7927,127],87,288384⟩
private def a552 : State := ⟨[1144523,131071,27583,16381,7927],82,1144524⟩
private def a553 : State := ⟨[393143,131071,27583,7927,751,127],83,393144⟩
private def a554 : State := ⟨[220663,131071,16381,7927,751,3,127],83,220664⟩
private def a555 : State := ⟨[524287,27583,16381,7927,751,3,127],82,524288⟩
private def a556 : State := ⟨[786431,27583,16381,7927,751,127],81,786432⟩
private def a557 : State := ⟨[195071,27583,16381,7927,751],72,195072⟩
private def a558 : State := ⟨[780287,27583,16381,7927,751],74,780288⟩
private def a559 : State := ⟨[190753,27583,16381,7927,3],64,190754⟩
private def a560 : State := ⟨[288383,27583,16381,7927,127],70,288384⟩
private def a561 : State := ⟨[393143,27583,7927,751,127],66,393144⟩
private def a562 : State := ⟨[220663,16381,7927,751,3,127],66,220664⟩
private def a563 : State := ⟨[218947,16381,7927,751,3],59,218948⟩
private def a564 : State := ⟨[190753,16381,7927,431,3],58,190754⟩
private def a565 : State := ⟨[48767,7927,751,431],50,48768⟩
private def a566 : State := ⟨[27583,7927,751,3,127],49,27584⟩
private def a567 : State := ⟨[10343,7927,751,127],46,10344⟩
private def a568 : State := ⟨[9011,7927,431,127],45,9012⟩
private def a569 : State := ⟨[3967,751,431,3,127],42,3968⟩
private def a570 : State := ⟨[7873,751,431,3],36,7874⟩
private def a571 : State := ⟨[6143,751,431,31,127],46,6144⟩
private def a572 : State := ⟨[761,751,431,31],36,762⟩
private def a573 : State := ⟨[1523,751,431,31],37,1524⟩
private def a574 : State := ⟨[8191,1523,751,431,31],50,8192⟩
private def a575 : State := ⟨[3967,1523,751,431],44,3968⟩
private def a576 : State := ⟨[8191,3967,1523,751,431],57,8192⟩
private def a577 : State := ⟨[6007,3967,1523,431],47,6008⟩
private def a578 : State := ⟨[8191,6007,3967,1523,431],60,8192⟩
private def a579 : State := ⟨[27583,6007,3967,1523],53,27584⟩
private def a580 : State := ⟨[6091,6007,3967,431],49,6092⟩
private def a581 : State := ⟨[8191,6091,6007,3967,431],62,8192⟩
private def a582 : State := ⟨[131071,8191,6091,6007,3967,431],79,131072⟩
private def a583 : State := ⟨[524287,8191,6091,6007,3967,431],81,524288⟩
private def a584 : State := ⟨[126943,8191,6091,6007,431],67,126944⟩
private def a585 : State := ⟨[194911,8191,6007,3967,431],67,194912⟩
private def a586 : State := ⟨[262111,6091,6007,3967,431],67,262112⟩
private def a587 : State := ⟨[1048447,6091,6007,3967,431],69,1048448⟩
private def a588 : State := ⟨[27583,6091,6007,3967],55,27584⟩
private def a589 : State := ⟨[7933,6091,6007,431],50,7934⟩
private def a590 : State := ⟨[7933,6007,1523,431],48,7934⟩
private def a591 : State := ⟨[8191,7933,6007,1523,431],61,8192⟩
private def a592 : State := ⟨[131071,8191,7933,6007,1523,431],78,131072⟩
private def a593 : State := ⟨[27583,8191,7933,6007,1523],67,27584⟩
private def a594 : State := ⟨[63463,8191,6007,1523,431],64,63464⟩
private def a595 : State := ⟨[262111,7933,6007,1523,431],66,262112⟩
private def a596 : State := ⟨[27583,7933,6007,1523],54,27584⟩
private def a597 : State := ⟨[63463,6007,1523,431],51,63464⟩
private def a598 : State := ⟨[6091,3967,751,431],46,6092⟩
private def a599 : State := ⟨[8191,6091,3967,751,431],59,8192⟩
private def a600 : State := ⟨[27583,6091,3967,751],52,27584⟩
private def a601 : State := ⟨[7933,6091,751,431],47,7934⟩
private def a602 : State := ⟨[8191,7933,6091,751,431],60,8192⟩
private def a603 : State := ⟨[131071,8191,7933,6091,751,431],77,131072⟩
private def a604 : State := ⟨[27583,8191,7933,6091,751],66,27584⟩
private def a605 : State := ⟨[131071,27583,8191,7933,6091,751],83,131072⟩
private def a606 : State := ⟨[524287,131071,27583,8191,7933,6091,751],102,524288⟩
private def a607 : State := ⟨[194911,131071,27583,8191,7933,751],88,194912⟩
private def a608 : State := ⟨[524287,194911,131071,27583,8191,7933,751],107,524288⟩
private def a609 : State := ⟨[6152191,524287,194911,131071,27583,8191,7933],120,6152192⟩
private def a610 : State := ⟨[1015423,524287,194911,131071,27583,8191,751],114,1015424⟩
private def a611 : State := ⟨[1048447,524287,194911,131071,27583,7933,751],114,1048448⟩
private def a612 : State := ⟨[6152191,1048447,524287,194911,131071,27583,7933],127,6152192⟩
private def a613 : State := ⟨[3530623,1048447,524287,194911,131071,7933,751],121,3530624⟩
private def a614 : State := ⟨[4194271,1048447,524287,194911,27583,7933,751],119,4194272⟩
private def a615 : State := ⟨[1048573,1048447,194911,131071,27583,7933,751],115,1048574⟩
private def a616 : State := ⟨[16777183,1048447,194911,131071,27583,7933,751],119,16777184⟩
private def a617 : State := ⟨[2096893,524287,194911,131071,27583,7933,751],115,2096894⟩
private def a618 : State := ⟨[3530623,524287,194911,131071,8191,7933,751],114,3530624⟩
private def a619 : State := ⟨[4194271,524287,194911,27583,8191,7933,751],112,4194272⟩
private def a620 : State := ⟨[1048573,194911,131071,27583,8191,7933,751],108,1048574⟩
private def a621 : State := ⟨[1015423,194911,131071,27583,8191,751],95,1015424⟩
private def a622 : State := ⟨[262111,194911,131071,27583,7933,751],93,262112⟩
private def a623 : State := ⟨[1048447,194911,131071,27583,7933,751],95,1048448⟩
private def a624 : State := ⟨[3530623,194911,131071,8191,7933,751],95,3530624⟩
private def a625 : State := ⟨[1015423,131071,27583,8191,6091,751],90,1015424⟩
private def a626 : State := ⟨[262111,131071,27583,7933,6091,751],88,262112⟩
private def a627 : State := ⟨[524287,262111,131071,27583,7933,6091,751],107,524288⟩
private def a628 : State := ⟨[1015423,262111,131071,27583,6091,751],95,1015424⟩
private def a629 : State := ⟨[524221,131071,27583,7933,6091,751],89,524222⟩
private def a630 : State := ⟨[1048447,131071,27583,7933,6091,751],90,1048448⟩
private def a631 : State := ⟨[220663,131071,8191,7933,6091,751],86,220664⟩
private def a632 : State := ⟨[524287,220663,131071,8191,7933,6091,751],105,524288⟩
private def a633 : State := ⟨[1015423,220663,131071,8191,6091,751],93,1015424⟩
private def a634 : State := ⟨[262111,220663,131071,7933,6091,751],91,262112⟩
private def a635 : State := ⟨[1048447,220663,131071,7933,6091,751],93,1048448⟩
private def a636 : State := ⟨[524287,27583,8191,7933,6091,751],85,524288⟩
private def a637 : State := ⟨[194911,27583,8191,7933,751],71,194912⟩
private def a638 : State := ⟨[63463,27583,8191,6091,751],69,63464⟩
private def a639 : State := ⟨[262111,27583,7933,6091,751],71,262112⟩
private def a640 : State := ⟨[220663,8191,7933,6091,751],69,220664⟩
private def a641 : State := ⟨[194911,8191,7933,751,431],65,194912⟩
private def a642 : State := ⟨[63463,8191,6091,751,431],63,63464⟩
private def a643 : State := ⟨[262111,7933,6091,751,431],65,262112⟩
private def a644 : State := ⟨[27583,7933,6091,751],53,27584⟩
private def a645 : State := ⟨[63463,6091,751,431],50,63464⟩
private def a646 : State := ⟨[7933,1523,751,431],45,7934⟩
private def a647 : State := ⟨[1723,1523,751,31],39,1724⟩
private def a648 : State := ⟨[8191,1723,1523,751,31],52,8192⟩
private def a649 : State := ⟨[131071,8191,1723,1523,751,31],69,131072⟩
private def a650 : State := ⟨[524287,131071,8191,1723,1523,751,31],88,524288⟩
private def a651 : State := ⟨[253951,131071,8191,1723,1523,751],82,253952⟩
private def a652 : State := ⟨[524287,253951,131071,8191,1723,1523,751],101,524288⟩
private def a653 : State := ⟨[6152191,524287,253951,131071,8191,1723,1523],114,6152192⟩
private def a654 : State := ⟨[1048447,524287,253951,131071,1723,1523,751],108,1048448⟩
private def a655 : State := ⟨[6152191,1048447,524287,253951,131071,1723,1523],121,6152192⟩
private def a656 : State := ⟨[24952831,1048447,524287,253951,131071,1723,751],122,24952832⟩
private def a657 : State := ⟨[4194271,1048447,524287,253951,1723,1523,751],113,4194272⟩
private def a658 : State := ⟨[8126431,1048447,524287,131071,1723,1523,751],113,8126432⟩
private def a659 : State := ⟨[32505727,1048447,524287,131071,1723,1523,751],115,32505728⟩
private def a660 : State := ⟨[16777183,1048447,253951,131071,1723,1523,751],113,16777184⟩
private def a661 : State := ⟨[4194271,524287,253951,8191,1723,1523,751],106,4194272⟩
private def a662 : State := ⟨[8126431,524287,131071,8191,1723,1523,751],106,8126432⟩
private def a663 : State := ⟨[1048573,253951,131071,8191,1723,1523,751],102,1048574⟩
private def a664 : State := ⟨[6152191,1048573,253951,131071,8191,1723,1523],115,6152192⟩
private def a665 : State := ⟨[24952831,1048573,253951,131071,8191,1723,751],116,24952832⟩
private def a666 : State := ⟨[4194271,1048573,253951,8191,1723,1523,751],107,4194272⟩
private def a667 : State := ⟨[8126431,1048573,131071,8191,1723,1523,751],107,8126432⟩
private def a668 : State := ⟨[32505727,1048573,131071,8191,1723,1523,751],109,32505728⟩
private def a669 : State := ⟨[1048447,253951,131071,1723,1523,751],89,1048448⟩
private def a670 : State := ⟨[4194271,253951,8191,1723,1523,751],87,4194272⟩
private def a671 : State := ⟨[507901,131071,8191,1723,1523,751],83,507902⟩
private def a672 : State := ⟨[186247,131071,8191,1723,1523],72,186248⟩
private def a673 : State := ⟨[220543,131071,8191,1523,751,31],76,220544⟩
private def a674 : State := ⟨[262111,131071,1723,1523,751,31],74,262112⟩
private def a675 : State := ⟨[1048447,131071,1723,1523,751,31],76,1048448⟩
private def a676 : State := ⟨[524287,8191,1723,1523,751,31],71,524288⟩
private def a677 : State := ⟨[253951,8191,1723,1523,751],65,253952⟩
private def a678 : State := ⟨[186247,8191,1723,1523],55,186248⟩
private def a679 : State := ⟨[220543,8191,1523,751,31],59,220544⟩
private def a680 : State := ⟨[262111,1723,1523,751,31],57,262112⟩
private def a681 : State := ⟨[63487,1723,1523,751],50,63488⟩
private def a682 : State := ⟨[6007,1523,431,31],40,6008⟩
private def a683 : State := ⟨[6091,751,431,31],39,6092⟩
private def a684 : State := ⟨[1487,751,431,127],39,1488⟩
private def a685 : State := ⟨[1723,751,3,31,127],37,1724⟩
private def a686 : State := ⟨[8191,1723,751,3,31,127],50,8192⟩
private def a687 : State := ⟨[3967,1723,751,3,127],44,3968⟩
private def a688 : State := ⟨[8191,3967,1723,751,3,127],57,8192⟩
private def a689 : State := ⟨[6143,3967,1723,751,127],55,6144⟩
private def a690 : State := ⟨[6007,3967,1723,3,127],47,6008⟩
private def a691 : State := ⟨[8191,6007,3967,1723,3,127],60,8192⟩
private def a692 : State := ⟨[6143,6007,3967,1723,127],58,6144⟩
private def a693 : State := ⟨[10337,6007,3967,127],48,10338⟩
private def a694 : State := ⟨[7933,6007,1723,3,127],48,7934⟩
private def a695 : State := ⟨[23801,6007,1723,127],48,23802⟩
private def a696 : State := ⟨[9011,3967,1723,127],46,9012⟩
private def a697 : State := ⟨[10337,3967,751,127],45,10338⟩
private def a698 : State := ⟨[7933,1723,751,3,127],45,7934⟩
private def a699 : State := ⟨[23801,1723,751,127],45,23802⟩
private def a700 : State := ⟨[7873,1723,751,3],38,7874⟩
private def a701 : State := ⟨[6143,1723,751,31,127],48,6144⟩
private def a702 : State := ⟨[11903,1723,751,127],44,11904⟩
private def a703 : State := ⟨[6007,1723,3,31,127],40,6008⟩
private def a704 : State := ⟨[9011,1723,31,127],39,9012⟩
private def a705 : State := ⟨[10337,751,31,127],38,10338⟩
private def a706 : State := ⟨[5171,751,31,127],37,5172⟩
private def a707 : State := ⟨[6007,431,3,31,127],38,6008⟩
private def a708 : State := ⟨[9011,431,31,127],37,9012⟩
private def a709 : State := ⟨[991,431,3,47,127],36,992⟩
private def a710 : State := ⟨[3967,431,3,47,127],38,3968⟩
private def a711 : State := ⟨[761,431,31,47],32,762⟩
private def a712 : State := ⟨[1523,431,31,47],33,1524⟩
private def a713 : State := ⟨[563,431,31,127],33,564⟩
private def a714 : State := ⟨[8191,563,431,31,127],46,8192⟩
private def a715 : State := ⟨[3967,563,431,127],40,3968⟩
private def a716 : State := ⟨[7873,563,431],34,7874⟩
private def a717 : State := ⟨[1723,563,31,127],35,1724⟩
private def a718 : State := ⟨[2251,431,31,127],35,2252⟩
private def a719 : State := ⟨[9007,431,31,127],37,9008⟩
private def a720 : State := ⟨[743,431,47,127],34,744⟩
private def a721 : State := ⟨[1487,431,47,127],35,1488⟩
private def a722 : State := ⟨[1723,3,31,47,127],33,1724⟩
private def a723 : State := ⟨[5171,31,47,127],33,5172⟩
private def a724 : State := ⟨[863,3,31,47,127],32,864⟩
private def a725 : State := ⟨[3347,3,47,127],29,3348⟩
private def a726 : State := ⟨[647,31,47,127],30,648⟩
private def a727 : State := ⟨[2591,31,47,127],32,2592⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga0 : Every [a2,a3] := block [7,0,6,0,0,0,0,8,0,0,10,0,0,7,0,0,0,5,0,0,0,0,0,0,9,0,0,7,0,0,0,5,0,5,0,0,0,4,0,0,0,0,0,6,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
#print axioms ga0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga1 : Every [a6,a7] := block [0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga2 : Every [a9,a10] := block [5,0,0,3,0,5,0,4,5,0,0,4,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga3 : Every [a12] := block [4,0,3,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga4 : Every [a15] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga5 : Every [a18,a19,a20,a21] := block [4,0,5,0,0,0,4,0,6,0,3,2,0,4,0,0,4,5,0,0,0,3,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga6 : Every [a23,a24,a25,a26] := block [0,6,3,3,0,4,0,0,0,3,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga7 : Every [a27] := block [10,3,0,0,3,0,5,2,2,2,3,0,0,0,8,5,0,4,4,0,0,0,0,9,7,4,0,0,0,0,0,4,0,0,0,0,0,0,0,7,4,0,0,3,3,0,4,3,0,0,2,4,0,0,5,3,0,0,3,2,3,0,5,0,7,6,4,0,0,0,4,0,2,0,0,0,0,5,0,5,3,0,0,3,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha22 : Safe a22 := split a22 (join ga6 ga7) (by decide +kernel)
#print axioms ha22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga8 : Every [a28] := block [0] _ (by decide +kernel)
#print axioms ga8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha17 : Safe a17 := split a17 (join ga5 (join (singleton ha22) ga8)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga9 : Every [a29,a30,a31,a32,a33,a34] := block [8,0,0,0,0,7,0,0,0,0,0,0,0,0,8,8,0,0,0,0,7,0,4,4,0,0,0,0,0,7,4,0,0,6,0,3,0,0,0,2,0,0,6,0,3,0,0,0,0,0,0,0,8,7,4,0,0,4,0,0,4,0,0,0,6,0,5,2,0,0,0,0,0,0,0,0,6,0,3,3,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha16 : Safe a16 := split a16 (join (singleton ha17) ga9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga10 : Every [a35] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha14 : Safe a14 := split a14 (join ga4 (join (singleton ha16) ga10)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga11 : Every [a36,a37] := block [4,0,6,6,0,0,5,4,0,0,0,4,0,0,4,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha13 : Safe a13 := split a13 (join (singleton ha14) ga11) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga12 : Every [a38,a39] := block [0,4,6,0,0,0,9,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha11 : Safe a11 := split a11 (join ga3 (join (singleton ha13) ga12)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga13 : Every [a40,a41,a42] := block [0,5,5,0,0,3,0,0,0,9,6,4,0,0,0,0,5,0,0,0,3,0,4,0,0,0,0,6,9,9,0,0,0,0,0,8,0,0,0,0,0,0,0,0,6,5,0,0,7,6,4,0,4,3,0,0,0,3,2,3,0,0,0,0,0,0,4,4,0,0,3,5,0,0,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha8 : Safe a8 := split a8 (join ga2 (join (singleton ha11) ga13)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga14 : Every [a43,a44,a45,a46] := block [0,6,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5 : Safe a5 := split a5 (join ga1 (join (singleton ha8) ga14)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga15 : Every [a47,a48,a49,a50,a51] := block [0,0,5,0,0,0,9,0,8,0,0,0,0,7,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga16 : Every [a52,a53,a54] := block [6,0,6,5,0,5,6,0,0,6,6,0,0,0,6,0,0,0,0,0,0,6,7,0,5,0,0,0,4,0,0,0,5,3,0,5,0,7,0,0,0,0,7,0,0,0,4,0,0,0,7,0,0,0,0,0,4,4,4,3,0,0,0,0,0,0,0,0,0,0,0,3,0,0,4,0,4,3,4,0,4,0,0,0,0,0,0,0] _ (by decide +kernel)
#print axioms ga16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4 : Safe a4 := split a4 (join (singleton ha5) (join ga15 ga16)) (by decide +kernel)
#print axioms ha4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga17 : Every [a55,a56,a57,a58,a59,a60,a61] := block [5,0,0,0,3,0,7,0,7,0,0,0,0,0,6,0,0,0,0,0,0,0,6,8,0,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1 : Safe a1 := split a1 (join ga0 (join (singleton ha4) ga17)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga18 : Every [a62,a63,a64] := block [5,0,4,0,0,0,8,3,4,0,0,0,0,5,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga19 : Every [a67,a68] := block [0,7,0,0,7,0,0,0,5,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga20 : Every [a69,a70,a71,a72] := block [9,0,0,8,0,6,0,4,6,0,0,7,0,0,5,4,0,3,0,0,3,0,0,4,0,0,0,0,4,0,0,3,0,0,0,6,0,0,4,4,4,4,0,0,0,0,0,5,4,5,0,4,0,0,0,0,0,4,4,0,0,0,5,0,0,4,4,0,0,0,6,0,0,0,5,0,0,3,0,0,0,0,0,0,7,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha66 : Safe a66 := split a66 (join ga19 ga20) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga21 : Every [a73] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga22 : Every [a76,a77,a78] := block [0,5,5,0,0,0,0,4,5,7,0,0,0,0,0,0,0,0,3,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga23 : Every [a80] := block [7,0,0,0,0,5,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga24 : Every [a82,a83] := block [8,0,0,0,5,0,0,0,0,7,0,0,0,6,0,0,0,0,0,0] _ (by decide +kernel)
#print axioms ga24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga25 : Every [a86,a87,a88,a89] := block [0,5,0,5,0,0,0,0,6,6,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga26 : Every [a91,a92,a93,a94] := block [9,0,0,0,0,8,0,0,0,0,0,0,0,0,0,5,3,0,0,2,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga27 : Every [a97,a98,a99,a100,a101] := block [9,0,5,0,5,5,0,0,0,0,0,0,0,6,0,6,0,0,0,0,0,0,7,5,5,0,4,0,0,0,0,0,0,7,0,0,7,0,0,4,0,0,0,0,0,0,4,0,0,0,3,0,0,0,5,6,5,0,4,0,3,4,0,0,0,5,4,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga28 : Every [a104,a105,a106] := block [5,0,4,0,3,0,0,4,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga29 : Every [a108,a109,a110,a111] := block [6,5,5,0,4,0,0,3,0,4,0,3,0,0,0,4,0,0,0,3,0,10,0,3,7,0,0,5,0,0,0,0,6,3,0,0,5,4,3,0,0,0,5,3,3,0,3,0,0,4,4,3,0,0,0,0,0,6,0,0,4,0,0,0,0,5,0,6,0,0,7,0,6,0,0,4,0,0,4,0,3,3,0,0,0,6,0,0,0,0,0,3,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga30 : Every [a112] := block [3,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha107 : Safe a107 := split a107 (join ga29 ga30) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga31 : Every [a113,a114,a115,a116] := block [0,0,7,5,5,0,0,0,0,0,0,0,5,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha103 : Safe a103 := split a103 (join ga28 (join (singleton ha107) ga31)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga32 : Every [a117,a118,a119,a120,a121,a122,a123] := block [0,3,0,0,0,5,0,0,0,0,9,9,0,4,0,3,0,4,0,0,0,7,0,4,0,0,3,2,9,0,0,3,3,0,0,0,9,0,0,0,0,0,3,0,0,0,4,0,0,4,0,0,5,0,4,0,0,0,3,0,3,0,0,4,5,4,4,0,3,0,0,3,0,0,2,0,0] _ (by decide +kernel)
#print axioms ga32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha102 : Safe a102 := split a102 (join (singleton ha103) ga32) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga33 : Every [a124,a125,a126] := block [0,6,6,0,4,4,0,0,0,4,0,3,0,0,0,0,0,5,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga34 : Every [a127] := block [8,5,5,5,5,2,0,0,0,0,3,0,0,2,0,6,0,7,7,4,0,0,0,0,4,0,3,0,6,7,0,0,0,0,6,4,0,0,0,0,0,0,5,0,0,0,7,0,0,0,0,7,0,0,4,0,3,0,4,0,4,0,0,4,0,3,0,3,0,0,3,0,5,4,0,0,0,4,0,0,0,0,0,0,4,0,0,3,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha96 : Safe a96 := split a96 (join ga27 (join (singleton ha102) (join ga33 ga34))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga35 : Every [a128,a129,a130,a131,a132,a133,a134] := block [0,0,0,0,8,7,0,0,0,0,0,0,0,0,0,7,7,0,0,0,5,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga36 : Every [a136,a137,a138,a139,a140] := block [8,0,0,0,5,0,5,0,0,0,0,7,0,0,7,0,0,5,0,0,0,0,0,4,0,0,0,3,0,0,5,5,0,4,4,2,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga37 : Every [a142,a143,a144,a145,a146,a147] := block [10,3,2,3,0,0,7,3,0,0,0,5,3,2,0,0,0,0,0,6,0,0,0,0,0,0,3,0,0,0,5,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga38 : Every [a148] := block [9,9,5,0,3,0,0,0,0,0,5,0,7,6,8,0,4,0,0,0,0,0,6,0,0,0,3,0,0,0,0,3,0,0,6,7,0,4,0,0,0,0,5,0,0,0,0,0,0,5,6,0,0,0,0,0,0,0,0,0,0,2,0,5,2,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha141 : Safe a141 := split a141 (join ga37 ga38) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga39 : Every [a149,a150,a151] := block [0,5,5,4,3,2,0,0,3,2,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha135 : Safe a135 := split a135 (join ga36 (join (singleton ha141) ga39)) (by decide +kernel)
#print axioms ha135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha95 : Safe a95 := split a95 (join (singleton ha96) (join ga35 (singleton ha135))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga40 : Every [a152,a153] := block [0,0] _ (by decide +kernel)
#print axioms ga40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha90 : Safe a90 := split a90 (join ga26 (join (singleton ha95) ga40)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga41 : Every [a154,a155,a156] := block [5,0,5,6,0,0,0,6,0,0,0,0,0,0,0,11,8,6,0,0,4,2,0,0,4,0,0,5,5,0,4,3,2,2,4,0,0,3,0,0,3,0,5,6,0,4,0,0,4,3,0,0,0,4,3,0,0,0,2,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha85 : Safe a85 := split a85 (join ga25 (join (singleton ha90) ga41)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga42 : Every [a157,a158,a159,a160,a161] := block [0,0,0,5,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha84 : Safe a84 := split a84 (join (singleton ha85) ga42) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga43 : Every [a162,a163,a164] := block [0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha81 : Safe a81 := split a81 (join ga24 (join (singleton ha84) ga43)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga44 : Every [a165,a166,a167,a168] := block [0,6,6,0,0,0,6,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha79 : Safe a79 := split a79 (join ga23 (join (singleton ha81) ga44)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga45 : Every [a169,a170,a171,a172] := block [0,0,0,6,6,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha75 : Safe a75 := split a75 (join ga22 (join (singleton ha79) ga45)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga46 : Every [a173,a174,a175] := block [0,0,6,0,0,4,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga47 : Every [a177,a178] := block [0,6,0,0,5,0,0,4,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga48 : Every [a180] := block [0] _ (by decide +kernel)
#print axioms ga48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga49 : Every [a182] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga50 : Every [a184,a185] := block [6,0,7,6,0,5,5,0,0,4,0,0,0,5,5,5,5,4,0,3,0,5,0,4,4,2,0,0,3,0,0,0,0,3,0,0,0,0,0,5,3,0,5,4,0,3,3,0,3,0,3,0,0,0,7,4,0,4,0,0,0,4,0,3,4,0,0,0,3,3,0,0,5,0,5,0,0,4,4,0,3,3,2,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga51 : Every [a186] := block [5,0,5,4,5,5,0,4,4,0,0,0,0,0,0,0,0,4,4,3,0,0,0,4,4,4,3,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha183 : Safe a183 := split a183 (join ga50 ga51) (by decide +kernel)
#print axioms ha183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga52 : Every [a187] := block [3,5,0,0,5,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha181 : Safe a181 := split a181 (join ga49 (join (singleton ha183) ga52)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga53 : Every [a188] := block [3,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha179 : Safe a179 := split a179 (join ga48 (join (singleton ha181) ga53)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga54 : Every [a189,a190] := block [0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha176 : Safe a176 := split a176 (join ga47 (join (singleton ha179) ga54)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga55 : Every [a191,a192] := block [0,6,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha74 : Safe a74 := split a74 (join (singleton ha75) (join ga46 (join (singleton ha176) ga55))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga56 : Every [a193] := block [5,0,0,0] _ (by decide +kernel)
#print axioms ga56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga57 : Every [a195] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga58 : Every [a197] := block [5,6,6,0,5,0,4,0,3,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga59 : Every [a202,a203] := block [0,5,0,5,0,5,5,4,0,4,0,4,0,0,0,0,0,0,0,4,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga60 : Every [a205] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga61 : Every [a208] := block [6,5,0,4,0,3,0,0,5,6,0,5,0,0,9,0,0,5,0,5,0,0,4,4,0,0,0,0,6,0,0,0,0,0,0,9,5,0,0,0,0,4,5,0,0,4,0,0,0,7,5,3,0,0,3,0,0,0,0,6,6,3,0,2,3,0,0,3,0,0,3,0,0,0,6,5,3,0,0,3,0,0,0,0,0,4,4,0,0,0,0,3,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga62 : Every [a209,a210,a211,a212] := block [4,5,0,0,7,0,0,4,0,3,0,4,0,0,5,3,2,0,4,3,2,2,0,0,7,5,5,0,0,0,5,7,6,0,0,0,0,0,0,0,4,3,0,0,0,3,0,0,5,0,0,4,0,0,5,4,5,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha207 : Safe a207 := split a207 (join ga61 ga62) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga63 : Every [a213,a214,a215,a216,a217,a218] := block [0,6,0,5,0,0,5,5,4,0,3,0,0,0,0,0,0,0,0,0,7,5,0,4,4,4,0,3,0,0,0,0,5,4,3,0,4,0,3,0,3,0,3,3,0,0,6,5,5,0,0,0,0,4,0,0,0,4,4,0,4,0,3,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha206 : Safe a206 := split a206 (join (singleton ha207) ga63) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga64 : Every [a221,a222,a223,a224,a225] := block [7,4,0,0,7,6,0,8,0,0,0,0,0,0,0,0,5,0,5,0,0,0,0,0,0,6,0,7,4,0,4,0,0,0,0,0,5,4,0,0,0,0,7,4,0,0,0,0,6,5,0,4,0,0,4,0,5,0,0,0,0,0,5,0,0,4,0,0,0,0,0,0,5,5,0,7,0,0,0,0,0,0,4,0,4,0,0,0,0,6,0,0,0,0,0,0] _ (by decide +kernel)
#print axioms ga64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha220 : Safe a220 := split a220 ga64 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga65 : Every [a226,a227,a228,a229] := block [0,5,0,0,4,0,0,0,7,6,0,6,5,0,0,5,4,0,3,2,0,0,0,6,0,4,0,0,0,6,0,0,0,5,3,3,0,0,0,0,0,4,3,0,0,0,4,4,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha219 : Safe a219 := split a219 (join (singleton ha220) ga65) (by decide +kernel)
#print axioms ha219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga66 : Every [a230] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha204 : Safe a204 := split a204 (join ga60 (join (singleton ha206) (join (singleton ha219) ga66))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga67 : Every [a231] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha201 : Safe a201 := split a201 (join ga59 (join (singleton ha204) ga67)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga68 : Every [a232,a233,a234] := block [0,4,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha200 : Safe a200 := split a200 (join (singleton ha201) ga68) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga69 : Every [a235,a236,a237] := block [0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha199 : Safe a199 := split a199 (join (singleton ha200) ga69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga70 : Every [a238,a239,a240] := block [0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha198 : Safe a198 := split a198 (join (singleton ha199) ga70) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga71 : Every [a244,a245] := block [0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga72 : Every [a247,a248,a249,a250,a251,a252,a253] := block [8,0,0,0,0,0,0,0,0,0,9,9,5,0,0,0,0,0,0,0,5,0,0,0,0,0,5,5,0,0,0,0,4,0,0,0,0,0,7,10,5,4,0,0,0,0,5,5,4,3,0,0,0,0,0,0,0,0,0,3,0,7,5,5,4,3,0,0,0,0,0,0,4,3,0,0,0,3,4,0,0,0,0,0,0,0,0,0,3,5,0,0,5,0,0,0] _ (by decide +kernel)
#print axioms ga72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga73 : Every [a254] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha246 : Safe a246 := split a246 (join ga72 ga73) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga74 : Every [a255,a256,a257,a258,a259] := block [0,0,7,6,0,0,0,0,0,0,0,5,6,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha243 : Safe a243 := split a243 (join ga71 (join (singleton ha246) ga74)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga75 : Every [a260,a261,a262,a263,a264] := block [0,8,0,0,0,0,7,0,0,0,0,0,0,6,5,3,0,0,3,3,0,0,4,0,3,4,0,2,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga76 : Every [a266,a267,a268] := block [6,0,0,7,5,0,5,4,0,0,3,0,0,0,8,0,8,0,0,5,0,0,0,0,0,0,0,0,0,0,0,8,0,6,0,0,0,0,0,8,0,0,5,2,3,0,3,0,0,0,6,5,0,0,0,0,0,0,3,0,0,3,0,4,0,0,6,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga77 : Every [a269,a270,a271] := block [8,8,4,3,0,0,7,5,0,0,0,0,3,0,6,0,6,2,0,0,5,3,0,4,0,0,4,0,0,3,0,3,0,0,0,3,0,4,4,0,0,0,0,3,4,0,0,2,4,0,0,4,0,0,0,4,4,4,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga78 : Every [a272,a273,a274,a275] := block [7,8,4,0,3,0,0,3,2,0,5,0,0,0,0,0,2,0,5,6,0,0,6,4,0,0,5,0,0,0,0,2,0,0,0,0,4,5,0,0,4,0,3,0,0,8,3,0,0,2,0,7,0,0,0,6,3,0,3,0,2,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha265 : Safe a265 := split a265 (join ga76 (join ga77 ga78)) (by decide +kernel)
#print axioms ha265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga79 : Every [a276,a277] := block [6,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha242 : Safe a242 := split a242 (join (singleton ha243) (join ga75 (join (singleton ha265) ga79))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga80 : Every [a278,a279,a280,a281,a282] := block [7,0,4,0,5,5,0,0,4,0,5,4,5,0,4,0,0,0,0,0,0,0,0,4,0,0,0,7,7,7,0,0,0,0,0,0,0,0,0,0,0,0,8,9,4,0,3,2,4,0,3,0,0,0,0,6,0,3,0,0,0,0,0,3,0,0,0,0,0,0,0,0] _ (by decide +kernel)
#print axioms ga80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha241 : Safe a241 := split a241 (join (singleton ha242) ga80) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga81 : Every [a283] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga82 : Every [a288,a289,a290,a291,a292,a293,a294] := block [7,0,0,0,0,0,0,5,0,4,0,0,0,0,6,6,0,0,0,0,0,0,0,6,6,6,0,0,6,0,5,6,0,4,0,0,0,0,4,0,0,0,0,4,5,0,4,3,0,5,5,0,0,0,4,0,0,0,0,0,5,0,5,5,0,0,0,0,0,0,0,0,4,0,0,5,0,5,6,0,4,0,0,0,0,3,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga83 : Every [a295,a296,a297] := block [9,6,0,0,0,4,0,0,0,5,0,3,0,4,4,0,0,0,0,6,8,4,0,3,0,0,0,0,5,0,0,0,0,0,0,7,7,5,0,0,4,0,0,0,2,5,3,0,5,0,4,0,3,0,0,0,0,0,0,0,0,0,6,9,0,0,0,0,0,5,0,0,0,0,0,0,0,0,4,0,4,5,0,0,4,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha287 : Safe a287 := split a287 (join ga82 ga83) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga84 : Every [a298,a299,a300] := block [0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga85 : Every [a302,a303,a304] := block [6,6,0,0,0,5,0,5,4,0,0,5,7,0,0,0,5,2,0,0,4,2,0,0,0,0,3,4,0,0,0,3,4,0,3,6,0,0,0,6,0,0,0,5,0,0,5,0,0,0,2,8,0,5,0,5,0,0,0,0,0,6,5,5,4,0,0,0,0,0,0,7,0,5,0,0,0,0,0,0,4,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga86 : Every [a305,a306] := block [5,5,0,5,5,3,0,4,0,4,0,3,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga87 : Every [a307,a308] := block [9,9,3,2,4,4,0,4,0,4,0,0,0,0,7,4,0,0,0,5,0,5,0,0,3,0,0,0,5,0,0,0,0,5,0,0,0,0,0,3,3,0,0,5,0,0,0,0,8,6,0,3,0,5,0,0,4,0,5,5,0,0,0,0,0,0,0,3,4,0,4,0,3,0,0,5,3,0,0,4,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga88 : Every [a309,a310,a311] := block [5,5,5,5,0,4,0,3,0,0,0,0,0,3,0,0,0,0,0] _ (by decide +kernel)
#print axioms ga88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha301 : Safe a301 := split a301 (join ga85 (join ga86 (join ga87 ga88))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga89 : Every [a312,a313,a314,a315] := block [0,4,0,0,8,0,0,0,0,6,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha286 : Safe a286 := split a286 (join (singleton ha287) (join ga84 (join (singleton ha301) ga89))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga90 : Every [a316,a317,a318,a319] := block [0,6,0,0,4,0,0,0,0,7,0,0,7,9,0,0,0,0,0,0,0,0,0,7,7,3,0,3,0,0,3,0,0,0,3,3,0,0,3,3,3,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha285 : Safe a285 := split a285 (join (singleton ha286) ga90) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga91 : Every [a320,a321,a322,a323] := block [6,0,5,0,4,4,3,0,0,0,0,0,0,5,0,4,0,0,6,0,0,7,0,5,4,0,3,0,0,0,0,6,8,0,0,0,0,6,5,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha284 : Safe a284 := split a284 (join (singleton ha285) ga91) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga92 : Every [a324] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga93 : Every [a328] := block [4,0,7,7,0,5,0,0,4,4,0,0,0,0,0,6,6,5,0,4,0,0,0,6,7,6,0,0,5,0,0,0,0,0,0,0,6,0,0,0,3,0,0,5,5,0,4,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,5,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga94 : Every [a329,a330] := block [5,0,5,4,0,0,0,0,5,5,0,0,5,0,6,0,0,6,0,0,5,0,0,4,3,0,0,4,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha327 : Safe a327 := split a327 (join ga93 ga94) (by decide +kernel)
#print axioms ha327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga95 : Every [a331,a332] := block [0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha326 : Safe a326 := split a326 (join (singleton ha327) ga95) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga96 : Every [a333,a334] := block [0,0] _ (by decide +kernel)
#print axioms ga96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha325 : Safe a325 := split a325 (join (singleton ha326) ga96) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha196 : Safe a196 := split a196 (join ga58 (join (singleton ha198) (join (singleton ha241) (join ga81 (join (singleton ha284) (join ga92 (singleton ha325))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga97 : Every [a336,a337] := block [0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga98 : Every [a339,a340] := block [0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga99 : Every [a342,a343] := block [7,0,0,0,0,5,0,0,0,5,6,0,0,0,6,0,6,0,0,5,0,0,6,0,0,3,4,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga100 : Every [a345] := block [7,0,0,6,0,0,0,0,0,7,0,0,8,0,7,0,0,0,0,0,5,0,0,5,4,0,0,0,0,0,6,0,7,6,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga101 : Every [a349,a350] := block [0,5,6,0,6,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga102 : Every [a352,a353,a354,a355,a356] := block [6,0,7,0,0,7,8,0,0,6,4,0,0,0,0,0,7,3,0,0,4,0,0,0,0,0,0,0,6,0,4,0,0,0,0,7,0,4,0,0,0,6,0,4,0,3,0,0,4,0,0,0,0,0,0,0,6,0,0,6,7,0,0,6,4,4,6,0,0,0,0,0,0,0,0,0,0,0,0,6,0,4,0,0,0,0,0,0,4,3,3,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha351 : Safe a351 := split a351 ga102 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga103 : Every [a357] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga104 : Every [a359,a360,a361] := block [0,6,6,4,0,4,0,0,0,0,5,0,5,0,0,0,8,0,0,4,3,0,0,0,0,8,6,5,4,0,0,0,3,0,0,0,0,5,0,0,0,0,0,5,4,2,0,3,0,0,0,0,0,5,3,4,0,0,0,0,0] _ (by decide +kernel)
#print axioms ga104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga105 : Every [a362] := block [5,7,0,0,8,0,5,0,4,4,4,0,0,0,0,0,6,0,2,0,4,0,4,0,0,0,0,6,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha358 : Safe a358 := split a358 (join ga104 ga105) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga106 : Every [a363] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha348 : Safe a348 := split a348 (join ga101 (join (singleton ha351) (join ga103 (join (singleton ha358) ga106)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga107 : Every [a364,a365,a366,a367,a368,a369] := block [0,5,6,4,0,0,0,0,0,0,4,4,0,5,0,3,0,0,0,8,6,0,5,0,0,0,6,0,6,5,0,0,5,4,0,0,0,0,5,0,0,0,6,0,3,3,0,0,5,5,0,0,4,0,0,0,0,0,4,0,4,0,2,0,0,4,0,0,0,4,0,5,0,0,0,0,0,0,6,0,0,6,0,5,0,0,4,4,2,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha347 : Safe a347 := split a347 (join (singleton ha348) ga107) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga108 : Every [a370,a371,a372] := block [0,5,0,6,0,0,0,5,0,6,6,0,0,0,5,0,3,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha346 : Safe a346 := split a346 (join (singleton ha347) ga108) (by decide +kernel)
#print axioms ha346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga109 : Every [a373,a374] := block [0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha344 : Safe a344 := split a344 (join ga100 (join (singleton ha346) ga109)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga110 : Every [a375,a376] := block [0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha341 : Safe a341 := split a341 (join ga99 (join (singleton ha344) ga110)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga111 : Every [a377,a378,a379,a380] := block [0,0,5,0,5,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha338 : Safe a338 := split a338 (join ga98 (join (singleton ha341) ga111)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga112 : Every [a381,a382,a383,a384,a385] := block [0,7,0,0,0,5,0,4,0,0,0,0,0,0,0] _ (by decide +kernel)
#print axioms ga112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha335 : Safe a335 := split a335 (join ga97 (join (singleton ha338) ga112)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga113 : Every [a387] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga114 : Every [a389,a390,a391] := block [0,5,6,0,5,0,0,4,0,0,0,6,0,0,5,0,6,5,5,0,0,0,0,0,0,0,5,5,0,0,0,0,0,5,5,0,0,0,0,0,0,5,0,7,5,0,0,4,3,0,3,4,0,3,0,0,6,4,5,5,5,4,0,0,0,0,0,0,0,3,0,4,0,0,0,4,4,4,4,0,0,3,0,2,0,0,0,0,3,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga115 : Every [a392] := block [4,4,5,0,5,0,0,4,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha388 : Safe a388 := split a388 (join ga114 ga115) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga116 : Every [a393,a394,a395] := block [0,5,0,0,5,5,5,0,4,0,4,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha386 : Safe a386 := split a386 (join ga113 (join (singleton ha388) ga116)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga117 : Every [a396,a397,a398] := block [6,0,0,4,0,0,0,4,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha194 : Safe a194 := split a194 (join ga57 (join (singleton ha196) (join (singleton ha335) (join (singleton ha386) ga117)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga118 : Every [a399,a400,a401,a402,a403,a404] := block [4,0,0,7,0,6,0,0,0,0,0,5,0,0,0,0,0,5,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha65 : Safe a65 := split a65 (join (singleton ha66) (join ga21 (join (singleton ha74) (join ga56 (join (singleton ha194) ga118))))) (by decide +kernel)
#print axioms ha65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga119 : Every [a407,a408] := block [0,10,0,5,0,0,0,4,5,0,0,0,0,7,6,0,0,0,0,6,8,0,0,0,0,0,0,0,0,0,6,6,0,0,0,0,7,7,0,6,0,4,0,0,0,0,0,0,6,0,6,0,7,0,0,0,4,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,5,0,0,0,0,6,0,4,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga120 : Every [a409] := block [8,0,0,8,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
#print axioms ga120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga121 : Every [a411,a412] := block [0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga122 : Every [a414] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga123 : Every [a416,a417] := block [0,5,0,4,7,0,6,7,0,7,6,0,0,0,0,0,6,6,0,6,5,0,0,6,0,0,0,0,0,4,0,5,0,0,4,0,0,0,0,0,0,0,6,5,7,0,0,6,0,4,4,0,0,0,4,0,0,3,0,0,0,0,6,0,0,0,0,0,5,4,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga124 : Every [a418,a419,a420] := block [6,5,0,0,5,0,0,0,4,0,0,4,0,0,0,4,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha415 : Safe a415 := split a415 (join ga123 ga124) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga125 : Every [a421,a422,a423,a424] := block [0,0,6,0,0,5,0,0,4,4,6,0,0,5,0,2,4,4,0,0,0,6,5,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha413 : Safe a413 := split a413 (join ga122 (join (singleton ha415) ga125)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga126 : Every [a425,a426,a427,a428,a429] := block [7,0,0,0,0,6,0,0,4,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha410 : Safe a410 := split a410 (join ga121 (join (singleton ha413) ga126)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga127 : Every [a430,a431,a432,a433] := block [0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha406 : Safe a406 := split a406 (join ga119 (join ga120 (join (singleton ha410) ga127))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga128 : Every [a434,a435,a436,a437,a438] := block [5,0,0,0,0,6,0,0,0,0,0,0] _ (by decide +kernel)
#print axioms ga128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha405 : Safe a405 := split a405 (join (singleton ha406) ga128) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga129 : Every [a439,a440] := block [0,4,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga130 : Every [a442,a443,a444] := block [7,0,7,5,0,0,0,0,0,5,5,0,0,0,4,0,0,0,0,8,0,0,0,0,0,0,0,0,3,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga131 : Every [a445,a446] := block [7,0,0,4,6,6,0,4,6,0,6,0,6,0,0,0,0,0,6,4,0,0,0,0,5,0,0,0,0,4,0,5,0,0,0,4,0,0,4,3,0,3,4,0,3,0,0,0,5,0,4,0,3,3,0,0,0,4,0,0,6,0,4,0,3,6,0,0,0,4,0,4,0,0,0,0,4,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha441 : Safe a441 := split a441 (join ga130 ga131) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga132 : Every [a449] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga133 : Every [a451] := block [7,0,0,0,4,0,4,0,4,0,0,4,0,3,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga134 : Every [a454,a455,a456] := block [0,6,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga135 : Every [a458] := block [6,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga136 : Every [a460,a461,a462,a463] := block [10,0,6,4,0,0,0,5,5,0,0,0,0,0,0,5,0,4,0,0,0,6,5,4,0,0,4,0,0,0,3,2,2,2,5,5,0,0,0,2,2,0,5,0,0,0,6,4,4,0,3,0,0,0,3,0,3,2,0,0,8,0,6,0,0,0,5,0,0,0,5,0,0,0,0,0,5,0,0,0] _ (by decide +kernel)
#print axioms ga136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga137 : Every [a464,a465] := block [7,0,4,0,0,3,0,7,0,5,3,0,4,5,3,0,4,5,0,0,0,3,0,0,0,5,0,0,0,3,2,3,0,4,2,3,4,3,3,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha459 : Safe a459 := split a459 (join ga136 ga137) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga138 : Every [a466,a467,a468] := block [0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha457 : Safe a457 := split a457 (join ga135 (join (singleton ha459) ga138)) (by decide +kernel)
#print axioms ha457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga139 : Every [a469] := block [6,7,7,0,0,0,0,0,0,5,5,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha453 : Safe a453 := split a453 (join ga134 (join (singleton ha457) ga139)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga140 : Every [a470,a471,a472] := block [0,5,0,5,0,0,0,5,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha452 : Safe a452 := split a452 (join (singleton ha453) ga140) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga141 : Every [a473,a474,a475] := block [0,5,5,0,0,0,5,4,0,3,0,0,4,5,0,0,0,0,4,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga142 : Every [a478,a479,a480,a481,a482,a483] := block [0,0,0,10,9,0,0,0,5,0,0,0,0,0,5,0,0,0,6,6,0,0,0,6,0,0,7,6,0,0,0,5,4,5,0,0,0,0,3,4,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga143 : Every [a486,a487,a488,a489] := block [10,5,0,0,4,0,0,0,0,4,0,0,5,0,0,4,0,0,0,4,0,0,0,0,5,6,8,0,0,8,3,4,0,3,0,0,5,5,0,0,0,0,0,0,4,0,3,0,6,5,0,0,0,0,0,5,0,0,3,2,7,0,0,0,6,0,0,0,0,0,6,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga144 : Every [a492,a493,a494,a495,a496,a497] := block [6,3,3,0,0,4,0,5,0,0,4,0,4,0,0,3,0,7,5,6,0,0,0,0,0,0,4,0,0,0,4,6,0,0,0,0,0,0,5,0,0,0,6,0,7,0,6,4,0,4,3,0,0,3,4,3,0,3,3,0,0,3,2,0,0,0,0,0,3,0,0] _ (by decide +kernel)
#print axioms ga144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga145 : Every [a498,a499] := block [7,0,0,7,3,0,0,6,3,0,0,0,7,5,0,0,0,0,0,0,0,0,5,5,0,0,0,0,0,6,0,0,0,0,6,0,0,0,6,3,3,0,0,6,4,4,4,0,0,0,0,0,5,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha491 : Safe a491 := split a491 (join ga144 ga145) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga146 : Every [a500,a501,a502,a503,a504,a505,a506] := block [0,0,0,0,0,5,6,0,0,5,4,0,2,0,0,0,3,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha490 : Safe a490 := split a490 (join (singleton ha491) ga146) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga147 : Every [a507,a508,a509,a510,a511,a512,a513,a514] := block [4,0,0,0,4,6,0,7,0,0,7,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,6,6,0,7,4,0,3,0,0,5,4,0,3,0,5,0,0,6,6,2,0,0,0,0,3,0,0,0,0,4,0,0,0,4,0,0,3,0,6,0,0,6,0,0,0,0,0,0,0,0,4,5,0,0,4,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha485 : Safe a485 := split a485 (join ga143 (join (singleton ha490) ga147)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga148 : Every [a515,a516,a517,a518,a519,a520,a521,a522,a523,a524,a525] := block [0,0,0,0,8,7,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,4,5,0,0,0,5,5,0,0,6,5,4,0,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha484 : Safe a484 := split a484 (join (singleton ha485) ga148) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga149 : Every [a526] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha477 : Safe a477 := split a477 (join ga142 (join (singleton ha484) ga149)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga150 : Every [a527,a528,a529,a530,a531] := block [4,0,0,0,0,0,6,0,0,7,6,0,0,0,0,5,4,0,4,5,0,0,4,4,0,4,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha476 : Safe a476 := split a476 (join (singleton ha477) ga150) (by decide +kernel)
#print axioms ha476
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga151 : Every [a532] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga152 : Every [a535,a536,a537,a538] := block [0,0,7,0,0,0,0,0,7,7,0,6,0,6,6,5,4,0,0,0,5,6,0,4,0,0,0,6,0,5,4,0,0,0,0,0,0,0,0,0,0,4,3,0,0,0,0,5,4,3,0,4,0,0,0,0,0,0,5,6,0,0,0,0,0,5,6,0,5,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
#print axioms ga152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga153 : Every [a539] := block [8,6,0,5,0,4,0,2,0,5,0,5,4,0,3,0,3,0,3,0,3,0,3,0,4,3,0,0,0,6,6,0,0,5,0,0,0,5,0,2,0,0,2,5,0,0,5,0,0,0,0,4,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga154 : Every [a541,a542,a543] := block [7,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga155 : Every [a546,a547,a548,a549] := block [7,0,0,0,0,0,0,4,0,5,8,7,0,0,6,4,5,0,0,0,0,0,4,4,5,0,0,4,0,0,0,0,0,6,5,0,4,4,0,0,0,0,0,0,0,0,6,0,0,5,0,0,0,0,0,4,2,2,5,0,0,4,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga156 : Every [a550,a551,a552,a553] := block [7,7,0,0,0,5,0,0,0,0,0,0,3,0,6,7,4,0,0,0,5,0,0,3,0,0,6,5,4,0,0,0,0,0,0,0,0,0,0,4,0,0,0,3,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga157 : Every [a554] := block [10,9,5,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,5,6,0,0,4,0,3,0,5,0,2,7,0,4,0,0,0,0,0,0,0,0,0,0,4,6,0,0,0,5,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha545 : Safe a545 := split a545 (join ga155 (join ga156 ga157)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga158 : Every [a555,a556,a557,a558,a559,a560,a561,a562] := block [0,0,0,0,6,0,0,0,5,5,0,0,0,0,0,0,0,7,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha544 : Safe a544 := split a544 (join (singleton ha545) ga158) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga159 : Every [a563,a564] := block [0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha540 : Safe a540 := split a540 (join ga154 (join (singleton ha544) ga159)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha534 : Safe a534 := split a534 (join ga152 (join ga153 (singleton ha540))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga160 : Every [a565,a566,a567,a568] := block [0,0,0,0] _ (by decide +kernel)
#print axioms ga160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha533 : Safe a533 := split a533 (join (singleton ha534) ga160) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha450 : Safe a450 := split a450 (join ga133 (join (singleton ha452) (join ga141 (join (singleton ha476) (join ga151 (singleton ha533)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga161 : Every [a569,a570,a571,a572] := block [9,0,0,0,0,6,0,0,0,0,0,0,0,0,6,0,0,7,6,0,0,0,4,0,0,5,5,0,4,0,4,5,4,4,0,6,0,0,0,5,0,0,0,0,0,0,0,3,0,0,3,4,0,3,0,0,0,4,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga162 : Every [a574] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga163 : Every [a576] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga164 : Every [a578,a579] := block [0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga165 : Every [a582,a583,a584] := block [6,6,0,6,4,0,6,0,5,0,0,0,0,0,0,6,6,0,6,0,5,0,4,0,0,0,4,0,0,0,5,2,0,4,0,0,0,0,3,0,4,0,5,0,4,0,0,0,3,0,0,4,0,0,0,5,5,0,6,0,5,0,4,0,0,0,4,0,0,0,0,0,3,0,0,0,5,4,4,5,0,0,5,0,4,0,0,0,0,0,4,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga166 : Every [a585,a586,a587] := block [5,5,0,0,0,5,4,0,3,5,0,0,5,0,0,4,2,0,0,3,0,0,4,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha581 : Safe a581 := split a581 (join ga165 ga166) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga167 : Every [a588,a589] := block [0,6,4,0,3,0,0,4,4,5,0,0,4,0,0,3,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha580 : Safe a580 := split a580 (join (singleton ha581) ga167) (by decide +kernel)
#print axioms ha580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga168 : Every [a592,a593,a594,a595] := block [0,6,7,6,6,6,0,0,0,0,0,0,0,0,0,0,0,7,6,5,0,0,0,0,6,0,0,0,0,0,0,0,0,4,0,0,0,6,8,0,0,0,4,5,0,0,0,0,0,6,0,0,0,0,5,7,0,0,0,0,6,0,0,0,0,0,0,4,0,0,0,0,0,6,0,0,5,0,0,4,4,4,6,0,0,0,5,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
#print axioms ga168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha591 : Safe a591 := split a591 ga168 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga169 : Every [a596,a597] := block [0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha590 : Safe a590 := split a590 (join (singleton ha591) ga169) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha577 : Safe a577 := split a577 (join ga164 (join (singleton ha580) (singleton ha590))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga170 : Every [a599,a600] := block [0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga171 : Every [a603] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga172 : Every [a606] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga173 : Every [a609,a610] := block [0,7,0,7,0,7,7,0,0,6,0,6,5,4,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga174 : Every [a612,a613,a614,a615,a616] := block [0,6,0,6,0,0,0,0,0,0,0,3,3,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga175 : Every [a617] := block [7,0,6,7,0,6,6,0,5,0,4,4,0,0,0,3,0,0,0,4,2,4,0,4,0,0,0,0,3,0,0,0,0,0,4,0,0,6,6,5,4,5,0,0,6,0,0,0,0,0,0,0,6,6,0,0,6,0,0,0,6,4,0,4,0,0,3,0,0,0,0,3,0,0,0,0,0,0,4,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha611 : Safe a611 := split a611 (join ga174 ga175) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga176 : Every [a618,a619,a620] := block [0,0,5,0,5,0,5,0,0,0,0,0] _ (by decide +kernel)
#print axioms ga176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha608 : Safe a608 := split a608 (join ga173 (join (singleton ha611) ga176)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga177 : Every [a621,a622,a623,a624] := block [5,7,0,0,0,0,0,0,0,3,3,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha607 : Safe a607 := split a607 (join (singleton ha608) ga177) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga178 : Every [a625] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga179 : Every [a627,a628] := block [6,6,0,0,0,7,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga180 : Every [a629] := block [6,8,0,0,8,7,5,0,5,0,0,0,0,0,0,6,0,4,5,5,4,0,3,0,0,0,0,0,0,0,0,0,0,4,0,3,6,0,0,0,6,4,4,0,0,0,4,3,0,0,0,0,5,3,3,0,3,2,0,0,5,4,0,3,0,0,0,0,0,6,0,0,4,3,3,0,0,4,3,2,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha626 : Safe a626 := split a626 (join ga179 ga180) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga181 : Every [a630] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga182 : Every [a632,a633] := block [7,0,7,0,8,0,0,7,7,5,5,4,4,0,0,0,0,0,0,0,0,6,3,0,4,3,0,0,0,0,0,0,0,0,5,4,3,0,0,0,0,0,0,0,5,3,0,0,3,0,0,6,0,0,7,6,0,5,4,3,3,0,0,0,0,0,0,0,0,5,4,0,0,0,0,0,0,0,6,0,0,6,0,0,5,0,0,0,4,3,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga183 : Every [a634,a635] := block [5,0,0,5,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha631 : Safe a631 := split a631 (join ga182 ga183) (by decide +kernel)
#print axioms ha631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha605 : Safe a605 := split a605 (join ga172 (join (singleton ha607) (join ga178 (join (singleton ha626) (join ga181 (singleton ha631)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga184 : Every [a636,a637,a638,a639,a640] := block [0,7,0,0,5,0,0,4,0,0,0,6,5,4,0,0,0,0,0,5,5,0,6,6,4,0,0,3,0,0,0,0,0,4,0,3,3,0,4,0,0,0,4,0,5,4,4,4,0,0,0,0,0,3,0,0,5,0,0,0,0,6,0,0,0,0] _ (by decide +kernel)
#print axioms ga184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha604 : Safe a604 := split a604 (join (singleton ha605) ga184) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga185 : Every [a641,a642,a643] := block [0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha602 : Safe a602 := split a602 (join ga171 (join (singleton ha604) ga185)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga186 : Every [a644,a645] := block [0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha601 : Safe a601 := split a601 (join (singleton ha602) ga186) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha598 : Safe a598 := split a598 (join ga170 (singleton ha601)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga187 : Every [a646] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha575 : Safe a575 := split a575 (join ga163 (join (singleton ha577) (join (singleton ha598) ga187))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga188 : Every [a650] := block [5,0,5,0,5,0,0,0,0,3,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga189 : Every [a653] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga190 : Every [a655,a656] := block [7,0,8,0,0,6,6,0,0,0,0,0,0,0,0,6,5,0,0,0,0,6,5,4,0,0,3,0,0,0,4,4,3,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga191 : Every [a657,a658,a659,a660] := block [8,8,6,3,0,5,0,0,0,3,4,0,0,0,5,4,3,0,0,3,2,0,3,2,4,3,3,0,0,3,0,0,0,7,4,4,2,0,0,6,3,0,4,5,0,0,0,0,2,0,3,0,4,2,2,0,0,5,4,0,0,0,0,0,5,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha654 : Safe a654 := split a654 (join ga190 ga191) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga192 : Every [a661,a662] := block [0,0] _ (by decide +kernel)
#print axioms ga192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga193 : Every [a664,a665,a666,a667,a668] := block [6,0,7,5,0,0,0,0,0,5,5,0,4,0,0,0,0,0,0,0,0,0,8,7,6,4,0,0,6,0,0,0,5,0,0,0,3,5,0,0,0,0,5,4,3,0,0,3,2,0,4,3,3,0,0,3,0,0,0,0,7,5,0,5,4,3,0,0,2,0,0,0,4,0,0,5,2,2,3,5,0,0,4,3,0,3,3,0,0,0,0,5,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha663 : Safe a663 := split a663 ga193 (by decide +kernel)
#print axioms ha663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha652 : Safe a652 := split a652 (join ga189 (join (singleton ha654) (join ga192 (singleton ha663)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga194 : Every [a669,a670,a671] := block [5,0,0,0,0,5,0,5,4,0,0,0,5,3,2,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha651 : Safe a651 := split a651 (join (singleton ha652) ga194) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga195 : Every [a672,a673,a674,a675] := block [4,4,0,4,0,4,0,0,0,6,7,5,0,0,0,5,0,5,0,0,0,0,5,6,0,0,0,0,0,0,0,0,0,7,0,0,0,0,6,0,0,0,0,0,6,7,0,0,0,0,7,4,0,5,0,0,0,4,0,2,0,5,5,5,0,4,0,0,0,3,0,0,0,0,0,0,0,6,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha649 : Safe a649 := split a649 (join ga188 (join (singleton ha651) ga195)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga196 : Every [a676,a677,a678,a679,a680] := block [0,6,0,5,0,4,0,3,4,0,4,4,0,0,0,3,0,0,0,6,0,5,4,0,0,2,0,4,0,3,0,0,6,4,0,0,6,4,0,0,5,5,0,0,0,3,0,4,0,0,0,4,5,0,5,0,4,0,4,3,4,0,0,0,0,0,0,4,4,0,0,4,4,0,4,0,0,0,0,4,0,3,3,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha648 : Safe a648 := split a648 (join (singleton ha649) ga196) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga197 : Every [a681] := block [0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha647 : Safe a647 := split a647 (join (singleton ha648) ga197) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga198 : Every [a682,a683] := block [4,0,4,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha573 : Safe a573 := split a573 (join ga162 (join (singleton ha575) (join (singleton ha647) ga198))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga199 : Every [a684] := block [5,0,2,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga200 : Every [a686] := block [0] _ (by decide +kernel)
#print axioms ga200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga201 : Every [a688,a689] := block [6,0,0,0,0,5,0,4,5,0,0,7,0,0,0,8,7,0,0,0,0,0,0,0,0,0,8,7,5,5,0,0,4,0,3,0,0,5,0,0,0,4,3,4,3,0,0,2,5,3,0,0,6,6,0,0,0,0,0,0,0,5,5,0,0,4,0,0,0,0,3,0,0,5,0,4,3,0,0,0,4,4,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga202 : Every [a691,a692,a693] := block [7,0,0,0,0,5,0,0,0,5,6,0,0,6,0,0,0,0,7,0,0,0,0,6,5,0,4,0,0,0,0,0,0,5,0,5,0,0,5,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga203 : Every [a694,a695] := block [6,7,0,6,5,0,0,4,0,0,6,6,4,5,0,4,0,0,0,0,5,4,5,0,0,0,0,0,3,4,0,0,0,4,0,4,0,0,0,4,0,0,5,0,4,3,2,3,4,0,0,0,0,0,0,0,10,0,0,0,0,4,0,4,0,0,0,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha690 : Safe a690 := split a690 (join ga202 ga203) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga204 : Every [a696,a697,a698,a699] := block [0,0,5,7,0,0,0,0,5,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha687 : Safe a687 := split a687 (join ga201 (join (singleton ha690) ga204)) (by decide +kernel)
#print axioms ha687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga205 : Every [a700,a701,a702,a703,a704,a705] := block [0,0,0,7,5,0,0,0,4,0,0,5,4,0,0,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha685 : Safe a685 := split a685 (join ga200 (join (singleton ha687) ga205)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga206 : Every [a706,a707,a708] := block [0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha448 : Safe a448 := split a448 (join ga132 (join (singleton ha450) (join ga161 (join (singleton ha573) (join ga199 (join (singleton ha685) ga206)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga207 : Every [a709,a710,a711,a712] := block [8,0,0,6,0,5,0,3,3,0,4,3,0,3,6,0,0,0,0,0,0,6,0,0,0,0,0,0,0,7,0,5,4,0,0,0,4,4,0,4,0,4,0,0,0,0,0,5,0,4,0,0,0,5,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga208 : Every [a714,a715,a716,a717] := block [0,5,0,0,4,0,0,0,6,4,5,0,5,0,0,0,6,0,6,0,0,0,0,0,0,3,0,2,4,4,0,0,0,3,0] _ (by decide +kernel)
#print axioms ga208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga209 : Every [a718,a719] := block [5,4,0,0,5,5,5,0,0,0,0,7,0,7,5,5,0,0,5,0,0,0,0,4,3,0,0,0,5,0,0,0,4,4,0,0,2,3,0,0,6,0,0,5,5,0,0,4,0,0,0,0,0,0,0,5,5,0,0,4,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha713 : Safe a713 := split a713 (join ga208 ga209) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga210 : Every [a720,a721,a722,a723] := block [6,0,6,6,0,0,5,0,0,0,0,0,0,0,5,0,4,4,0,0,0,0,0,0,5,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha447 : Safe a447 := split a447 (join (singleton ha448) (join ga207 (join (singleton ha713) ga210))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga211 : Every [a724,a725,a726,a727] := block [5,3,0,0,0,0,0,0] _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha0 : Safe a0 := split a0 (join (singleton ha1) (join ga18 (join (singleton ha65) (join (singleton ha405) (join ga129 (join (singleton ha441) (join (singleton ha447) ga211))))))) (by decide +kernel)
theorem no383_initial_absent : ¬ Counterexample a0 := ha0
#print axioms no383_initial_absent

end FleetCertificate.ForestChunks

end


section

open scoped BigOperators

namespace FleetFiniteExclusions

def forbiddenFactors : Finset ℕ :=
  {5, 7, 11, 13, 17, 19, 23, 29, 41, 43, 53, 59, 67, 71, 83, 139, 157, 199}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem forbiddenFactors_spec :
    ∀ q ∈ forbiddenFactors,
      Nat.Prime q ∧ q ≤ 199 ∧ q ≠ 127 ∧ ¬ q ∣ 2 ∧ ¬ q ∣ 1062153 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem bounded_candidate_table :
    ∀ r : Fin 414, Nat.Prime r.val → 199 ≤ r.val →
      r.val = 281 ∨ r.val = 383 ∨ ∃ q ∈ forbiddenFactors, q ∣ r.val + 1 := by
  decide +kernel

theorem prime_dvd_product_iff (q : ℕ) (hq : Nat.Prime q) (R : Finset ℕ) :
    q ∣ ∏ r ∈ R, r ↔ ∃ r ∈ R, q ∣ r := by
  classical
  induction R using Finset.induction_on with
  | empty => simp [hq.not_dvd_one]
  | @insert a R ha ih =>
    rw [Finset.prod_insert ha, hq.dvd_mul, ih]
    simp only [Finset.mem_insert]
    constructor
    · rintro (h | ⟨r, hr, h⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨r, Or.inr hr, h⟩
    · rintro ⟨r, hr, h⟩
      rcases hr with rfl | hr
      · exact Or.inl h
      · exact Or.inr ⟨r, hr, h⟩

theorem prime_dvd_product_mem (q : ℕ) (hq : Nat.Prime q) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r) (hdiv : q ∣ ∏ r ∈ R, r) : q ∈ R := by
  obtain ⟨r, hr, hqr⟩ := (prime_dvd_product_iff q hq R).mp hdiv
  have hqeq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hR r hr)).mp hqr
  simpa [hqeq] using hr

theorem prime_factor_succ_mem (p : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r)
    (heq : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    {r q : ℕ} (hr : r ∈ R) (hq : Nat.Prime q)
    (hq2 : ¬ q ∣ 2) (hqC : ¬ q ∣ 1062153) (hqr : q ∣ r + 1) : q ∈ R := by
  have hdprod : q ∣ ∏ s ∈ R, (s + 1) :=
    hqr.trans (Finset.dvd_prod_of_mem (fun s : ℕ => s + 1) hr)
  have hdleft : q ∣ (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) :=
    dvd_mul_of_dvd_right hdprod _
  rw [heq] at hdleft
  rcases hq.dvd_mul.mp hdleft with hdc | hdR
  · rcases hq.dvd_mul.mp hdc with hd2 | hdC
    · exact (hq2 (hq.dvd_of_dvd_pow hd2)).elim
    · exact (hqC hdC).elim
  · exact prime_dvd_product_mem q hq R hR hdR

theorem no_199 (p : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r)
    (hlow : ∀ r ∈ R, r ≠ 127 → 199 ≤ r)
    (heq : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r)) : 199 ∉ R := by
  intro h199
  have h5 : 5 ∈ R := prime_factor_succ_mem p R hR heq h199
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := hlow 5 h5 (by norm_num)
  omega

theorem small_member_candidates (p : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r)
    (hlow : ∀ r ∈ R, r ≠ 127 → 199 ≤ r)
    (heq : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    {r : ℕ} (hr : r ∈ R) (hr127 : r ≠ 127) (hr414 : r < 414) :
    r = 281 ∨ r = 383 := by
  have ht := bounded_candidate_table ⟨r, hr414⟩ (hR r hr) (hlow r hr hr127)
  rcases ht with h281 | h383 | ⟨q, hq, hqr⟩
  · exact Or.inl h281
  · exact Or.inr h383
  · obtain ⟨hqp, hqle, hq127, hq2, hqC⟩ := forbiddenFactors_spec q hq
    have hqm := prime_factor_succ_mem p R hR heq hr hqp hq2 hqC hqr
    have hqge := hlow q hqm hq127
    have hqeq : q = 199 := by omega
    subst q
    exact (no_199 p R hR hlow heq hqm).elim

end FleetFiniteExclusions
end

section

/- Assembly dependencies: FiniteExclusions, GapAfter383, ResidualStep,
   CertificateCore and StateSemantics. The canonical seed-window invocation is
   kept in CanonicalInitialSupport.lean so this component is Mathlib-only. -/

open scoped BigOperators

namespace FleetInitialSupport

def no281State : FleetCertificate.State := ⟨[3, 3, 3, 3, 31, 47, 127], 27, 414⟩
def with281State : FleetCertificate.State := ⟨[3, 3, 3, 31, 127, 281], 28, 681⟩

/-- A positive exact balance excludes every element whose individual Euler
    factor exceeds the available ratio. The coefficient check is purely finite
    natural arithmetic and can be reused at other initial cutoffs. -/
theorem member_lower_of_coefficient (p v c N : ℕ) (R : Finset ℕ)
    (vp : v ≤ p) (positive : ∀ r ∈ R, 0 < r)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - v) * c * (∏ r ∈ R, r))
    (coefficient : ∀ r : ℕ, r < N → c * r < 2 ^ v * (r + 1)) :
    ∀ r ∈ R, N ≤ r := by
  classical
  intro r hr
  let A := ∏ s ∈ R.erase r, (s + 1)
  let B := ∏ s ∈ R.erase r, s
  let P := 2 ^ (p - v)
  have bp : 0 < B := Finset.prod_pos
    (fun s hs => positive s (Finset.mem_of_mem_erase hs))
  have pp : 0 < P := by dsimp [P]; positivity
  have ba : B ≤ A := FleetGapAfter383.prod_id_le_prod_succ (R.erase r)
  have pb : 0 < P * B := Nat.mul_pos pp bp
  have power : 2 ^ p = 2 ^ v * P := by
    dsimp [P]
    rw [← pow_add]
    congr 1
    omega
  have left : (∏ s ∈ R, (s + 1)) = (r + 1) * A :=
    (Finset.mul_prod_erase R (fun s : ℕ => s + 1) hr).symm
  have right : (∏ s ∈ R, s) = r * B :=
    (Finset.mul_prod_erase R (fun s : ℕ => s) hr).symm
  have scalar : (2 ^ v * P + 1) * ((r + 1) * A) = P * c * (r * B) := by
    simpa only [power, left, right] using balance
  have bound : P * B * (2 ^ v * (r + 1)) ≤ P * B * (c * r) := by
    calc
      P * B * (2 ^ v * (r + 1)) = (2 ^ v * P) * ((r + 1) * B) := by ring
      _ ≤ (2 ^ v * P) * ((r + 1) * A) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ba)
      _ ≤ (2 ^ v * P + 1) * ((r + 1) * A) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = P * B * (c * r) := by rw [scalar]; ring
  by_contra! small
  have strict := Nat.mul_lt_mul_of_pos_left (coefficient r small) pb
  omega

theorem gap_no281_no383 (p : ℕ) (R : Finset ℕ)
    (primes : ∀ r ∈ R, r.Prime)
    (first_gap : ∀ r ∈ R, r ≠ 127 → 199 ≤ r)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    (no281 : 281 ∉ R) (no383 : 383 ∉ R) :
    ∀ r ∈ R.erase 127, 414 ≤ r := by
  intro r hr
  by_contra! small
  have member := Finset.mem_of_mem_erase hr
  have ne := Finset.ne_of_mem_erase hr
  rcases FleetFiniteExclusions.small_member_candidates p R primes first_gap
      balance member ne small with a | b
  · exact no281 (a ▸ member)
  · exact no383 (b ▸ member)

theorem balance_after127 (p : ℕ) (R : Finset ℕ) (large : 27 ≤ p)
    (member : 127 ∈ R)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r)) :
    (2 ^ p + 1) * (∏ r ∈ R.erase 127, (r + 1)) =
      2 ^ (p - 27) * 134893431 * (∏ r ∈ R.erase 127, r) := by
  have reduced := FleetResidualStep.erase_balance p 20 7 1 1062153 127 R
    (by decide) (by omega) member (by norm_num) (by simpa using balance)
  norm_num at reduced
  exact reduced

theorem balance_after127_281 (p : ℕ) (R : Finset ℕ) (large : 28 ≤ p)
    (member127 : 127 ∈ R) (member281 : 281 ∈ R)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r)) :
    (2 ^ p + 1) * (∏ r ∈ (R.erase 127).erase 281, (r + 1)) =
      2 ^ (p - 28) * 268830171 * (∏ r ∈ (R.erase 127).erase 281, r) := by
  have first := balance_after127 p R (by omega) member127 balance
  have member : 281 ∈ R.erase 127 := by simp [member281]
  have reduced := FleetResidualStep.erase_balance p 27 1 141 956691 281 (R.erase 127)
    (by decide) (by omega) member (by norm_num) (by simpa using first)
  norm_num at reduced
  exact reduced

theorem gap_after127_281 (p : ℕ) (R : Finset ℕ) (large : 28 ≤ p)
    (positive : ∀ r ∈ R, 0 < r) (member127 : 127 ∈ R) (member281 : 281 ∈ R)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r)) :
    ∀ r ∈ (R.erase 127).erase 281, 681 ≤ r := by
  apply member_lower_of_coefficient p 28 268830171 681 ((R.erase 127).erase 281)
    large (fun r hr => positive r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))
    (balance_after127_281 p R large member127 member281 balance)
  intro r hr
  norm_num
  omega

def no281_witness (p : ℕ) (R : Finset ℕ) (z : ℕ)
    (pp : p.Prime) (big : FleetCertificate.huge ≤ p)
    (primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (member127 : 127 ∈ R) (first_gap : ∀ r ∈ R, r ≠ 127 → 199 ≤ r)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    (no281 : 281 ∉ R) (no383 : 383 ∉ R)
    (seed_member : z ∈ R) (seed_large : FleetCertificate.huge ≤ z)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (unique : ∀ r ∈ R, ∀ i ∈ R, ∀ j ∈ R,
      r ∣ i + 1 → r ∣ j + 1 → i = j) :
    FleetCertificate.Witness no281State := by
  have cutoff : 1000 ≤ FleetCertificate.huge := by norm_num [FleetCertificate.huge]
  have zne : z ≠ 127 := by omega
  have reduced := balance_after127 p R (by omega) member127 balance
  refine {
    p := p
    support := R.erase 127
    reserved := z
    p_prime := pp
    p_large := big
    exponent_small := by norm_num [no281State, FleetCertificate.huge]
    lower_large := by norm_num [no281State]
    token_primes := by norm_num [no281State]
    support_primes := ?_
    reserved_mem := Finset.mem_erase.mpr ⟨zne, seed_member⟩
    reserved_large := seed_large
    seed_three := seed
    reserve_three := reserve
    unique_parent := ?_
    balance := ?_
  }
  · intro r hr
    exact ⟨(primes r (Finset.mem_of_mem_erase hr)).1,
      gap_no281_no383 p R (fun r hr => (primes r hr).1) first_gap balance no281 no383 r hr⟩
  · intro r hr i hi j hj first second
    exact unique r (Finset.mem_of_mem_erase hr) i (Finset.mem_of_mem_erase hi)
      j (Finset.mem_of_mem_erase hj) first second
  · exact reduced

def with281_witness (p : ℕ) (R : Finset ℕ) (z : ℕ)
    (pp : p.Prime) (big : FleetCertificate.huge ≤ p)
    (primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (member127 : 127 ∈ R) (member281 : 281 ∈ R)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    (seed_member : z ∈ R) (seed_large : FleetCertificate.huge ≤ z)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (unique : ∀ r ∈ R, ∀ i ∈ R, ∀ j ∈ R,
      r ∣ i + 1 → r ∣ j + 1 → i = j) :
    FleetCertificate.Witness with281State := by
  have cutoff : 1000 ≤ FleetCertificate.huge := by norm_num [FleetCertificate.huge]
  have zne127 : z ≠ 127 := by omega
  have zne281 : z ≠ 281 := by omega
  have reduced := balance_after127_281 p R (by omega) member127 member281 balance
  refine {
    p := p
    support := (R.erase 127).erase 281
    reserved := z
    p_prime := pp
    p_large := big
    exponent_small := by norm_num [with281State, FleetCertificate.huge]
    lower_large := by norm_num [with281State]
    token_primes := by norm_num [with281State]
    support_primes := ?_
    reserved_mem := Finset.mem_erase.mpr ⟨zne281, Finset.mem_erase.mpr ⟨zne127, seed_member⟩⟩
    reserved_large := seed_large
    seed_three := seed
    reserve_three := reserve
    unique_parent := ?_
    balance := ?_
  }
  · intro r hr
    exact ⟨(primes r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).1,
      gap_after127_281 p R (by omega) (fun r hr => (primes r hr).1.pos)
        member127 member281 balance r hr⟩
  · intro r hr i hi j hj first second
    exact unique r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
      i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)) first second
  · exact reduced

end FleetInitialSupport
end

section

/- Assemble after InitialSupport and its local dependencies. This is the only
   initial-support component which imports the canonical reduction chain.
   Canonical source pin: f9ea568c5c40573e7a550f4486500563deba3bc2.

   The only proved ancestor facts used here are:
   * ResidualRoots.window_support, supplying a support prime z with z%3=2
     and 2*p dividing z-1;
   * ...R2_H2_R1_H2_R1_H2_R1.unique_parent, the simple-prime valuation lemma.
   No open ancestor proposition is assumed. -/

open scoped BigOperators

namespace FleetInitialSupport

theorem no383_root_split (p : ℕ) (pp : p.Prime) (big : 2 ^ 200 ≤ p)
    (pm : p % 3 = 2) (R : Finset ℕ)
    (primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    (member127 : 127 ∈ R) (first_gap : ∀ r ∈ R, r ≠ 127 → 199 ≤ r)
    (no383 : 383 ∉ R) :
    (281 ∉ R ∧ FleetCertificate.Counterexample no281State) ∨
      (281 ∈ R ∧ FleetCertificate.Counterexample with281State) := by
  have large : 20000 < p := (show 20000 < 2 ^ 200 by norm_num).trans_le big
  have regular : ∀ r ∈ R, r.Prime ∧ 2 < r ∧ ¬ r ∣ 1062153 := by
    intro r hr
    have rp := (primes r hr).1
    have lower := (primes r hr).2
    refine ⟨rp, by omega, ?_⟩
    intro divisor
    change r ∣ 3 ^ 6 * 31 * 47 at divisor
    rcases rp.dvd_mul.mp divisor with h | h
    · rcases rp.dvd_mul.mp h with h | h
      · have bound := Nat.le_of_dvd (by decide : 0 < 3) (rp.dvd_of_dvd_pow h)
        omega
      · have bound := Nat.le_of_dvd (by decide : 0 < 31) h
        omega
    · have bound := Nat.le_of_dvd (by decide : 0 < 47) h
      omega
  have unique :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.unique_parent
      regular (by decide : 0 < 1062153) (by positivity : 0 < 2 ^ p + 1) balance
  obtain ⟨⟨z, member, _seed_divisor, order, residue, _class⟩, _second⟩ :=
    ResidualRoots.window_support p R pp large pm (fun r hr => (primes r hr).1) balance
  have order_lower := Nat.le_of_dvd
    (Nat.sub_pos_of_lt (primes z member).1.one_lt) order
  have seed_large : FleetCertificate.huge ≤ z := by
    change 2 ^ 200 ≤ z
    omega
  have odd := pp.odd_of_ne_two (by omega)
  have seed : 3 ∣ 2 ^ p + 1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have reserve : 3 ∣ z + 1 := by omega
  by_cases member281 : 281 ∈ R
  · exact Or.inr ⟨member281, ⟨with281_witness p R z pp big primes
      member127 member281 balance member seed_large seed reserve unique⟩⟩
  · exact Or.inl ⟨member281, ⟨no281_witness p R z pp big primes member127 first_gap
      balance member281 no383 member seed_large seed reserve unique⟩⟩

/-- Closing the two concrete finite-certificate roots proves the exact upstream
    H2, including its gap conclusion, with no additional hypothesis on p or R. -/
theorem solution_of_root_exclusions
    (no_left : ¬ FleetCertificate.Counterexample no281State)
    (no_right : ¬ FleetCertificate.Counterexample with281State) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro p pp big pm R primes balance member127 first_gap
  have member383 : 383 ∈ R := by
    by_contra no383
    rcases no383_root_split p pp big pm R primes balance member127 first_gap no383 with
      ⟨_, left⟩ | ⟨_, right⟩
    · exact no_left left
    · exact no_right right
  refine ⟨member383, ?_⟩
  exact FleetGapAfter383.gap_after_383 p R
    ((show 20 ≤ 2 ^ 200 by norm_num).trans big)
    (fun r hr => (primes r hr).1.pos) member127 member383 balance

end FleetInitialSupport
end

section

open scoped BigOperators

namespace FleetInitialSupport

/-- The fully checked first root leaves exactly two possibilities for the
second-smallest prime, with an explicit gap above it in each case. -/
theorem residual_prime_dichotomy (p : ℕ) (pp : p.Prime) (big : 2 ^ 200 ≤ p)
    (pm : p % 3 = 2) (R : Finset ℕ) (primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    (member127 : 127 ∈ R) (first_gap : ∀ r ∈ R, r ≠ 127 → 199 ≤ r) :
    (281 ∈ R ∧ 383 ∉ R ∧ ∀ r ∈ R, r ≠ 127 → r ≠ 281 → 681 ≤ r) ∨
      (383 ∈ R ∧ 281 ∉ R ∧ ∀ r ∈ R, r ≠ 127 → r ≠ 383 → 414 ≤ r) := by
  have positive : ∀ r ∈ R, 0 < r := fun r hr => (primes r hr).1.pos
  by_cases h : 383 ∈ R
  · have gap := FleetGapAfter383.gap_after_383 p R
      ((show 20 ≤ 2 ^ 200 by norm_num).trans big) positive member127 h balance
    have absent : 281 ∉ R := by
      intro mem
      have impossible := gap 281 mem (by decide) (by decide)
      omega
    exact Or.inr ⟨h, absent, gap⟩
  · have has281 : 281 ∈ R := by
      rcases no383_root_split p pp big pm R primes balance member127 first_gap h with
        ⟨_, witness⟩ | ⟨member, _⟩
      · exact (FleetCertificate.ForestChunks.no383_initial_absent witness).elim
      · exact member
    refine Or.inl ⟨has281, h, ?_⟩
    intro r hr n127 n281
    exact gap_after127_281 p R ((show 28 ≤ 2^200 by norm_num).trans big)
      positive member127 has281 balance r (Finset.mem_erase.mpr ⟨n281, Finset.mem_erase.mpr ⟨n127,hr⟩⟩)

end FleetInitialSupport
end

#print axioms FleetInitialSupport.residual_prime_dichotomy
