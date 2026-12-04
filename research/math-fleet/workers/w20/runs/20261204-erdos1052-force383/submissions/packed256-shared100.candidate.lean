import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-!
# The force383 reduction

After removing the forced small primes, a counterexample gives one of two
residual balances. A forest of prime successors bounds each residual Euler
product by its terminal charges. A singleton odd cost is paid at its first
admissible dyadic successor; a composite cost spends two prime occurrences,
each paying half its coarse excess. Pure costs use a finite Mersenne list and
a convergent tail. A preorder plan checks every possible child of each branch.

Target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2`.
Canonical base: f9ea568c5c40573e7a550f4486500563deba3bc2.
-/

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

/-- Zero occupies one bit. All other opcodes occupy a tag bit and five data bits.
    The explicit count preserves trailing zero opcodes. -/
private def decodeOpcodes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, data =>
    if data % 2 = 0 then 0 :: decodeOpcodes n (data / 2)
    else (data / 2 % 32) :: decodeOpcodes n (data / 64)

/-- Compact notation for a proposed child state. Each split checks the whole
    ordered list of children against the actual state transition. -/
private def child (s : State) (r a : ℕ) : State :=
  ⟨r :: removeCost ((r+1) / 2^a) s.tokens, s.exponent+a, r+1⟩


private def a0 : State := no383Initial
private def a1 := child a0 751 4
private def a2 := child a1 991 5
private def a3 := child a1 3967 7
private def a4 := child a1 761 1
private def a5 := child a4 991 5
private def a6 := child a5 8191 13
private def a7 := child a5 6143 11
private def a8 := child a5 1151 7
private def a9 := child a8 8191 13
private def a10 := child a8 6143 11
private def a11 := child a8 6007 3
private def a12 := child a11 8191 13
private def a13 := child a11 6143 11
private def a14 := child a11 36527 4
private def a15 := child a11 7927 3
private def a16 := child a8 9011 2
private def a17 := child a8 7927 3
private def a18 := child a8 4603 2
private def a19 := child a5 6911 8
private def a20 := child a5 6007 3
private def a21 := child a5 9011 2
private def a22 := child a5 7927 3
private def a23 := child a4 3967 7
private def a24 := child a4 6143 11
private def a25 := child a4 1487 4
private def a26 := child a4 1151 7
private def a27 := child a4 4463 4
private def a28 := child a4 863 5
private def a29 := child a4 3347 2
private def a30 := child a4 6007 3
private def a31 := child a1 1523 2
private def a32 := child a1 1487 4
private def a33 := child a1 1151 7
private def a34 := child a1 4463 4
private def a35 := child a1 863 5
private def a36 := child a1 3347 2
private def a37 := child a1 2591 5
private def a38 := child a0 991 5
private def a39 := child a0 761 1
private def a40 := child a0 1523 2
private def a41 := child a0 563 2
private def a42 := child a41 991 5
private def a43 := child a41 3967 7
private def a44 := child a41 761 1
private def a45 := child a44 991 5
private def a46 := child a45 8191 13
private def a47 := child a45 6143 11
private def a48 := child a45 1151 7
private def a49 := child a45 2251 2
private def a50 := child a49 8191 13
private def a51 := child a49 6143 11
private def a52 := child a51 8191 13
private def a53 := child a51 36527 4
private def a54 := child a51 7927 3
private def a55 := child a54 8191 13
private def a56 := child a55 131071 17
private def a57 := child a55 36527 4
private def a58 := child a55 72031 5
private def a59 := child a55 27011 2
private def a60 := child a55 24571 2
private def a61 := child a60 131071 17
private def a62 := child a60 524287 19
private def a63 := child a60 36527 4
private def a64 := child a60 292223 7
private def a65 := child a60 72031 5
private def a66 := child a65 131071 17
private def a67 := child a66 524287 19
private def a68 := child a66 786431 18
private def a69 := child a66 292223 7
private def a70 := child a66 584447 8
private def a71 := child a66 1521983 6
private def a72 := child a66 262111 5
private def a73 := child a66 1048447 7
private def a74 := child a66 196583 3
private def a75 := child a66 786271 5
private def a76 := child a66 144061 1
private def a77 := child a65 524287 19
private def a78 := child a65 786431 18
private def a79 := child a65 292223 7
private def a80 := child a65 584447 8
private def a81 := child a65 262111 5
private def a82 := child a65 196583 3
private def a83 := child a65 786271 5
private def a84 := child a65 144061 1
private def a85 := child a60 262111 5
private def a86 := child a60 196583 3
private def a87 := child a55 36857 1
private def a88 := child a55 16381 1
private def a89 := child a55 196583 3
private def a90 := child a54 36527 4
private def a91 := child a54 72031 5
private def a92 := child a54 27011 2
private def a93 := child a54 24571 2
private def a94 := child a54 36857 1
private def a95 := child a51 27011 2
private def a96 := child a51 24571 2
private def a97 := child a51 36857 1
private def a98 := child a49 13697 1
private def a99 := child a49 7927 3
private def a100 := child a49 17837 1
private def a101 := child a49 27011 2
private def a102 := child a45 9007 4
private def a103 := child a45 10133 1
private def a104 := child a45 13697 1
private def a105 := child a45 7927 3
private def a106 := child a44 3967 7
private def a107 := child a44 6143 11
private def a108 := child a44 1487 4
private def a109 := child a44 1151 7
private def a110 := child a44 4463 4
private def a111 := child a44 2251 2
private def a112 := child a41 1523 2
private def a113 := child a41 743 3
private def a114 := child a113 6143 11
private def a115 := child a113 761 1
private def a116 := child a115 8191 13
private def a117 := child a115 6143 11
private def a118 := child a117 8191 13
private def a119 := child a118 9007 4
private def a120 := child a119 11887 4
private def a121 := child a120 24571 2
private def a122 := child a120 16381 1
private def a123 := child a120 18013 1
private def a124 := child a123 131071 17
private def a125 := child a123 24571 2
private def a126 := child a123 23773 1
private def a127 := child a123 144103 3
private def a128 := child a120 23773 1
private def a129 := child a119 24571 2
private def a130 := child a119 16381 1
private def a131 := child a119 18013 1
private def a132 := child a118 11887 4
private def a133 := child a118 24571 2
private def a134 := child a118 16381 1
private def a135 := child a117 9007 4
private def a136 := child a117 11887 4
private def a137 := child a117 24571 2
private def a138 := child a115 2251 2
private def a139 := child a138 8191 13
private def a140 := child a139 131071 17
private def a141 := child a139 524287 19
private def a142 := child a139 190207 8
private def a143 := child a139 71327 5
private def a144 := child a139 292223 7
private def a145 := child a139 584447 8
private def a146 := child a139 72031 5
private def a147 := child a139 262111 5
private def a148 := child a139 196583 3
private def a149 := child a138 11887 4
private def a150 := child a138 71327 5
private def a151 := child a138 36527 4
private def a152 := child a138 72031 5
private def a153 := child a138 27011 2
private def a154 := child a115 9007 4
private def a155 := child a115 2971 2
private def a156 := child a155 8191 13
private def a157 := child a156 9007 4
private def a158 := child a157 131071 17
private def a159 := child a157 524287 19
private def a160 := child a157 292223 7
private def a161 := child a157 584447 8
private def a162 := child a157 95071 5
private def a163 := child a157 380287 7
private def a164 := child a157 142607 4
private def a165 := child a157 262111 5
private def a166 := child a157 196583 3
private def a167 := child a156 36527 4
private def a168 := child a156 23767 3
private def a169 := child a156 95071 5
private def a170 := child a156 16381 1
private def a171 := child a155 6143 11
private def a172 := child a155 9007 4
private def a173 := child a155 36527 4
private def a174 := child a155 23767 3
private def a175 := child a115 11887 4
private def a176 := child a115 4457 1
private def a177 := child a113 1523 2
private def a178 := child a177 8191 13
private def a179 := child a177 6143 11
private def a180 := child a177 2251 2
private def a181 := child a180 8191 13
private def a182 := child a180 6143 11
private def a183 := child a180 2971 2
private def a184 := child a183 8191 13
private def a185 := child a183 6143 11
private def a186 := child a183 6091 2
private def a187 := child a186 8191 13
private def a188 := child a186 6143 11
private def a189 := child a188 8191 13
private def a190 := child a189 131071 17
private def a191 := child a189 524287 19
private def a192 := child a189 72031 5
private def a193 := child a189 95071 5
private def a194 := child a189 380287 7
private def a195 := child a189 194911 5
private def a196 := child a189 262111 5
private def a197 := child a188 72031 5
private def a198 := child a188 23767 3
private def a199 := child a188 24571 2
private def a200 := child a186 27011 2
private def a201 := child a186 23767 3
private def a202 := child a183 9137 1
private def a203 := child a183 23767 3
private def a204 := child a180 11887 4
private def a205 := child a180 4457 1
private def a206 := child a180 6091 2
private def a207 := child a180 9137 1
private def a208 := child a177 9007 4
private def a209 := child a177 2971 2
private def a210 := child a177 4457 1
private def a211 := child a177 6091 2
private def a212 := child a177 9137 1
private def a213 := child a113 1151 7
private def a214 := child a113 2251 2
private def a215 := child a113 2971 2
private def a216 := child a113 4457 1
private def a217 := child a41 1487 4
private def a218 := child a41 1151 7
private def a219 := child a41 4463 4
private def a220 := child a41 863 5
private def a221 := child a41 3347 2
private def a222 := child a41 2251 2
private def a223 := child a0 743 3
private def a224 := child a223 751 4
private def a225 := child a224 6143 11
private def a226 := child a224 761 1
private def a227 := child a224 1523 2
private def a228 := child a224 1151 7
private def a229 := child a224 863 5
private def a230 := child a224 2971 2
private def a231 := child a224 4457 1
private def a232 := child a224 6007 3
private def a233 := child a223 761 1
private def a234 := child a223 1523 2
private def a235 := child a223 1151 7
private def a236 := child a223 863 5
private def a237 := child a223 2971 2
private def a238 := child a0 1487 4
private def a239 := child a0 1151 7
private def a240 := child a0 557 1
private def a241 := child a0 431 4
private def a242 := child a241 751 4
private def a243 := child a242 8191 13
private def a244 := child a242 991 5
private def a245 := child a244 8191 13
private def a246 := child a244 6143 11
private def a247 := child a244 27583 6
private def a248 := child a244 5171 2
private def a249 := child a244 10343 3
private def a250 := child a244 6007 3
private def a251 := child a250 8191 13
private def a252 := child a251 131071 17
private def a253 := child a251 48767 7
private def a254 := child a251 195071 9
private def a255 := child a251 27583 6
private def a256 := child a251 190271 6
private def a257 := child a251 144167 3
private def a258 := child a251 16381 1
private def a259 := child a258 131071 17
private def a260 := child a259 524287 19
private def a261 := child a259 786431 18
private def a262 := child a259 195071 9
private def a263 := child a259 780287 11
private def a264 := child a259 218947 2
private def a265 := child a259 328421 1
private def a266 := child a259 2029567 11
private def a267 := child a259 190271 6
private def a268 := child a259 761087 8
private def a269 := child a259 144167 3
private def a270 := child a259 576671 5
private def a271 := child a259 1153343 6
private def a272 := child a259 393143 3
private def a273 := child a258 524287 19
private def a274 := child a258 786431 18
private def a275 := child a258 195071 9
private def a276 := child a258 780287 11
private def a277 := child a258 218947 2
private def a278 := child a258 328421 1
private def a279 := child a258 190271 6
private def a280 := child a258 761087 8
private def a281 := child a258 144167 3
private def a282 := child a258 576671 5
private def a283 := child a258 393143 3
private def a284 := child a251 196583 3
private def a285 := child a250 6143 11
private def a286 := child a250 48767 7
private def a287 := child a250 27583 6
private def a288 := child a250 10343 3
private def a289 := child a250 7927 3
private def a290 := child a244 9011 2
private def a291 := child a244 7927 3
private def a292 := child a291 8191 13
private def a293 := child a292 131071 17
private def a294 := child a292 48767 7
private def a295 := child a292 27583 6
private def a296 := child a292 10343 3
private def a297 := child a292 9011 2
private def a298 := child a292 16381 1
private def a299 := child a291 48767 7
private def a300 := child a291 27583 6
private def a301 := child a291 10343 3
private def a302 := child a291 9011 2
private def a303 := child a242 3967 7
private def a304 := child a242 7873 1
private def a305 := child a242 6143 11
private def a306 := child a242 761 1
private def a307 := child a242 1523 2
private def a308 := child a307 8191 13
private def a309 := child a307 3967 7
private def a310 := child a309 8191 13
private def a311 := child a309 6007 3
private def a312 := child a309 6091 2
private def a313 := child a312 8191 13
private def a314 := child a312 27583 6
private def a315 := child a312 7933 1
private def a316 := child a315 8191 13
private def a317 := child a316 131071 17
private def a318 := child a316 27583 6
private def a319 := child a318 131071 17
private def a320 := child a319 524287 19
private def a321 := child a319 194911 5
private def a322 := child a319 1015423 7
private def a323 := child a319 262111 5
private def a324 := child a319 1048447 7
private def a325 := child a319 220663 3
private def a326 := child a318 524287 19
private def a327 := child a318 194911 5
private def a328 := child a318 63463 3
private def a329 := child a318 262111 5
private def a330 := child a318 220663 3
private def a331 := child a316 194911 5
private def a332 := child a316 63463 3
private def a333 := child a316 262111 5
private def a334 := child a315 27583 6
private def a335 := child a315 63463 3
private def a336 := child a309 7933 1
private def a337 := child a307 1723 2
private def a338 := child a337 8191 13
private def a339 := child a338 131071 17
private def a340 := child a339 524287 19
private def a341 := child a339 253951 13
private def a342 := child a339 186247 3
private def a343 := child a339 220543 7
private def a344 := child a339 262111 5
private def a345 := child a339 1048447 7
private def a346 := child a338 524287 19
private def a347 := child a338 253951 13
private def a348 := child a338 186247 3
private def a349 := child a338 220543 7
private def a350 := child a338 262111 5
private def a351 := child a337 63487 11
private def a352 := child a307 6007 3
private def a353 := child a307 6091 2
private def a354 := child a242 1487 4
private def a355 := child a242 1723 2
private def a356 := child a355 8191 13
private def a357 := child a355 3967 7
private def a358 := child a355 7873 1
private def a359 := child a355 6143 11
private def a360 := child a355 11903 7
private def a361 := child a355 6007 3
private def a362 := child a355 9011 2
private def a363 := child a355 10337 1
private def a364 := child a242 5171 2
private def a365 := child a242 6007 3
private def a366 := child a242 9011 2
private def a367 := child a241 991 5
private def a368 := child a241 3967 7
private def a369 := child a241 761 1
private def a370 := child a241 1523 2
private def a371 := child a241 563 2
private def a372 := child a241 743 3
private def a373 := child a241 1487 4
private def a374 := child a241 1723 2
private def a375 := child a241 5171 2
private def a376 := child a0 863 5
private def a377 := child a0 3347 2
private def a378 := child a0 647 3
private def a379 := child a0 2591 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga0 : Every [a2,a3] := block (decodeOpcodes 61 8441603655602969375178099519522447) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga1 : Every [a6,a7] := block (decodeOpcodes 2 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga2 : Every [a9,a10] := block (decodeOpcodes 16 621466191627) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga3 : Every [a12,a13,a14] := block (decodeOpcodes 244 2970407367597723564558991835772981637375540362804770005647417447068166601525900158676362351992886862727185322050966830067460820622553440682115420709754126481710530161157836630303356018379456601341972706653029257) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga4 : Every [a15] := block (decodeOpcodes 21 40469321) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha11 : Safe a11 := split a11 (join ga3 ga4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga5 : Every [a16,a17,a18] := block (decodeOpcodes 84 35705947695960016570543257753926887873730461280596615879689622) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha8 : Safe a8 := split a8 (join ga2 (join (singleton ha11) ga5)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga6 : Every [a19,a20,a21,a22] := block (decodeOpcodes 8 26) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5 : Safe a5 := split a5 (join ga1 (join (singleton ha8) ga6)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga7 : Every [a23,a24,a25,a26,a27,a28,a29,a30] := block (decodeOpcodes 117 275348555333639752451113904998510395683752104746497110011766677029441861536832591916) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4 : Safe a4 := split a4 (join (singleton ha5) ga7) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga8 : Every [a31,a32,a33,a34,a35,a36,a37] := block (decodeOpcodes 35 154952198144331275) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1 : Safe a1 := split a1 (join ga0 (join (singleton ha4) ga8)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga9 : Every [a38,a39,a40] := block (decodeOpcodes 20 3026103370891) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga10 : Every [a42,a43] := block (decodeOpcodes 107 28460325977227925305190239259894007979782892652315470703390637651974197635644360593) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga11 : Every [a46,a47,a48] := block (decodeOpcodes 20 61580797674902) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga12 : Every [a50] := block (decodeOpcodes 9 11279) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga13 : Every [a52,a53] := block (decodeOpcodes 20 3497530897) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga14 : Every [a56,a57,a58,a59] := block (decodeOpcodes 18 221514518) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga15 : Every [a61,a62,a63,a64] := block (decodeOpcodes 21 2764180571155) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga16 : Every [a67,a68,a69,a70,a71] := block (decodeOpcodes 77 878517726155457454319742621629778066378562452216530323) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga17 : Every [a72,a73,a74,a75] := block (decodeOpcodes 227 401620784184297290825851705934238149457078467882510272110237504310470383883392165269768998391928571453333262340068715861018531583760722896475166888846280027347164424586870055004689635977183409493) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga18 : Every [a76] := block (decodeOpcodes 89 50913527258019238256461480354231255938970766741897425465262580027817823351505) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha66 : Safe a66 := split a66 (join ga16 (join ga17 ga18)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga19 : Every [a77,a78,a79,a80,a81,a82,a83,a84] := block (decodeOpcodes 192 127609263584181358393329106782107162587541014614249352249370417777650972089360298486494811436384766748659401675210817068452666957885745064799386896) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha65 : Safe a65 := split a65 (join (singleton ha66) ga19) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga20 : Every [a85,a86] := block (decodeOpcodes 2 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha60 : Safe a60 := split a60 (join ga15 (join (singleton ha65) ga20)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga21 : Every [a87,a88,a89] := block (decodeOpcodes 75 479026797836671377709202694114748567709454789484849328661899) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha55 : Safe a55 := split a55 (join ga14 (join (singleton ha60) ga21)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga22 : Every [a90,a91,a92,a93,a94] := block (decodeOpcodes 8 88) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha54 : Safe a54 := split a54 (join (singleton ha55) ga22) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga23 : Every [a95,a96,a97] := block (decodeOpcodes 3 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha51 : Safe a51 := split a51 (join ga13 (join (singleton ha54) ga23)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga24 : Every [a98,a99,a100,a101] := block (decodeOpcodes 16 853658) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha49 : Safe a49 := split a49 (join ga12 (join (singleton ha51) ga24)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga25 : Every [a102,a103,a104,a105] := block (decodeOpcodes 12 6760) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha45 : Safe a45 := split a45 (join ga11 (join (singleton ha49) ga25)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga26 : Every [a106,a107,a108,a109,a110,a111] := block (decodeOpcodes 163 10644130886418012559386501088571424057043750597191159889359790533262542320291382309340176591870597622202683453881845404376331557087402648054229693375540) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha44 : Safe a44 := split a44 (join (singleton ha45) ga26) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga27 : Every [a112] := block (decodeOpcodes 4 11) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga28 : Every [a114] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga29 : Every [a116] := block (decodeOpcodes 18 60739343179) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga30 : Every [a121,a122] := block (decodeOpcodes 22 162149533644851990) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga31 : Every [a124,a125] := block (decodeOpcodes 232 2270125691635832197898459534228586453445066873086522119301424562852026765045391102342437630179566444048726551156591334701395083450132903765642662514787831858271776029188509504760348063865805579275878102837158) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga32 : Every [a126,a127] := block (decodeOpcodes 152 23050723150454205997739754749166791296922009881144819217744444190018708562114498992865566488711916307851038849117778895) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha123 : Safe a123 := split a123 (join ga31 ga32) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga33 : Every [a128] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha120 : Safe a120 := split a120 (join ga30 (join (singleton ha123) ga33)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga34 : Every [a129,a130,a131] := block (decodeOpcodes 5 18) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha119 : Safe a119 := split a119 (join (singleton ha120) ga34) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga35 : Every [a132,a133,a134] := block (decodeOpcodes 3 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha118 : Safe a118 := split a118 (join (singleton ha119) ga35) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga36 : Every [a135,a136,a137] := block (decodeOpcodes 3 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha117 : Safe a117 := split a117 (join (singleton ha118) ga36) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga37 : Every [a140,a141,a142,a143,a144,a145] := block (decodeOpcodes 153 195131340315294042364453528009828499668890975166651265491747572976059546115667841757905651880973235262812500284693) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga38 : Every [a146,a147,a148] := block (decodeOpcodes 206 51483794963684395510928967740859985224183179636620444697055738711945049912370057576443668867784553631388812043043998661583131047539151984881281831901315864784485568390794298201) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha139 : Safe a139 := split a139 (join ga37 ga38) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga39 : Every [a149,a150,a151,a152,a153] := block (decodeOpcodes 72 83849865987363027240551884844160817996679616134300815) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha138 : Safe a138 := split a138 (join (singleton ha139) ga39) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga40 : Every [a154] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga41 : Every [a158,a159,a160,a161] := block (decodeOpcodes 184 3446240577594215999417329274810027188207370706298274512618943916205773149495814339951258596099491831541771532831601176044942813936687174648793) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga42 : Every [a162,a163,a164,a165,a166] := block (decodeOpcodes 227 1812366587551289889366923992737084415364048178944771125471330039882398978956243075031791601095981856302561554215527222489100884067779308638153938579476122347416627890078931540344394490106713) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha157 : Safe a157 := split a157 (join ga41 ga42) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga43 : Every [a167,a168,a169,a170] := block (decodeOpcodes 45 9230723559457370124446638064275994) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha156 : Safe a156 := split a156 (join (singleton ha157) ga43) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga44 : Every [a171,a172,a173,a174] := block (decodeOpcodes 56 3743222378757770708833079812011255285133) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha155 : Safe a155 := split a155 (join (singleton ha156) ga44) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga45 : Every [a175,a176] := block (decodeOpcodes 109 68508641175439259384687506812249251653450092910234302720090208236892247060686398870) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha115 : Safe a115 := split a115 (join ga29 (join (singleton ha117) (join (singleton ha138) (join ga40 (join (singleton ha155) ga45))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga46 : Every [a178,a179] := block (decodeOpcodes 2 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga47 : Every [a181,a182] := block (decodeOpcodes 2 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga48 : Every [a184,a185] := block (decodeOpcodes 35 21510783308650893552655) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga49 : Every [a187] := block (decodeOpcodes 51 64500892416970155735586966799) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga50 : Every [a190,a191,a192] := block (decodeOpcodes 230 58811045995638998838530044627568586033210747336744320869735264871489806041181028601124465425554596332869561577592483379851869182065432998276463271083407611381896721392537291738686865) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga51 : Every [a193,a194,a195,a196] := block (decodeOpcodes 76 4132106883599082935215874356775501886432771528361052058248017) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha189 : Safe a189 := split a189 (join ga50 ga51) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga52 : Every [a197,a198,a199] := block (decodeOpcodes 25 498642701389078) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha188 : Safe a188 := split a188 (join (singleton ha189) ga52) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga53 : Every [a200,a201] := block (decodeOpcodes 2 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha186 : Safe a186 := split a186 (join ga49 (join (singleton ha188) ga53)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga54 : Every [a202,a203] := block (decodeOpcodes 2 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha183 : Safe a183 := split a183 (join ga48 (join (singleton ha186) ga54)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga55 : Every [a204,a205,a206,a207] := block (decodeOpcodes 10 5676) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha180 : Safe a180 := split a180 (join ga47 (join (singleton ha183) ga55)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga56 : Every [a208,a209,a210,a211,a212] := block (decodeOpcodes 15 1190942) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha177 : Safe a177 := split a177 (join ga46 (join (singleton ha180) ga56)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga57 : Every [a213,a214,a215,a216] := block (decodeOpcodes 138 11370066473568433686081640563847933014841107949139750098857504946195387855686631691284816717422782258516967322385827471) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha113 : Safe a113 := split a113 (join ga28 (join (singleton ha115) (join (singleton ha177) ga57))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga58 : Every [a217,a218,a219,a220,a221,a222] := block (decodeOpcodes 23 1512567115529) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha41 : Safe a41 := split a41 (join ga10 (join (singleton ha44) (join ga27 (join (singleton ha113) ga58)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga59 : Every [a225,a226,a227] := block (decodeOpcodes 104 449326045239225751027217820046427020761318039373018395514856672042) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga60 : Every [a228,a229,a230,a231,a232] := block (decodeOpcodes 169 93486106154443846314340981147340292862546000829783786779525058059085660750879149084385722331427440242787783936365885362453) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha224 : Safe a224 := split a224 (join ga59 ga60) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga61 : Every [a233,a234,a235,a236,a237] := block (decodeOpcodes 12 13323) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha223 : Safe a223 := split a223 (join (singleton ha224) ga61) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga62 : Every [a238,a239,a240] := block (decodeOpcodes 116 75167202073148220740628187345043385520984566179930610041605443545755553271943470691045903670802) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga63 : Every [a243] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga64 : Every [a245,a246,a247,a248,a249] := block (decodeOpcodes 212 306305323765637251887936894261790332156463661777645226300248044900013808009727489552214487374530109805836904730458805891531648671610232640738954310464271505881333489232567619147614720527) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga65 : Every [a252,a253,a254,a255,a256,a257] := block (decodeOpcodes 62 914029010625802454264897634304796328) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga66 : Every [a260,a261,a262,a263,a264,a265,a266] := block (decodeOpcodes 243 673782676607612919194757762075403456876095160921233616468750299384570003063024285489427822597762533792705689586885562831082512434934908285303819369512442290676293453615305219892437609935726113342165) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga67 : Every [a267,a268,a269,a270,a271,a272] := block (decodeOpcodes 81 58129493251916085978095996143207553946088640866347469286531913) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha259 : Safe a259 := split a259 (join ga66 ga67) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga68 : Every [a273,a274,a275,a276,a277,a278,a279,a280,a281,a282,a283] := block (decodeOpcodes 44 1386495788154022298402064) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha258 : Safe a258 := split a258 (join (singleton ha259) ga68) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga69 : Every [a284] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha251 : Safe a251 := split a251 (join ga65 (join (singleton ha258) ga69)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga70 : Every [a285,a286,a287,a288,a289] := block (decodeOpcodes 36 342708423799222482528265) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha250 : Safe a250 := split a250 (join (singleton ha251) ga70) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga71 : Every [a290] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga72 : Every [a293,a294,a295,a296,a297] := block (decodeOpcodes 139 44380373083667405048905838386189494218933007585990399477869178125289994757429033720095253744540930199726457133588540) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga73 : Every [a298] := block (decodeOpcodes 201 11988604340186420826036755451686926330980477233133596882002452526362081297380894880106529370299653985022172130416265321116630416208169202806416737233) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha292 : Safe a292 := split a292 (join ga72 ga73) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga74 : Every [a299,a300,a301,a302] := block (decodeOpcodes 4 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha291 : Safe a291 := split a291 (join (singleton ha292) ga74) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha244 : Safe a244 := split a244 (join ga64 (join (singleton ha250) (join ga71 (singleton ha291)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga75 : Every [a303,a304,a305,a306] := block (decodeOpcodes 61 51459763121314612387757703733253399452445586451) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga76 : Every [a308] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga77 : Every [a310,a311] := block (decodeOpcodes 245 412090064991573502901309477737418587847723316356489174939989430565005063595784568457891637497469601469070255459222774941409565300108346219715225492485032792748157628703086700041071363459891203708442) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga78 : Every [a313,a314] := block (decodeOpcodes 2 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga79 : Every [a317] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga80 : Every [a320,a321,a322] := block (decodeOpcodes 169 308000450668057792572902368462860959954680981523212208703226152615931185494951598772905889969042957488670361597692708636846180510) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga81 : Every [a323,a324,a325] := block (decodeOpcodes 206 85351986835942114577391089790113639739543794880207299521311132794442207951750291287816047928615238165007498590036756991305310185339691423210479889951380450093975915143942987) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha319 : Safe a319 := split a319 (join ga80 ga81) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga82 : Every [a326,a327,a328,a329,a330] := block (decodeOpcodes 66 1246184083365222514238242271010629949103338172863092254) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha318 : Safe a318 := split a318 (join (singleton ha319) ga82) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga83 : Every [a331,a332,a333] := block (decodeOpcodes 3 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha316 : Safe a316 := split a316 (join ga79 (join (singleton ha318) ga83)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga84 : Every [a334,a335] := block (decodeOpcodes 2 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha315 : Safe a315 := split a315 (join (singleton ha316) ga84) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha312 : Safe a312 := split a312 (join ga78 (singleton ha315)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga85 : Every [a336] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha309 : Safe a309 := split a309 (join ga77 (join (singleton ha312) ga85)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga86 : Every [a340,a341,a342] := block (decodeOpcodes 254 1802584374129032692853116308481687698162864113971112685472826839376226324979925966803773912564386993305634729875013715316805475746868909513813920751258671213846329374231472194854816985108230586666334734237736896570928250069481337046411) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga87 : Every [a343,a344,a345] := block (decodeOpcodes 74 155654334820312865340565844670267848874634250597479373) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha339 : Safe a339 := split a339 (join ga86 ga87) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga88 : Every [a346,a347,a348,a349,a350] := block (decodeOpcodes 84 52693550248155284911883389847384086966858528075820689723964305775272068481583898) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha338 : Safe a338 := split a338 (join (singleton ha339) ga88) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga89 : Every [a351] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha337 : Safe a337 := split a337 (join (singleton ha338) ga89) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga90 : Every [a352,a353] := block (decodeOpcodes 6 1161) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha307 : Safe a307 := split a307 (join ga76 (join (singleton ha309) (join (singleton ha337) ga90))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga91 : Every [a354] := block (decodeOpcodes 4 651) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga92 : Every [a356,a357,a358,a359,a360,a361,a362,a363] := block (decodeOpcodes 256 5485185908533061094505144740058813824544782587425941711762113030239154145608077644836351698354105747577420909548457613947587428503974066572712634859463373365525688544646994444027210823052655091648166) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha355 : Safe a355 := split a355 ga92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga93 : Every [a364,a365,a366] := block (decodeOpcodes 3 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha242 : Safe a242 := split a242 (join ga63 (join (singleton ha244) (join ga75 (join (singleton ha307) (join ga91 (join (singleton ha355) ga93)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga94 : Every [a367,a368,a369,a370,a371,a372,a373,a374,a375] := block (decodeOpcodes 188 9219738278834680882659949013489158117373369065514582796875822706289823550211719111420364724397668169894686007069951469877923035311384552664200064413306129) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha241 : Safe a241 := split a241 (join (singleton ha242) ga94) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ga95 : Every [a376,a377,a378,a379] := block (decodeOpcodes 8 459) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha0 : Safe a0 := split a0 (join (singleton ha1) (join ga9 (join (singleton ha41) (join (singleton ha223) (join ga62 (join (singleton ha241) ga95)))))) (by decide +kernel)
theorem no383_initial_absent : ¬ Counterexample a0 := ha0

private def b0 : State := with281Initial
private def b1 := child b0 8191 13
private def b2 := child b0 1123 2
private def b3 := child b2 8191 13
private def b4 := child b2 3967 7
private def b5 := child b4 8191 13
private def b6 := child b4 6143 11
private def b7 := child b6 8191 13
private def b8 := child b7 131071 17
private def b9 := child b7 48767 7
private def b10 := child b9 131071 17
private def b11 := child b10 524287 19
private def b12 := child b10 786431 18
private def b13 := child b10 143743 7
private def b14 := child b13 524287 19
private def b15 := child b14 786431 18
private def b16 := child b14 2031103 9
private def b17 := child b14 1572607 8
private def b18 := child b14 2358911 7
private def b19 := child b14 1048447 7
private def b20 := child b14 3121087 6
private def b21 := child b14 1149943 3
private def b22 := child b14 1048573 1
private def b23 := child b14 3145721 1
private def b24 := child b13 786431 18
private def b25 := child b13 2031103 9
private def b26 := child b13 1572607 8
private def b27 := child b13 2358911 7
private def b28 := child b13 262111 5
private def b29 := child b28 524287 19
private def b30 := child b29 786431 18
private def b31 := child b29 2031103 9
private def b32 := child b29 1572607 8
private def b33 := child b29 2358911 7
private def b34 := child b29 3121087 6
private def b35 := child b29 4681631 5
private def b36 := child b29 4194271 5
private def b37 := child b29 1149943 3
private def b38 := child b37 2031103 9
private def b39 := child b37 24373247 11
private def b40 := child b37 1572607 8
private def b41 := child b37 25161727 12
private def b42 := child b37 2358911 7
private def b43 := child b37 3121087 6
private def b44 := child b37 4681631 5
private def b45 := child b37 4194271 5
private def b46 := child b37 16777183 5
private def b47 := child b37 3145721 1
private def b48 := child b37 9199543 3
private def b49 := child b37 6899657 1
private def b50 := child b29 6899663 4
private def b51 := child b29 1048573 1
private def b52 := child b29 3145721 1
private def b53 := child b28 786431 18
private def b54 := child b28 2031103 9
private def b55 := child b28 1572607 8
private def b56 := child b28 2358911 7
private def b57 := child b28 3121087 6
private def b58 := child b28 292601 1
private def b59 := child b28 4681631 5
private def b60 := child b28 4194271 5
private def b61 := child b28 1149943 3
private def b62 := child b28 524221 1
private def b63 := child b13 1048447 7
private def b64 := child b13 196583 3
private def b65 := child b13 292601 1
private def b66 := child b13 1149943 3
private def b67 := child b10 262111 5
private def b68 := child b10 1048447 7
private def b69 := child b10 196583 3
private def b70 := child b10 292601 1
private def b71 := child b9 524287 19
private def b72 := child b9 143743 7
private def b73 := child b9 126943 5
private def b74 := child b73 131071 17
private def b75 := child b74 524287 19
private def b76 := child b74 786431 18
private def b77 := child b74 1724927 9
private def b78 := child b74 1572607 8
private def b79 := child b74 2358911 7
private def b80 := child b74 262111 5
private def b81 := child b80 524287 19
private def b82 := child b81 1724927 9
private def b83 := child b81 27598847 13
private def b84 := child b81 1572607 8
private def b85 := child b81 25161727 12
private def b86 := child b81 2358911 7
private def b87 := child b81 3121087 6
private def b88 := child b81 4681631 5
private def b89 := child b81 16248703 7
private def b90 := child b81 4194271 5
private def b91 := child b81 16777183 5
private def b92 := child b81 3145721 1
private def b93 := child b80 786431 18
private def b94 := child b80 1724927 9
private def b95 := child b80 1572607 8
private def b96 := child b80 2358911 7
private def b97 := child b80 3121087 6
private def b98 := child b80 4681631 5
private def b99 := child b80 4194271 5
private def b100 := child b80 524221 1
private def b101 := child b74 1048447 7
private def b102 := child b74 196583 3
private def b103 := child b74 292601 1
private def b104 := child b73 524287 19
private def b105 := child b73 786431 18
private def b106 := child b73 143743 7
private def b107 := child b106 524287 19
private def b108 := child b106 786431 18
private def b109 := child b106 1572607 8
private def b110 := child b106 262111 5
private def b111 := child b110 524287 19
private def b112 := child b110 786431 18
private def b113 := child b110 1572607 8
private def b114 := child b110 2358911 7
private def b115 := child b110 3121087 6
private def b116 := child b110 4681631 5
private def b117 := child b110 1149943 3
private def b118 := child b110 524221 1
private def b119 := child b106 1048447 7
private def b120 := child b106 196583 3
private def b121 := child b106 292601 1
private def b122 := child b106 1149943 3
private def b123 := child b73 262111 5
private def b124 := child b73 1048447 7
private def b125 := child b73 196583 3
private def b126 := child b73 292601 1
private def b127 := child b9 262111 5
private def b128 := child b9 196583 3
private def b129 := child b9 292601 1
private def b130 := child b7 195071 9
private def b131 := child b7 73727 13
private def b132 := child b7 294911 15
private def b133 := child b7 143743 7
private def b134 := child b7 26951 3
private def b135 := child b134 524287 19
private def b136 := child b135 786431 18
private def b137 := child b135 780287 11
private def b138 := child b135 2031103 9
private def b139 := child b135 3022853 1
private def b140 := child b135 1572607 8
private def b141 := child b135 3120643 2
private def b142 := child b135 2358911 7
private def b143 := child b135 1048447 7
private def b144 := child b135 646823 3
private def b145 := child b135 1293647 4
private def b146 := child b135 5174591 6
private def b147 := child b135 1048573 1
private def b148 := child b135 3145721 1
private def b149 := child b134 786431 18
private def b150 := child b134 195071 9
private def b151 := child b134 780287 11
private def b152 := child b134 2031103 9
private def b153 := child b134 3022853 1
private def b154 := child b134 1572607 8
private def b155 := child b134 2358911 7
private def b156 := child b134 262111 5
private def b157 := child b134 1048447 7
private def b158 := child b134 196583 3
private def b159 := child b134 646823 3
private def b160 := child b134 1293647 4
private def b161 := child b7 40427 2
private def b162 := child b161 131071 17
private def b163 := child b161 524287 19
private def b164 := child b161 126943 5
private def b165 := child b161 262111 5
private def b166 := child b161 646831 4
private def b167 := child b7 126943 5
private def b168 := child b7 23801 1
private def b169 := child b7 142811 2
private def b170 := child b7 24571 2
private def b171 := child b170 786431 18
private def b172 := child b170 780287 11
private def b173 := child b170 4681727 12
private def b174 := child b170 1140967 3
private def b175 := child b170 1724927 9
private def b176 := child b170 6845807 4
private def b177 := child b170 2567177 1
private def b178 := child b170 2031103 9
private def b179 := child b170 3022853 1
private def b180 := child b170 8909881 1
private def b181 := child b170 1048447 7
private def b182 := child b181 18874367 21
private def b183 := child b181 4681727 12
private def b184 := child b181 1724927 9
private def b185 := child b181 6845807 4
private def b186 := child b181 2567177 1
private def b187 := child b181 2031103 9
private def b188 := child b181 16121887 5
private def b189 := child b181 24373247 11
private def b190 := child b181 3022853 1
private def b191 := child b181 8909881 1
private def b192 := child b181 6241033 1
private def b193 := child b181 4717631 6
private def b194 := child b181 9435263 7
private def b195 := child b181 1769111 3
private def b196 := child b181 2096893 1
private def b197 := child b181 6290681 1
private def b198 := child b170 786271 5
private def b199 := child b170 6241033 1
private def b200 := child b170 4717631 6
private def b201 := child b170 9435263 7
private def b202 := child b170 1769111 3
private def b203 := child b7 36857 1
private def b204 := child b203 131071 17
private def b205 := child b204 524287 19
private def b206 := child b205 786431 18
private def b207 := child b205 780287 11
private def b208 := child b205 1140967 3
private def b209 := child b205 1724927 9
private def b210 := child b205 2031103 9
private def b211 := child b205 3022853 1
private def b212 := child b205 1048447 7
private def b213 := child b205 589711 4
private def b214 := child b213 786431 18
private def b215 := child b214 1140967 3
private def b216 := child b214 2031103 9
private def b217 := child b214 1048447 7
private def b218 := child b214 4194271 5
private def b219 := child b214 1048573 1
private def b220 := child b214 1179421 1
private def b221 := child b213 780287 11
private def b222 := child b213 1140967 3
private def b223 := child b213 1724927 9
private def b224 := child b213 2031103 9
private def b225 := child b213 3022853 1
private def b226 := child b213 1048447 7
private def b227 := child b226 1140967 3
private def b228 := child b227 2031103 9
private def b229 := child b227 4194271 5
private def b230 := child b227 3145721 1
private def b231 := child b227 1179421 1
private def b232 := child b231 2031103 9
private def b233 := child b231 4194271 5
private def b234 := child b231 3145721 1
private def b235 := child b231 2096893 1
private def b236 := child b231 6290681 1
private def b237 := child b231 2358841 1
private def b238 := child b227 2096893 1
private def b239 := child b227 6290681 1
private def b240 := child b226 1724927 9
private def b241 := child b226 2031103 9
private def b242 := child b226 3022853 1
private def b243 := child b226 4194271 5
private def b244 := child b226 1048573 1
private def b245 := child b244 1140967 3
private def b246 := child b244 1724927 9
private def b247 := child b244 6845807 4
private def b248 := child b244 2031103 9
private def b249 := child b244 3022853 1
private def b250 := child b244 8909881 1
private def b251 := child b244 4194271 5
private def b252 := child b244 1179421 1
private def b253 := child b252 1724927 9
private def b254 := child b252 6845807 4
private def b255 := child b252 2031103 9
private def b256 := child b255 6845807 4
private def b257 := child b255 4194271 5
private def b258 := child b255 2096893 1
private def b259 := child b255 6290681 1
private def b260 := child b255 6291437 1
private def b261 := child b255 2358841 1
private def b262 := child b255 16248823 3
private def b263 := child b252 3022853 1
private def b264 := child b252 8909881 1
private def b265 := child b252 4194271 5
private def b266 := child b252 2096893 1
private def b267 := child b266 6845807 4
private def b268 := child b266 16121887 5
private def b269 := child b266 24373247 11
private def b270 := child b266 3022853 1
private def b271 := child b266 8909881 1
private def b272 := child b266 4194271 5
private def b273 := child b266 6291437 1
private def b274 := child b266 2358841 1
private def b275 := child b274 49938431 17
private def b276 := child b274 27598847 13
private def b277 := child b274 6845807 4
private def b278 := child b274 27383231 6
private def b279 := child b274 54766463 7
private def b280 := child b274 16121887 5
private def b281 := child b274 24373247 11
private def b282 := child b274 3022853 1
private def b283 := child b274 8909881 1
private def b284 := child b274 4194271 5
private def b285 := child b274 33292033 1
private def b286 := child b274 6291437 1
private def b287 := child b274 12581357 1
private def b288 := child b274 18870727 3
private def b289 := child b266 12581357 1
private def b290 := child b252 6290681 1
private def b291 := child b252 6291437 1
private def b292 := child b252 2358841 1
private def b293 := child b244 2096893 1
private def b294 := child b244 6290681 1
private def b295 := child b244 6291437 1
private def b296 := child b226 3145721 1
private def b297 := child b226 1179421 1
private def b298 := child b226 2096893 1
private def b299 := child b226 6290681 1
private def b300 := child b213 4194271 5
private def b301 := child b213 1048573 1
private def b302 := child b213 3145721 1
private def b303 := child b213 1179421 1
private def b304 := child b205 1048573 1
private def b305 := child b205 3145721 1
private def b306 := child b204 786431 18
private def b307 := child b204 195071 9
private def b308 := child b204 780287 11
private def b309 := child b204 143743 7
private def b310 := child b204 1140967 3
private def b311 := child b204 1724927 9
private def b312 := child b204 2031103 9
private def b313 := child b204 262111 5
private def b314 := child b313 524287 19
private def b315 := child b314 786431 18
private def b316 := child b314 780287 11
private def b317 := child b314 1140967 3
private def b318 := child b314 1724927 9
private def b319 := child b314 6845807 4
private def b320 := child b314 2031103 9
private def b321 := child b314 3022853 1
private def b322 := child b314 8909881 1
private def b323 := child b314 589711 4
private def b324 := child b314 7076543 6
private def b325 := child b314 4194271 5
private def b326 := child b314 1048573 1
private def b327 := child b314 3145721 1
private def b328 := child b313 786431 18
private def b329 := child b313 780287 11
private def b330 := child b313 1140967 3
private def b331 := child b313 1724927 9
private def b332 := child b313 2031103 9
private def b333 := child b313 3022853 1
private def b334 := child b313 589711 4
private def b335 := child b313 442283 2
private def b336 := child b313 4194271 5
private def b337 := child b313 524221 1
private def b338 := child b204 1048447 7
private def b339 := child b204 196583 3
private def b340 := child b339 524287 19
private def b341 := child b339 1140967 3
private def b342 := child b339 2031103 9
private def b343 := child b339 589711 4
private def b344 := child b339 4194271 5
private def b345 := child b339 3145327 4
private def b346 := child b204 589711 4
private def b347 := child b204 442283 2
private def b348 := child b203 524287 19
private def b349 := child b203 786431 18
private def b350 := child b203 195071 9
private def b351 := child b203 780287 11
private def b352 := child b203 143743 7
private def b353 := child b352 524287 19
private def b354 := child b353 786431 18
private def b355 := child b353 780287 11
private def b356 := child b353 2031103 9
private def b357 := child b353 1048447 7
private def b358 := child b353 589711 4
private def b359 := child b358 786431 18
private def b360 := child b358 780287 11
private def b361 := child b358 2031103 9
private def b362 := child b358 3022853 1
private def b363 := child b358 1048447 7
private def b364 := child b363 2031103 9
private def b365 := child b363 3022853 1
private def b366 := child b363 1149943 3
private def b367 := child b363 1048573 1
private def b368 := child b363 3145721 1
private def b369 := child b363 1179421 1
private def b370 := child b363 2096893 1
private def b371 := child b358 1149943 3
private def b372 := child b358 1048573 1
private def b373 := child b358 3145721 1
private def b374 := child b358 1179421 1
private def b375 := child b353 1149943 3
private def b376 := child b353 1048573 1
private def b377 := child b352 786431 18
private def b378 := child b352 195071 9
private def b379 := child b352 780287 11
private def b380 := child b352 262111 5
private def b381 := child b380 524287 19
private def b382 := child b380 786431 18
private def b383 := child b380 780287 11
private def b384 := child b380 2031103 9
private def b385 := child b380 3022853 1
private def b386 := child b380 589711 4
private def b387 := child b380 442283 2
private def b388 := child b380 1149943 3
private def b389 := child b380 524221 1
private def b390 := child b352 1048447 7
private def b391 := child b352 196583 3
private def b392 := child b352 589711 4
private def b393 := child b352 442283 2
private def b394 := child b352 1149943 3
private def b395 := child b203 126943 5
private def b396 := child b395 524287 19
private def b397 := child b396 786431 18
private def b398 := child b396 780287 11
private def b399 := child b396 1140967 3
private def b400 := child b396 1724927 9
private def b401 := child b396 1048447 7
private def b402 := child b396 589711 4
private def b403 := child b402 786431 18
private def b404 := child b402 780287 11
private def b405 := child b402 1140967 3
private def b406 := child b402 1724927 9
private def b407 := child b402 1048447 7
private def b408 := child b402 1048573 1
private def b409 := child b402 3145721 1
private def b410 := child b402 1179421 1
private def b411 := child b396 1048573 1
private def b412 := child b396 3145721 1
private def b413 := child b395 786431 18
private def b414 := child b395 195071 9
private def b415 := child b395 780287 11
private def b416 := child b395 143743 7
private def b417 := child b395 1140967 3
private def b418 := child b395 1724927 9
private def b419 := child b395 262111 5
private def b420 := child b395 1048447 7
private def b421 := child b395 196583 3
private def b422 := child b395 589711 4
private def b423 := child b395 442283 2
private def b424 := child b203 262111 5
private def b425 := child b203 1048447 7
private def b426 := child b203 196583 3
private def b427 := child b203 589711 4
private def b428 := child b203 442283 2
private def b429 := child b7 110573 1
private def b430 := child b7 262111 5
private def b431 := child b7 196583 3
private def b432 := child b6 48767 7
private def b433 := child b6 73727 13
private def b434 := child b6 18287 4
private def b435 := child b6 6737 1
private def b436 := child b6 26951 3
private def b437 := child b6 40427 2
private def b438 := child b6 7933 1
private def b439 := child b438 131071 17
private def b440 := child b438 48767 7
private def b441 := child b440 131071 17
private def b442 := child b441 524287 19
private def b443 := child b441 786431 18
private def b444 := child b441 143743 7
private def b445 := child b444 524287 19
private def b446 := child b445 786431 18
private def b447 := child b445 1572607 8
private def b448 := child b445 2358911 7
private def b449 := child b445 1015423 7
private def b450 := child b445 761567 5
private def b451 := child b445 3121087 6
private def b452 := child b445 4681631 5
private def b453 := child b445 4194271 5
private def b454 := child b445 1149943 3
private def b455 := child b445 6899663 4
private def b456 := child b445 1048573 1
private def b457 := child b445 3145721 1
private def b458 := child b444 786431 18
private def b459 := child b444 1572607 8
private def b460 := child b444 2358911 7
private def b461 := child b444 1015423 7
private def b462 := child b444 761567 5
private def b463 := child b444 3121087 6
private def b464 := child b444 4681631 5
private def b465 := child b444 4194271 5
private def b466 := child b444 1149943 3
private def b467 := child b441 1015423 7
private def b468 := child b441 190391 3
private def b469 := child b441 761567 5
private def b470 := child b441 292601 1
private def b471 := child b440 524287 19
private def b472 := child b440 143743 7
private def b473 := child b440 63463 3
private def b474 := child b440 190391 3
private def b475 := child b440 761567 5
private def b476 := child b440 292601 1
private def b477 := child b438 195071 9
private def b478 := child b438 73727 13
private def b479 := child b438 294911 15
private def b480 := child b438 143743 7
private def b481 := child b438 26951 3
private def b482 := child b438 40427 2
private def b483 := child b438 36857 1
private def b484 := child b483 131071 17
private def b485 := child b484 524287 19
private def b486 := child b484 786431 18
private def b487 := child b484 780287 11
private def b488 := child b484 1140967 3
private def b489 := child b484 1724927 9
private def b490 := child b484 1015423 7
private def b491 := child b484 761567 5
private def b492 := child b484 589711 4
private def b493 := child b484 442283 2
private def b494 := child b484 4194271 5
private def b495 := child b483 524287 19
private def b496 := child b483 786431 18
private def b497 := child b483 195071 9
private def b498 := child b483 780287 11
private def b499 := child b483 143743 7
private def b500 := child b483 1140967 3
private def b501 := child b483 1015423 7
private def b502 := child b483 190391 3
private def b503 := child b483 761567 5
private def b504 := child b483 589711 4
private def b505 := child b483 442283 2
private def b506 := child b438 110573 1
private def b507 := child b438 63463 3
private def b508 := child b507 131071 17
private def b509 := child b508 524287 19
private def b510 := child b508 786431 18
private def b511 := child b508 195071 9
private def b512 := child b508 780287 11
private def b513 := child b508 294911 15
private def b514 := child b508 143743 7
private def b515 := child b514 524287 19
private def b516 := child b514 786431 18
private def b517 := child b514 195071 9
private def b518 := child b514 780287 11
private def b519 := child b514 294911 15
private def b520 := child b514 1572607 8
private def b521 := child b514 884591 4
private def b522 := child b514 380777 1
private def b523 := child b522 524287 19
private def b524 := child b523 786431 18
private def b525 := child b523 780287 11
private def b526 := child b523 1572607 8
private def b527 := child b523 3120643 2
private def b528 := child b523 2358911 7
private def b529 := child b523 4194271 5
private def b530 := child b523 1149943 3
private def b531 := child b523 1523107 2
private def b532 := child b523 1048573 1
private def b533 := child b523 3145721 1
private def b534 := child b522 786431 18
private def b535 := child b522 780287 11
private def b536 := child b522 1572607 8
private def b537 := child b522 2358911 7
private def b538 := child b522 1149943 3
private def b539 := child b522 1523107 2
private def b540 := child b514 1142333 1
private def b541 := child b514 1149943 3
private def b542 := child b508 1140967 3
private def b543 := child b508 884591 4
private def b544 := child b508 380777 1
private def b545 := child b508 1142333 1
private def b546 := child b507 524287 19
private def b547 := child b507 195071 9
private def b548 := child b507 73727 13
private def b549 := child b507 294911 15
private def b550 := child b507 143743 7
private def b551 := child b507 110573 1
private def b552 := child b507 380777 1
private def b553 := child b438 190391 3
private def b554 := child b6 23801 1
private def b555 := child b6 24571 2
private def b556 := child b6 36857 1
private def b557 := child b4 48767 7
private def b558 := child b4 18287 4
private def b559 := child b4 6911 8
private def b560 := child b4 27647 10
private def b561 := child b4 6857 1
private def b562 := child b4 27431 3
private def b563 := child b4 6737 1
private def b564 := child b563 8191 13
private def b565 := child b564 131071 17
private def b566 := child b564 48767 7
private def b567 := child b564 195071 9
private def b568 := child b564 73727 13
private def b569 := child b564 18287 4
private def b570 := child b564 126943 5
private def b571 := child b564 23801 1
private def b572 := child b571 131071 17
private def b573 := child b571 524287 19
private def b574 := child b571 786431 18
private def b575 := child b571 195071 9
private def b576 := child b571 780287 11
private def b577 := child b571 107791 4
private def b578 := child b571 262111 5
private def b579 := child b571 196583 3
private def b580 := child b571 95203 2
private def b581 := child b571 285611 2
private def b582 := child b571 571223 3
private def b583 := child b564 142811 2
private def b584 := child b564 26947 2
private def b585 := child b584 131071 17
private def b586 := child b585 524287 19
private def b587 := child b585 786431 18
private def b588 := child b585 195071 9
private def b589 := child b585 780287 11
private def b590 := child b585 294911 15
private def b591 := child b585 142811 2
private def b592 := child b585 262111 5
private def b593 := child b585 1048447 7
private def b594 := child b585 196583 3
private def b595 := child b585 589751 3
private def b596 := child b585 970091 2
private def b597 := child b584 524287 19
private def b598 := child b584 786431 18
private def b599 := child b584 195071 9
private def b600 := child b584 780287 11
private def b601 := child b584 73727 13
private def b602 := child b584 294911 15
private def b603 := child b584 126943 5
private def b604 := child b603 131071 17
private def b605 := child b604 524287 19
private def b606 := child b605 786431 18
private def b607 := child b605 780287 11
private def b608 := child b605 4681727 12
private def b609 := child b605 1048447 7
private def b610 := child b609 4681727 12
private def b611 := child b609 13796863 9
private def b612 := child b609 2586911 5
private def b613 := child b609 4194271 5
private def b614 := child b609 1048573 1
private def b615 := child b614 49938431 17
private def b616 := child b614 18874367 21
private def b617 := child b614 4681727 12
private def b618 := child b614 13796863 9
private def b619 := child b614 27378151 3
private def b620 := child b614 20533613 1
private def b621 := child b614 31042943 7
private def b622 := child b614 61600841 1
private def b623 := child b614 16248703 7
private def b624 := child b614 48746111 7
private def b625 := child b614 18279791 4
private def b626 := child b614 36559583 5
private def b627 := child b614 4194271 5
private def b628 := child b627 49938431 17
private def b629 := child b627 18874367 21
private def b630 := child b627 27378151 3
private def b631 := child b627 82781183 10
private def b632 := child b627 165562367 11
private def b633 := child b627 20533613 1
private def b634 := child b627 164268911 4
private def b635 := child b627 328537823 5
private def b636 := child b627 31042943 7
private def b637 := child b627 61600841 1
private def b638 := child b627 259979263 11
private def b639 := child b627 48746111 7
private def b640 := child b627 36559583 5
private def b641 := child b627 150976367 4
private def b642 := child b627 18874313 1
private def b643 := child b627 33554167 3
private def b644 := child b643 49938431 17
private def b645 := child b643 799014911 21
private def b646 := child b643 599261183 19
private def b647 := child b643 82781183 10
private def b648 := child b643 165562367 11
private def b649 := child b643 164268911 4
private def b650 := child b643 328537823 5
private def b651 := child b643 61600841 1
private def b652 := child b643 259979263 11
private def b653 := child b643 48746111 7
private def b654 := child b643 402603647 7
private def b655 := child b643 150976367 4
private def b656 := child b643 201325001 1
private def b657 := child b643 805300007 3
private def b658 := child b614 67108351 9
private def b659 := child b614 33292033 1
private def b660 := child b614 6290681 1
private def b661 := child b614 6291437 1
private def b662 := child b614 18874313 1
private def b663 := child b609 3145721 1
private def b664 := child b609 2096893 1
private def b665 := child b664 18874367 21
private def b666 := child b664 4681727 12
private def b667 := child b664 13796863 9
private def b668 := child b664 2586911 5
private def b669 := child b664 20533613 1
private def b670 := child b664 16248703 7
private def b671 := child b664 18279791 4
private def b672 := child b664 4194271 5
private def b673 := child b664 16777183 5
private def b674 := child b664 3145721 1
private def b675 := child b664 12581357 1
private def b676 := child b609 6290681 1
private def b677 := child b605 589751 3
private def b678 := child b605 2586911 5
private def b679 := child b605 970091 2
private def b680 := child b605 4194271 5
private def b681 := child b605 1048573 1
private def b682 := child b605 3145721 1
private def b683 := child b604 786431 18
private def b684 := child b604 780287 11
private def b685 := child b604 294911 15
private def b686 := child b604 262111 5
private def b687 := child b686 49938431 17
private def b688 := child b686 18874367 21
private def b689 := child b686 4681727 12
private def b690 := child b686 13796863 9
private def b691 := child b686 27378151 3
private def b692 := child b686 20533613 1
private def b693 := child b686 31042943 7
private def b694 := child b686 16248703 7
private def b695 := child b686 48746111 7
private def b696 := child b686 18279791 4
private def b697 := child b686 36559583 5
private def b698 := child b686 4194271 5
private def b699 := child b686 33292033 1
private def b700 := child b686 4717997 1
private def b701 := child b686 37743983 4
private def b702 := child b604 1048447 7
private def b703 := child b604 589751 3
private def b704 := child b604 2586911 5
private def b705 := child b604 970091 2
private def b706 := child b604 4194271 5
private def b707 := child b603 524287 19
private def b708 := child b603 786431 18
private def b709 := child b603 195071 9
private def b710 := child b603 780287 11
private def b711 := child b603 294911 15
private def b712 := child b603 262111 5
private def b713 := child b603 1048447 7
private def b714 := child b603 196583 3
private def b715 := child b603 589751 3
private def b716 := child b603 970091 2
private def b717 := child b584 142811 2
private def b718 := child b584 262111 5
private def b719 := child b584 196583 3
private def b720 := child b584 589751 3
private def b721 := child b564 107791 4
private def b722 := child b564 262111 5
private def b723 := child b564 196583 3
private def b724 := child b563 48767 7
private def b725 := child b563 73727 13
private def b726 := child b563 18287 4
private def b727 := child b563 7933 1
private def b728 := child b727 131071 17
private def b729 := child b727 48767 7
private def b730 := child b727 195071 9
private def b731 := child b727 73727 13
private def b732 := child b727 26947 2
private def b733 := child b727 107791 4
private def b734 := child b727 63463 3
private def b735 := child b727 190391 3
private def b736 := child b563 23801 1
private def b737 := child b563 26947 2
private def b738 := child b4 26951 3
private def b739 := child b4 40427 2
private def b740 := child b4 7933 1
private def b741 := child b740 8191 13
private def b742 := child b741 131071 17
private def b743 := child b741 48767 7
private def b744 := child b741 195071 9
private def b745 := child b741 73727 13
private def b746 := child b741 18287 4
private def b747 := child b746 131071 17
private def b748 := child b747 524287 19
private def b749 := child b747 786431 18
private def b750 := child b747 143743 7
private def b751 := child b750 524287 19
private def b752 := child b750 786431 18
private def b753 := child b750 1015423 7
private def b754 := child b750 190391 3
private def b755 := child b750 761567 5
private def b756 := child b750 262111 5
private def b757 := child b756 524287 19
private def b758 := child b756 786431 18
private def b759 := child b756 1015423 7
private def b760 := child b756 761567 5
private def b761 := child b756 438887 3
private def b762 := child b756 1149943 3
private def b763 := child b756 524221 1
private def b764 := child b763 524287 19
private def b765 := child b764 786431 18
private def b766 := child b764 1015423 7
private def b767 := child b764 761567 5
private def b768 := child b764 4681471 8
private def b769 := child b764 3511103 6
private def b770 := child b764 4194271 5
private def b771 := child b764 1149943 3
private def b772 := child b764 6899663 4
private def b773 := child b764 1048573 1
private def b774 := child b764 3145721 1
private def b775 := child b763 786431 18
private def b776 := child b763 1015423 7
private def b777 := child b763 761567 5
private def b778 := child b763 3511103 6
private def b779 := child b763 1149943 3
private def b780 := child b750 1048447 7
private def b781 := child b750 196583 3
private def b782 := child b750 438887 3
private def b783 := child b750 1149943 3
private def b784 := child b747 190391 3
private def b785 := child b747 761567 5
private def b786 := child b747 262111 5
private def b787 := child b747 196583 3
private def b788 := child b747 438887 3
private def b789 := child b746 524287 19
private def b790 := child b746 143743 7
private def b791 := child b746 63463 3
private def b792 := child b746 190391 3
private def b793 := child b746 262111 5
private def b794 := child b746 196583 3
private def b795 := child b746 109721 1
private def b796 := child b746 438887 3
private def b797 := child b741 27647 10
private def b798 := child b741 27431 3
private def b799 := child b741 143743 7
private def b800 := child b741 26951 3
private def b801 := child b800 131071 17
private def b802 := child b800 48767 7
private def b803 := child b800 195071 9
private def b804 := child b800 73727 13
private def b805 := child b800 294911 15
private def b806 := child b800 63463 3
private def b807 := child b800 190391 3
private def b808 := child b800 262111 5
private def b809 := child b800 196583 3
private def b810 := child b741 40427 2
private def b811 := child b741 121283 2
private def b812 := child b741 63463 3
private def b813 := child b741 190391 3
private def b814 := child b741 16381 1
private def b815 := child b814 131071 17
private def b816 := child b815 524287 19
private def b817 := child b815 786431 18
private def b818 := child b815 195071 9
private def b819 := child b818 524287 19
private def b820 := child b818 786431 18
private def b821 := child b818 294911 15
private def b822 := child b818 1724927 9
private def b823 := child b818 1015423 7
private def b824 := child b818 761567 5
private def b825 := child b818 2284703 5
private def b826 := child b818 393143 3
private def b827 := child b815 780287 11
private def b828 := child b815 294911 15
private def b829 := child b815 442367 14
private def b830 := child b815 877823 8
private def b831 := child b815 143743 7
private def b832 := child b831 524287 19
private def b833 := child b832 786431 18
private def b834 := child b833 49938431 17
private def b835 := child b833 18874367 21
private def b836 := child b833 4681727 12
private def b837 := child b833 36555263 9
private def b838 := child b833 33548287 11
private def b839 := child b833 66572383 5
private def b840 := child b833 12482321 1
private def b841 := child b833 49929287 3
private def b842 := child b833 75483647 9
private def b843 := child b833 4194271 5
private def b844 := child b843 49938431 17
private def b845 := child b843 128958847 7
private def b846 := child b843 194961407 13
private def b847 := child b843 36555263 9
private def b848 := child b843 33548287 11
private def b849 := child b843 66572383 5
private def b850 := child b843 49929287 3
private def b851 := child b843 75483647 9
private def b852 := child b843 219064331 2
private def b853 := child b843 37748663 3
private def b854 := child b843 75497327 4
private def b855 := child b843 301989503 7
private def b856 := child b843 56623031 3
private def b857 := child b843 226492127 5
private def b858 := child b843 33554167 3
private def b859 := child b858 49938431 17
private def b860 := child b858 799014911 21
private def b861 := child b858 599261183 19
private def b862 := child b858 128958847 7
private def b863 := child b858 194961407 13
private def b864 := child b858 66572383 5
private def b865 := child b858 49929287 3
private def b866 := child b858 75483647 9
private def b867 := child b858 1039603783 3
private def b868 := child b858 584171551 5
private def b869 := child b858 883156991 11
private def b870 := child b858 219064331 2
private def b871 := child b858 805304831 9
private def b872 := child b858 799013387 2
private def b873 := child b858 75497327 4
private def b874 := child b858 301989503 7
private def b875 := child b858 56623031 3
private def b876 := child b858 226492127 5
private def b877 := child b858 201325001 1
private def b878 := child b858 805300007 3
private def b879 := child b833 67108351 9
private def b880 := child b833 33292033 1
private def b881 := child b833 6899663 4
private def b882 := child b833 16777183 5
private def b883 := child b833 37748663 3
private def b884 := child b833 75497327 4
private def b885 := child b833 9437171 2
private def b886 := child b833 18874343 3
private def b887 := child b833 56623031 3
private def b888 := child b832 780287 11
private def b889 := child b888 18874367 21
private def b890 := child b888 36555263 9
private def b891 := child b888 33548287 11
private def b892 := child b888 4194271 5
private def b893 := child b888 67108351 9
private def b894 := child b888 6899663 4
private def b895 := child b888 16777183 5
private def b896 := child b888 37748663 3
private def b897 := child b888 9363443 2
private def b898 := child b832 4681727 12
private def b899 := child b832 877823 8
private def b900 := child b832 7022591 11
private def b901 := child b832 1015423 7
private def b902 := child b901 18874367 21
private def b903 := child b901 4681727 12
private def b904 := child b901 7022591 11
private def b905 := child b901 33548287 11
private def b906 := child b901 12482321 1
private def b907 := child b901 28306367 6
private def b908 := child b901 4194271 5
private def b909 := child b908 49938431 17
private def b910 := child b908 18874367 21
private def b911 := child b908 4681727 12
private def b912 := child b908 7022591 11
private def b913 := child b908 33548287 11
private def b914 := child b908 12482321 1
private def b915 := child b908 49929287 3
private def b916 := child b908 28306367 6
private def b917 := child b908 6899663 4
private def b918 := child b917 49938431 17
private def b919 := child b917 18874367 21
private def b920 := child b917 33548287 11
private def b921 := child b917 66572383 5
private def b922 := child b917 12482321 1
private def b923 := child b917 49929287 3
private def b924 := child b917 75483647 9
private def b925 := child b917 16777183 5
private def b926 := child b917 37748663 3
private def b927 := child b917 75497327 4
private def b928 := child b917 8123383 3
private def b929 := child b917 36555227 2
private def b930 := child b917 33554167 3
private def b931 := child b917 41397977 1
private def b932 := child b908 31048487 3
private def b933 := child b908 16777183 5
private def b934 := child b908 37748663 3
private def b935 := child b908 8123383 3
private def b936 := child b908 36555227 2
private def b937 := child b908 33554167 3
private def b938 := child b901 33292033 1
private def b939 := child b901 14155667 2
private def b940 := child b901 6899663 4
private def b941 := child b901 31048487 3
private def b942 := child b901 16777183 5
private def b943 := child b901 3145721 1
private def b944 := child b901 37748663 3
private def b945 := child b901 8123383 3
private def b946 := child b901 36555227 2
private def b947 := child b832 761567 5
private def b948 := child b947 49938431 17
private def b949 := child b947 18874367 21
private def b950 := child b947 4681727 12
private def b951 := child b947 33548287 11
private def b952 := child b947 66572383 5
private def b953 := child b947 12482321 1
private def b954 := child b947 49929287 3
private def b955 := child b947 75483647 9
private def b956 := child b947 4194271 5
private def b957 := child b947 67108351 9
private def b958 := child b947 33292033 1
private def b959 := child b947 6899663 4
private def b960 := child b947 16777183 5
private def b961 := child b947 37748663 3
private def b962 := child b947 75497327 4
private def b963 := child b947 48740287 6
private def b964 := child b947 4569401 1
private def b965 := child b947 9138803 2
private def b966 := child b947 18277607 3
private def b967 := child b832 2284703 5
private def b968 := child b832 12482321 1
private def b969 := child b832 884573 1
private def b970 := child b832 4194271 5
private def b971 := child b832 1149943 3
private def b972 := child b971 18874367 21
private def b973 := child b971 4681727 12
private def b974 := child b971 7022591 11
private def b975 := child b971 2284703 5
private def b976 := child b971 12482321 1
private def b977 := child b971 28306367 6
private def b978 := child b971 4194271 5
private def b979 := child b971 14155667 2
private def b980 := child b971 16777183 5
private def b981 := child b971 3145721 1
private def b982 := child b981 49938431 17
private def b983 := child b981 18874367 21
private def b984 := child b981 4681727 12
private def b985 := child b981 36555263 9
private def b986 := child b981 33548287 11
private def b987 := child b981 12482321 1
private def b988 := child b981 49929287 3
private def b989 := child b981 4194271 5
private def b990 := child b989 49938431 17
private def b991 := child b989 18874367 21
private def b992 := child b989 128958847 7
private def b993 := child b989 36555263 9
private def b994 := child b989 33548287 11
private def b995 := child b989 66572383 5
private def b996 := child b989 12482321 1
private def b997 := child b989 49929287 3
private def b998 := child b989 75483647 9
private def b999 := child b989 9199543 3
private def b1000 := child b989 41397947 2
private def b1001 := child b989 37748651 2
private def b1002 := child b989 33554167 3
private def b1003 := child b981 33292033 1
private def b1004 := child b981 9199543 3
private def b1005 := child b981 6899657 1
private def b1006 := child b981 41397947 2
private def b1007 := child b981 37748651 2
private def b1008 := child b971 9199543 3
private def b1009 := child b971 6899657 1
private def b1010 := child b832 6899663 4
private def b1011 := child b832 1048573 1
private def b1012 := child b1011 18874367 21
private def b1013 := child b1011 4681727 12
private def b1014 := child b1011 7022591 11
private def b1015 := child b1011 2284703 5
private def b1016 := child b1011 33548287 11
private def b1017 := child b1011 12482321 1
private def b1018 := child b1011 28306367 6
private def b1019 := child b1011 4194271 5
private def b1020 := child b1011 33292033 1
private def b1021 := child b1011 14155667 2
private def b1022 := child b1011 6899663 4
private def b1023 := child b1011 31048487 3
private def b1024 := child b1011 6291437 1
private def b1025 := child b1011 18874313 1
private def b1026 := child b832 3145721 1
private def b1027 := child b831 786431 18
private def b1028 := child b1027 4681727 12
private def b1029 := child b1027 1015423 7
private def b1030 := child b1029 4681727 12
private def b1031 := child b1029 12482321 1
private def b1032 := child b1029 4194271 5
private def b1033 := child b1029 1149943 3
private def b1034 := child b1033 49938431 17
private def b1035 := child b1033 18874367 21
private def b1036 := child b1033 4681727 12
private def b1037 := child b1033 33548287 11
private def b1038 := child b1033 12482321 1
private def b1039 := child b1033 49929287 3
private def b1040 := child b1033 4194271 5
private def b1041 := child b1033 33292033 1
private def b1042 := child b1033 9437171 2
private def b1043 := child b1033 18874343 3
private def b1044 := child b1033 56623031 3
private def b1045 := child b1033 8123383 3
private def b1046 := child b1033 36555227 2
private def b1047 := child b1033 9199543 3
private def b1048 := child b1033 6899657 1
private def b1049 := child b1033 41397947 2
private def b1050 := child b1029 6899663 4
private def b1051 := child b1029 9437171 2
private def b1052 := child b1029 8123383 3
private def b1053 := child b1027 2284703 5
private def b1054 := child b1027 4194271 5
private def b1055 := child b1027 1149943 3
private def b1056 := child b1027 6899663 4
private def b1057 := child b831 780287 11
private def b1058 := child b831 294911 15
private def b1059 := child b831 4681727 12
private def b1060 := child b831 442367 14
private def b1061 := child b831 877823 8
private def b1062 := child b831 1015423 7
private def b1063 := child b831 761567 5
private def b1064 := child b831 2284703 5
private def b1065 := child b831 393143 3
private def b1066 := child b831 884573 1
private def b1067 := child b831 4194271 5
private def b1068 := child b831 1149943 3
private def b1069 := child b815 1140967 3
private def b1070 := child b815 1724927 9
private def b1071 := child b815 1015423 7
private def b1072 := child b815 190391 3
private def b1073 := child b815 761567 5
private def b1074 := child b815 393143 3
private def b1075 := child b815 884573 1
private def b1076 := child b814 524287 19
private def b1077 := child b814 786431 18
private def b1078 := child b814 195071 9
private def b1079 := child b814 780287 11
private def b1080 := child b814 73727 13
private def b1081 := child b814 294911 15
private def b1082 := child b814 442367 14
private def b1083 := child b814 877823 8
private def b1084 := child b814 143743 7
private def b1085 := child b1084 524287 19
private def b1086 := child b1084 786431 18
private def b1087 := child b1084 195071 9
private def b1088 := child b1084 780287 11
private def b1089 := child b1084 294911 15
private def b1090 := child b1084 442367 14
private def b1091 := child b1084 877823 8
private def b1092 := child b1084 1015423 7
private def b1093 := child b1084 190391 3
private def b1094 := child b1084 761567 5
private def b1095 := child b1084 393143 3
private def b1096 := child b1084 884573 1
private def b1097 := child b1084 1149943 3
private def b1098 := child b814 121283 2
private def b1099 := child b814 63463 3
private def b1100 := child b1099 524287 19
private def b1101 := child b1099 786431 18
private def b1102 := child b1099 780287 11
private def b1103 := child b1099 4681727 12
private def b1104 := child b1099 442367 14
private def b1105 := child b1099 877823 8
private def b1106 := child b1099 7022591 11
private def b1107 := child b1099 1140967 3
private def b1108 := child b1099 1724927 9
private def b1109 := child b1099 6845807 4
private def b1110 := child b1099 2567177 1
private def b1111 := child b1099 884573 1
private def b1112 := child b1099 1142333 1
private def b1113 := child b814 190391 3
private def b1114 := child b814 761567 5
private def b1115 := child b814 393143 3
private def b1116 := child b814 884573 1
private def b1117 := child b741 196583 3
private def b1118 := child b740 48767 7
private def b1119 := child b740 73727 13
private def b1120 := child b740 18287 4
private def b1121 := child b740 27647 10
private def b1122 := child b740 27431 3
private def b1123 := child b740 26951 3
private def b1124 := child b740 40427 2
private def b1125 := child b740 63463 3
private def b1126 := child b4 23801 1
private def b1127 := child b2 7873 1
private def b1128 := child b2 6143 11
private def b1129 := child b1128 8191 13
private def b1130 := child b1128 7873 1
private def b1131 := child b1128 11903 7
private def b1132 := child b1128 18287 4
private def b1133 := child b1128 6737 1
private def b1134 := child b1133 8191 13
private def b1135 := child b1134 63487 11
private def b1136 := child b1134 48767 7
private def b1137 := child b1134 11903 7
private def b1138 := child b1134 95231 10
private def b1139 := child b1134 24571 2
private def b1140 := child b1134 36857 1
private def b1141 := child b1134 26947 2
private def b1142 := child b1134 107791 4
private def b1143 := child b1134 16381 1
private def b1144 := child b1143 131071 17
private def b1145 := child b1143 63487 11
private def b1146 := child b1143 48767 7
private def b1147 := child b1143 95231 10
private def b1148 := child b1143 24571 2
private def b1149 := child b1148 131071 17
private def b1150 := child b1148 63487 11
private def b1151 := child b1148 253951 13
private def b1152 := child b1148 48767 7
private def b1153 := child b1148 195071 9
private def b1154 := child b1148 95231 10
private def b1155 := child b1148 26947 2
private def b1156 := child b1155 524287 19
private def b1157 := child b1155 253951 13
private def b1158 := child b1157 524287 19
private def b1159 := child b1158 786431 18
private def b1160 := child b1158 780287 11
private def b1161 := child b1158 12482321 1
private def b1162 := child b1158 786271 5
private def b1163 := child b1158 6241033 1
private def b1164 := child b1158 4717631 6
private def b1165 := child b1158 9435263 7
private def b1166 := child b1158 13796863 9
private def b1167 := child b1158 2586911 5
private def b1168 := child b1158 8126431 5
private def b1169 := child b1158 3047411 2
private def b1170 := child b1158 12189647 4
private def b1171 := child b1158 1048573 1
private def b1172 := child b1158 3145721 1
private def b1173 := child b1157 786431 18
private def b1174 := child b1157 780287 11
private def b1175 := child b1157 393143 3
private def b1176 := child b1157 786271 5
private def b1177 := child b1157 4717631 6
private def b1178 := child b1157 2586911 5
private def b1179 := child b1157 507901 1
private def b1180 := child b1157 3047411 2
private def b1181 := child b1155 786431 18
private def b1182 := child b1155 195071 9
private def b1183 := child b1155 780287 11
private def b1184 := child b1155 755903 6
private def b1185 := child b1155 393143 3
private def b1186 := child b1155 786271 5
private def b1187 := child b1148 107791 4
private def b1188 := child b1143 36857 1
private def b1189 := child b1143 26947 2
private def b1190 := child b1143 107791 4
private def b1191 := child b1133 7873 1
private def b1192 := child b1191 8191 13
private def b1193 := child b1192 131071 17
private def b1194 := child b1192 524287 19
private def b1195 := child b1192 107791 4
private def b1196 := child b1195 131071 17
private def b1197 := child b1196 524287 19
private def b1198 := child b1196 786431 18
private def b1199 := child b1196 1572607 8
private def b1200 := child b1196 2358911 7
private def b1201 := child b1196 1048447 7
private def b1202 := child b1196 1293491 2
private def b1203 := child b1196 4194271 5
private def b1204 := child b1195 524287 19
private def b1205 := child b1195 786431 18
private def b1206 := child b1195 262111 5
private def b1207 := child b1195 1048447 7
private def b1208 := child b1195 196583 3
private def b1209 := child b1195 1293491 2
private def b1210 := child b1192 62983 3
private def b1211 := child b1192 262111 5
private def b1212 := child b1192 196583 3
private def b1213 := child b1191 24571 2
private def b1214 := child b1191 36857 1
private def b1215 := child b1191 26947 2
private def b1216 := child b1191 62983 3
private def b1217 := child b1191 47237 1
private def b1218 := child b1133 48767 7
private def b1219 := child b1133 11903 7
private def b1220 := child b1133 24571 2
private def b1221 := child b1133 36857 1
private def b1222 := child b1133 26947 2
private def b1223 := child b1128 26951 3
private def b1224 := child b1128 24571 2
private def b1225 := child b1128 36857 1
private def b1226 := child b2 11903 7
private def b1227 := child b2 18287 4
private def b1228 := child b2 4463 4
private def b1229 := child b1228 8191 13
private def b1230 := child b1228 6143 11
private def b1231 := child b1230 8191 13
private def b1232 := child b1231 131071 17
private def b1233 := child b1231 143743 7
private def b1234 := child b1231 17851 2
private def b1235 := child b1234 131071 17
private def b1236 := child b1234 524287 19
private def b1237 := child b1234 143743 7
private def b1238 := child b1234 262111 5
private def b1239 := child b1234 571231 5
private def b1240 := child b1231 24571 2
private def b1241 := child b1231 16381 1
private def b1242 := child b1230 17851 2
private def b1243 := child b1230 24571 2
private def b1244 := child b1228 6737 1
private def b1245 := child b1228 26951 3
private def b1246 := child b1228 17851 2
private def b1247 := child b1228 26777 1
private def b1248 := child b2 6911 8
private def b1249 := child b2 6857 1
private def b1250 := child b2 27431 3
private def b1251 := child b2 3347 2
private def b1252 := child b2 26783 5
private def b1253 := child b2 6737 1
private def b1254 := child b2 26951 3
private def b1255 := child b0 991 5
private def b1256 := child b1255 8191 13
private def b1257 := child b1255 6143 11
private def b1258 := child b1257 8191 13
private def b1259 := child b1258 13487 4
private def b1260 := child b1258 53951 6
private def b1261 := child b1258 48767 7
private def b1262 := child b1258 73727 13
private def b1263 := child b1258 20231 3
private def b1264 := child b1258 18287 4
private def b1265 := child b1258 17837 1
private def b1266 := child b1258 24571 2
private def b1267 := child b1258 36857 1
private def b1268 := child b1258 16381 1
private def b1269 := child b1257 13487 4
private def b1270 := child b1257 48767 7
private def b1271 := child b1257 20231 3
private def b1272 := child b1257 18287 4
private def b1273 := child b1257 7927 3
private def b1274 := child b1273 8191 13
private def b1275 := child b1274 131071 17
private def b1276 := child b1274 53951 6
private def b1277 := child b1274 107903 7
private def b1278 := child b1274 48767 7
private def b1279 := child b1274 195071 9
private def b1280 := child b1274 73727 13
private def b1281 := child b1274 294911 15
private def b1282 := child b1274 20231 3
private def b1283 := child b1274 323711 7
private def b1284 := child b1274 24571 2
private def b1285 := child b1284 131071 17
private def b1286 := child b1285 786431 18
private def b1287 := child b1285 863231 10
private def b1288 := child b1285 780287 11
private def b1289 := child b1285 856487 3
private def b1290 := child b1285 3425951 5
private def b1291 := child b1285 10358783 12
private def b1292 := child b1285 4681727 12
private def b1293 := child b1285 2013457 1
private def b1294 := child b1285 1521983 6
private def b1295 := child b1285 13364921 1
private def b1296 := child b1285 6040373 1
private def b1297 := child b1285 1048447 7
private def b1298 := child b1297 3425951 5
private def b1299 := child b1297 18874367 21
private def b1300 := child b1297 10358783 12
private def b1301 := child b1297 4681727 12
private def b1302 := child b1297 2013457 1
private def b1303 := child b1297 13364921 1
private def b1304 := child b1297 6040373 1
private def b1305 := child b1297 6241033 1
private def b1306 := child b1297 4717631 6
private def b1307 := child b1297 9435263 7
private def b1308 := child b1297 28305791 7
private def b1309 := child b1297 4194271 5
private def b1310 := child b1297 33292033 1
private def b1311 := child b1297 2096893 1
private def b1312 := child b1311 49938431 17
private def b1313 := child b1311 799014911 21
private def b1314 := child b1311 54815231 9
private def b1315 := child b1311 109630463 10
private def b1316 := child b1311 877043711 13
private def b1317 := child b1311 599261183 19
private def b1318 := child b1311 570236671 8
private def b1319 := child b1311 128861311 7
private def b1320 := child b1311 515445247 9
private def b1321 := child b1311 53459687 3
private def b1322 := child b1311 48322991 4
private def b1323 := child b1311 289937951 5
private def b1324 := child b1311 579875903 6
private def b1325 := child b1311 150964223 11
private def b1326 := child b1311 301928447 12
private def b1327 := child b1311 165706823 3
private def b1328 := child b1311 67108351 9
private def b1329 := child b1328 2147483647 31
private def b1330 := child b1328 883949567 20
private def b1331 := child b1328 799014911 21
private def b1332 := child b1328 877043711 13
private def b1333 := child b1328 1325924351 19
private def b1334 := child b1328 599261183 19
private def b1335 := child b1328 570236671 8
private def b1336 := child b1328 128861311 7
private def b1337 := child b1328 515445247 9
private def b1338 := child b1328 1283032511 6
private def b1339 := child b1328 289937951 5
private def b1340 := child b1328 579875903 6
private def b1341 := child b1328 1159751807 7
private def b1342 := child b1328 150964223 11
private def b1343 := child b1328 301928447 12
private def b1344 := child b1328 2415427583 15
private def b1345 := child b1328 165706823 3
private def b1346 := child b1328 1325654591 6
private def b1347 := child b1328 1198278527 7
private def b1348 := child b1328 905785343 12
private def b1349 := child b1328 532610821 1
private def b1350 := child b1328 536866807 3
private def b1351 := child b1328 805300211 2
private def b1352 := child b1311 402650111 10
private def b1353 := child b1311 662957117 1
private def b1354 := child b1311 532610821 1
private def b1355 := child b1297 6290681 1
private def b1356 := child b1285 786271 5
private def b1357 := child b1285 6241033 1
private def b1358 := child b1285 4717631 6
private def b1359 := child b1285 9435263 7
private def b1360 := child b1285 1769111 3
private def b1361 := child b1285 4194271 5
private def b1362 := child b1284 524287 19
private def b1363 := child b1362 570991 4
private def b1364 := child b1362 786431 18
private def b1365 := child b1362 863231 10
private def b1366 := child b1362 780287 11
private def b1367 := child b1362 856487 3
private def b1368 := child b1362 2013457 1
private def b1369 := child b1362 1521983 6
private def b1370 := child b1362 570743 3
private def b1371 := child b1362 1048447 7
private def b1372 := child b1362 589751 3
private def b1373 := child b1362 786271 5
private def b1374 := child b1362 1769111 3
private def b1375 := child b1362 1048573 1
private def b1376 := child b1284 570991 4
private def b1377 := child b1284 786431 18
private def b1378 := child b1284 863231 10
private def b1379 := child b1284 195071 9
private def b1380 := child b1284 780287 11
private def b1381 := child b1284 856487 3
private def b1382 := child b1284 294911 15
private def b1383 := child b1284 323711 7
private def b1384 := child b1284 1521983 6
private def b1385 := child b1284 570743 3
private def b1386 := child b1284 262111 5
private def b1387 := child b1386 524287 19
private def b1388 := child b1387 570991 4
private def b1389 := child b1387 786431 18
private def b1390 := child b1387 863231 10
private def b1391 := child b1387 780287 11
private def b1392 := child b1387 856487 3
private def b1393 := child b1387 3425951 5
private def b1394 := child b1387 4681727 12
private def b1395 := child b1387 2013457 1
private def b1396 := child b1387 1521983 6
private def b1397 := child b1387 570743 3
private def b1398 := child b1387 786271 5
private def b1399 := child b1387 4717631 6
private def b1400 := child b1387 1769111 3
private def b1401 := child b1387 4717997 1
private def b1402 := child b1387 1048573 1
private def b1403 := child b1387 3145721 1
private def b1404 := child b1386 570991 4
private def b1405 := child b1386 786431 18
private def b1406 := child b1386 863231 10
private def b1407 := child b1386 780287 11
private def b1408 := child b1386 856487 3
private def b1409 := child b1386 294911 15
private def b1410 := child b1386 323711 7
private def b1411 := child b1386 2013457 1
private def b1412 := child b1386 1521983 6
private def b1413 := child b1386 570743 3
private def b1414 := child b1386 786271 5
private def b1415 := child b1386 1769111 3
private def b1416 := child b1386 524221 1
private def b1417 := child b1416 524287 19
private def b1418 := child b1417 786431 18
private def b1419 := child b1417 863231 10
private def b1420 := child b1417 780287 11
private def b1421 := child b1417 856487 3
private def b1422 := child b1417 3425951 5
private def b1423 := child b1417 10358783 12
private def b1424 := child b1417 4681727 12
private def b1425 := child b1417 2013457 1
private def b1426 := child b1417 1521983 6
private def b1427 := child b1417 13364921 1
private def b1428 := child b1417 6040373 1
private def b1429 := child b1417 786271 5
private def b1430 := child b1417 6241033 1
private def b1431 := child b1417 4717631 6
private def b1432 := child b1417 9435263 7
private def b1433 := child b1417 1769111 3
private def b1434 := child b1417 9435977 1
private def b1435 := child b1417 1048573 1
private def b1436 := child b1435 3425951 5
private def b1437 := child b1435 18874367 21
private def b1438 := child b1435 10358783 12
private def b1439 := child b1435 4681727 12
private def b1440 := child b1435 2013457 1
private def b1441 := child b1440 2147483647 31
private def b1442 := child b1440 883949567 20
private def b1443 := child b1440 1325924351 19
private def b1444 := child b1440 5303697407 21
private def b1445 := child b1440 2415427583 15
private def b1446 := child b1440 1325654591 6
private def b1447 := child b1440 2651309183 7
private def b1448 := child b1440 905785343 12
private def b1449 := child b1440 2147477503 11
private def b1450 := child b1440 1178596051 2
private def b1451 := child b1440 6442432511 11
private def b1452 := child b1440 1030889983 9
private def b1453 := child b1440 773167487 7
private def b1454 := child b1440 4639004927 8
private def b1455 := child b1435 13364921 1
private def b1456 := child b1435 6040373 1
private def b1457 := child b1435 6241033 1
private def b1458 := child b1435 4717631 6
private def b1459 := child b1435 9435263 7
private def b1460 := child b1435 28305791 7
private def b1461 := child b1435 9435977 1
private def b1462 := child b1435 6291437 1
private def b1463 := child b1435 18874313 1
private def b1464 := child b1417 3145721 1
private def b1465 := child b1416 570991 4
private def b1466 := child b1416 786431 18
private def b1467 := child b1416 863231 10
private def b1468 := child b1416 780287 11
private def b1469 := child b1416 856487 3
private def b1470 := child b1416 3425951 5
private def b1471 := child b1416 4681727 12
private def b1472 := child b1416 2013457 1
private def b1473 := child b1416 1521983 6
private def b1474 := child b1416 570743 3
private def b1475 := child b1416 786271 5
private def b1476 := child b1416 4717631 6
private def b1477 := child b1416 1769111 3
private def b1478 := child b1284 1048447 7
private def b1479 := child b1284 196583 3
private def b1480 := child b1479 524287 19
private def b1481 := child b1480 570991 4
private def b1482 := child b1480 786431 18
private def b1483 := child b1480 863231 10
private def b1484 := child b1480 780287 11
private def b1485 := child b1480 856487 3
private def b1486 := child b1480 3425951 5
private def b1487 := child b1480 2013457 1
private def b1488 := child b1480 1521983 6
private def b1489 := child b1480 6040373 1
private def b1490 := child b1480 786271 5
private def b1491 := child b1480 6241033 1
private def b1492 := child b1480 4717631 6
private def b1493 := child b1480 3145327 4
private def b1494 := child b1480 1048573 1
private def b1495 := child b1480 3145721 1
private def b1496 := child b1479 570991 4
private def b1497 := child b1479 786431 18
private def b1498 := child b1479 863231 10
private def b1499 := child b1479 780287 11
private def b1500 := child b1479 856487 3
private def b1501 := child b1479 3425951 5
private def b1502 := child b1479 2013457 1
private def b1503 := child b1479 1521983 6
private def b1504 := child b1479 786271 5
private def b1505 := child b1479 3145327 4
private def b1506 := child b1284 589751 3
private def b1507 := child b1284 786271 5
private def b1508 := child b1284 1769111 3
private def b1509 := child b1274 36857 1
private def b1510 := child b1509 131071 17
private def b1511 := child b1510 524287 19
private def b1512 := child b1510 570991 4
private def b1513 := child b1510 786431 18
private def b1514 := child b1510 863231 10
private def b1515 := child b1510 195071 9
private def b1516 := child b1510 780287 11
private def b1517 := child b1510 856487 3
private def b1518 := child b1510 262111 5
private def b1519 := child b1510 1048447 7
private def b1520 := child b1510 196583 3
private def b1521 := child b1510 589711 4
private def b1522 := child b1510 442283 2
private def b1523 := child b1509 524287 19
private def b1524 := child b1509 570991 4
private def b1525 := child b1509 53951 6
private def b1526 := child b1509 107903 7
private def b1527 := child b1526 131071 17
private def b1528 := child b1527 524287 19
private def b1529 := child b1527 2013457 1
private def b1530 := child b1527 262111 5
private def b1531 := child b1527 1048447 7
private def b1532 := child b1527 589711 4
private def b1533 := child b1527 431611 2
private def b1534 := child b1527 1726447 4
private def b1535 := child b1526 524287 19
private def b1536 := child b1526 262111 5
private def b1537 := child b1526 589711 4
private def b1538 := child b1526 431611 2
private def b1539 := child b1509 48767 7
private def b1540 := child b1509 195071 9
private def b1541 := child b1509 262111 5
private def b1542 := child b1509 196583 3
private def b1543 := child b1509 589711 4
private def b1544 := child b1509 442283 2
private def b1545 := child b1274 110573 1
private def b1546 := child b1274 262111 5
private def b1547 := child b1274 196583 3
private def b1548 := child b1273 13487 4
private def b1549 := child b1273 53951 6
private def b1550 := child b1273 48767 7
private def b1551 := child b1273 73727 13
private def b1552 := child b1273 20231 3
private def b1553 := child b1273 18287 4
private def b1554 := child b1273 24571 2
private def b1555 := child b1273 36857 1
private def b1556 := child b1257 17837 1
private def b1557 := child b1257 24571 2
private def b1558 := child b1257 36857 1
private def b1559 := child b1255 3371 2
private def b1560 := child b1255 13487 4
private def b1561 := child b1255 20231 3
private def b1562 := child b1255 18287 4
private def b1563 := child b1255 6911 8
private def b1564 := child b1255 27647 10
private def b1565 := child b1255 15173 1
private def b1566 := child b1255 30347 2
private def b1567 := child b1255 6857 1
private def b1568 := child b1255 27431 3
private def b1569 := child b1255 7927 3
private def b1570 := child b1255 17837 1
private def b1571 := child b0 3967 7
private def b1572 := child b0 7873 1
private def b1573 := child b0 6143 11
private def b1574 := child b0 3371 2
private def b1575 := child b0 761 1
private def b1576 := child b1575 8191 13
private def b1577 := child b1576 131071 17
private def b1578 := child b1576 63487 11
private def b1579 := child b1578 131071 17
private def b1580 := child b1579 524287 19
private def b1581 := child b1579 786431 18
private def b1582 := child b1579 863231 10
private def b1583 := child b1579 294911 15
private def b1584 := child b1579 323711 7
private def b1585 := child b1579 427681 1
private def b1586 := child b1579 292223 7
private def b1587 := child b1579 584447 8
private def b1588 := child b1579 262111 5
private def b1589 := child b1588 524287 19
private def b1590 := child b1588 786431 18
private def b1591 := child b1588 863231 10
private def b1592 := child b1588 294911 15
private def b1593 := child b1588 323711 7
private def b1594 := child b1588 427681 1
private def b1595 := child b1588 292223 7
private def b1596 := child b1588 584447 8
private def b1597 := child b1588 1753343 8
private def b1598 := child b1588 524221 1
private def b1599 := child b1579 1048447 7
private def b1600 := child b1579 196583 3
private def b1601 := child b1579 589751 3
private def b1602 := child b1578 524287 19
private def b1603 := child b1578 786431 18
private def b1604 := child b1578 107903 7
private def b1605 := child b1578 863231 10
private def b1606 := child b1578 73727 13
private def b1607 := child b1578 294911 15
private def b1608 := child b1578 323711 7
private def b1609 := child b1578 427681 1
private def b1610 := child b1578 292223 7
private def b1611 := child b1578 584447 8
private def b1612 := child b1578 109583 4
private def b1613 := child b1578 262111 5
private def b1614 := child b1578 196583 3
private def b1615 := child b1578 589751 3
private def b1616 := child b1576 253951 13
private def b1617 := child b1576 34843 2
private def b1618 := child b1576 53951 6
private def b1619 := child b1618 131071 17
private def b1620 := child b1619 524287 19
private def b1621 := child b1619 253951 13
private def b1622 := child b1621 524287 19
private def b1623 := child b1622 786431 18
private def b1624 := child b1622 584447 8
private def b1625 := child b1622 1048447 7
private def b1626 := child b1625 1294823 3
private def b1627 := child b1625 4194271 5
private def b1628 := child b1625 8126431 5
private def b1629 := child b1625 3047411 2
private def b1630 := child b1625 12189647 4
private def b1631 := child b1625 1048573 1
private def b1632 := child b1631 55245823 10
private def b1633 := child b1631 20717183 7
private def b1634 := child b1631 67108351 9
private def b1635 := child b1631 8126431 5
private def b1636 := child b1631 32505727 7
private def b1637 := child b1631 12189647 4
private def b1638 := child b1631 97517183 7
private def b1639 := child b1625 3145721 1
private def b1640 := child b1625 2096893 1
private def b1641 := child b1625 6290681 1
private def b1642 := child b1622 1294823 3
private def b1643 := child b1622 4194271 5
private def b1644 := child b1622 8126431 5
private def b1645 := child b1622 3047411 2
private def b1646 := child b1622 1048573 1
private def b1647 := child b1622 3145721 1
private def b1648 := child b1621 786431 18
private def b1649 := child b1621 292223 7
private def b1650 := child b1621 584447 8
private def b1651 := child b1621 262111 5
private def b1652 := child b1621 1048447 7
private def b1653 := child b1621 1294823 3
private def b1654 := child b1621 507901 1
private def b1655 := child b1621 3047411 2
private def b1656 := child b1619 786431 18
private def b1657 := child b1619 292223 7
private def b1658 := child b1619 584447 8
private def b1659 := child b1619 566183 3
private def b1660 := child b1619 262111 5
private def b1661 := child b1619 1048447 7
private def b1662 := child b1619 196583 3
private def b1663 := child b1619 1294823 3
private def b1664 := child b1618 524287 19
private def b1665 := child b1618 253951 13
private def b1666 := child b1618 786431 18
private def b1667 := child b1618 95231 10
private def b1668 := child b1618 292223 7
private def b1669 := child b1618 584447 8
private def b1670 := child b1618 566183 3
private def b1671 := child b1618 262111 5
private def b1672 := child b1618 196583 3
private def b1673 := child b1576 107903 7
private def b1674 := child b1673 131071 17
private def b1675 := child b1674 524287 19
private def b1676 := child b1674 253951 13
private def b1677 := child b1674 786431 18
private def b1678 := child b1674 292223 7
private def b1679 := child b1674 584447 8
private def b1680 := child b1674 566183 3
private def b1681 := child b1674 262111 5
private def b1682 := child b1674 196583 3
private def b1683 := child b1674 431611 2
private def b1684 := child b1674 647417 1
private def b1685 := child b1673 524287 19
private def b1686 := child b1673 253951 13
private def b1687 := child b1673 292223 7
private def b1688 := child b1673 262111 5
private def b1689 := child b1673 196583 3
private def b1690 := child b1673 431611 2
private def b1691 := child b1576 95231 10
private def b1692 := child b1576 209063 3
private def b1693 := child b1576 73727 13
private def b1694 := child b1576 294911 15
private def b1695 := child b1576 323711 7
private def b1696 := child b1576 156797 1
private def b1697 := child b1576 427681 1
private def b1698 := child b1576 36527 4
private def b1699 := child b1576 292223 7
private def b1700 := child b1576 109583 4
private def b1701 := child b1576 262111 5
private def b1702 := child b1576 196583 3
private def b1703 := child b1575 63487 11
private def b1704 := child b1575 34843 2
private def b1705 := child b1575 13487 4
private def b1706 := child b1575 53951 6
private def b1707 := child b1575 11903 7
private def b1708 := child b1575 73727 13
private def b1709 := child b1575 20231 3
private def b1710 := child b1575 36527 4
private def b1711 := child b1575 13697 1
private def b1712 := child b0 1523 2
private def b1713 := child b1712 8191 13
private def b1714 := child b1712 3967 7
private def b1715 := child b1714 8191 13
private def b1716 := child b1714 6143 11
private def b1717 := child b1714 13487 4
private def b1718 := child b1714 20231 3
private def b1719 := child b1714 6091 2
private def b1720 := child b1719 8191 13
private def b1721 := child b1719 6143 11
private def b1722 := child b1721 8191 13
private def b1723 := child b1722 131071 17
private def b1724 := child b1722 13487 4
private def b1725 := child b1722 53951 6
private def b1726 := child b1722 107903 7
private def b1727 := child b1722 126943 5
private def b1728 := child b1722 23801 1
private def b1729 := child b1722 73091 2
private def b1730 := child b1722 24571 2
private def b1731 := child b1722 36857 1
private def b1732 := child b1722 16381 1
private def b1733 := child b1732 131071 17
private def b1734 := child b1732 53951 6
private def b1735 := child b1732 107903 7
private def b1736 := child b1732 126943 5
private def b1737 := child b1732 23801 1
private def b1738 := child b1732 194911 5
private def b1739 := child b1732 73091 2
private def b1740 := child b1732 292367 4
private def b1741 := child b1732 24571 2
private def b1742 := child b1741 131071 17
private def b1743 := child b1742 524287 19
private def b1744 := child b1743 2031103 9
private def b1745 := child b1743 24373247 11
private def b1746 := child b1743 12474367 11
private def b1747 := child b1743 6846283 2
private def b1748 := child b1743 18711551 10
private def b1749 := child b1743 4717631 6
private def b1750 := child b1743 9435263 7
private def b1751 := child b1743 4194271 5
private def b1752 := child b1743 16777183 5
private def b1753 := child b1743 3145721 1
private def b1754 := child b1742 786431 18
private def b1755 := child b1742 863231 10
private def b1756 := child b1742 2031103 9
private def b1757 := child b1742 6846283 2
private def b1758 := child b1742 786271 5
private def b1759 := child b1742 4717631 6
private def b1760 := child b1742 4194271 5
private def b1761 := child b1741 524287 19
private def b1762 := child b1741 786431 18
private def b1763 := child b1741 107903 7
private def b1764 := child b1741 863231 10
private def b1765 := child b1741 126943 5
private def b1766 := child b1741 194911 5
private def b1767 := child b1741 292367 4
private def b1768 := child b1741 393143 3
private def b1769 := child b1741 786271 5
private def b1770 := child b1732 36857 1
private def b1771 := child b1721 13487 4
private def b1772 := child b1721 53951 6
private def b1773 := child b1721 7933 1
private def b1774 := child b1721 23801 1
private def b1775 := child b1721 24571 2
private def b1776 := child b1721 36857 1
private def b1777 := child b1719 13487 4
private def b1778 := child b1719 20231 3
private def b1779 := child b1719 7933 1
private def b1780 := child b1719 23801 1
private def b1781 := child b1714 9137 1
private def b1782 := child b1714 7933 1
private def b1783 := child b1714 23801 1
private def b1784 := child b1712 6143 11
private def b1785 := child b1712 3371 2
private def b1786 := child b1785 8191 13
private def b1787 := child b1785 3967 7
private def b1788 := child b1787 8191 13
private def b1789 := child b1787 6143 11
private def b1790 := child b1787 6091 2
private def b1791 := child b1787 9137 1
private def b1792 := child b1787 36551 3
private def b1793 := child b1787 7933 1
private def b1794 := child b1793 8191 13
private def b1795 := child b1794 131071 17
private def b1796 := child b1794 524287 19
private def b1797 := child b1794 786431 18
private def b1798 := child b1794 161807 4
private def b1799 := child b1794 63463 3
private def b1800 := child b1794 190391 3
private def b1801 := child b1794 761567 5
private def b1802 := child b1794 262111 5
private def b1803 := child b1794 196583 3
private def b1804 := child b1793 9137 1
private def b1805 := child b1793 36551 3
private def b1806 := child b1793 63463 3
private def b1807 := child b1787 23801 1
private def b1808 := child b1785 6143 11
private def b1809 := child b1785 11903 7
private def b1810 := child b1785 6091 2
private def b1811 := child b1785 9137 1
private def b1812 := child b1712 13487 4
private def b1813 := child b1712 11903 7
private def b1814 := child b1712 4463 4
private def b1815 := child b1712 6091 2
private def b1816 := child b1712 9137 1
private def b1817 := child b0 743 3
private def b1818 := child b1817 8191 13
private def b1819 := child b1817 13487 4
private def b1820 := child b1817 53951 6
private def b1821 := child b1817 107903 7
private def b1822 := child b1817 48767 7
private def b1823 := child b1817 73727 13
private def b1824 := child b1817 20231 3
private def b1825 := child b1817 18287 4
private def b1826 := child b1817 11887 4
private def b1827 := child b1817 71327 5
private def b1828 := child b0 1487 4
private def b1829 := child b0 1151 7
private def b1830 := child b1829 8191 13
private def b1831 := child b1829 3967 7
private def b1832 := child b1831 8191 13
private def b1833 := child b1831 6143 11
private def b1834 := child b1833 8191 13
private def b1835 := child b1834 131071 17
private def b1836 := child b1834 126943 5
private def b1837 := child b1834 24571 2
private def b1838 := child b1837 131071 17
private def b1839 := child b1837 524287 19
private def b1840 := child b1837 570991 4
private def b1841 := child b1837 584707 2
private def b1842 := child b1837 126943 5
private def b1843 := child b1842 131071 17
private def b1844 := child b1843 524287 19
private def b1845 := child b1843 570991 4
private def b1846 := child b1843 1178623 10
private def b1847 := child b1843 584707 2
private def b1848 := child b1843 262111 5
private def b1849 := child b1843 1048447 7
private def b1850 := child b1843 786271 5
private def b1851 := child b1842 524287 19
private def b1852 := child b1842 570991 4
private def b1853 := child b1842 584707 2
private def b1854 := child b1842 262111 5
private def b1855 := child b1842 786271 5
private def b1856 := child b1837 262111 5
private def b1857 := child b1834 16381 1
private def b1858 := child b1833 7933 1
private def b1859 := child b1833 24571 2
private def b1860 := child b1831 13487 4
private def b1861 := child b1831 4603 2
private def b1862 := child b1861 8191 13
private def b1863 := child b1862 131071 17
private def b1864 := child b1863 524287 19
private def b1865 := child b1863 570991 4
private def b1866 := child b1863 786431 18
private def b1867 := child b1863 863231 10
private def b1868 := child b1863 780287 11
private def b1869 := child b1863 856487 3
private def b1870 := child b1863 3425951 5
private def b1871 := child b1863 2031103 9
private def b1872 := child b1863 3022853 1
private def b1873 := child b1863 7070207 9
private def b1874 := child b1863 1048447 7
private def b1875 := child b1863 4194271 5
private def b1876 := child b1862 524287 19
private def b1877 := child b1862 570991 4
private def b1878 := child b1862 786431 18
private def b1879 := child b1862 107903 7
private def b1880 := child b1862 863231 10
private def b1881 := child b1862 195071 9
private def b1882 := child b1862 780287 11
private def b1883 := child b1862 856487 3
private def b1884 := child b1862 126943 5
private def b1885 := child b1862 441887 5
private def b1886 := child b1862 262111 5
private def b1887 := child b1862 1048447 7
private def b1888 := child b1862 196583 3
private def b1889 := child b1861 13487 4
private def b1890 := child b1861 53951 6
private def b1891 := child b1861 48767 7
private def b1892 := child b1861 7933 1
private def b1893 := child b1861 23801 1
private def b1894 := child b1861 27617 1
private def b1895 := child b1831 7933 1
private def b1896 := child b1831 23801 1
private def b1897 := child b1829 7873 1
private def b1898 := child b1829 6143 11
private def b1899 := child b1829 3371 2
private def b1900 := child b1829 13487 4
private def b1901 := child b1829 11903 7
private def b1902 := child b1829 4603 2
private def b1903 := child b0 4463 4
private def b1904 := child b0 863 5
private def b1905 := child b0 6911 8
private def b1906 := child b0 6857 1
private def b1907 := child b0 3347 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb0 : Every [b1] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb1 : Every [b3] := block (decodeOpcodes 12 851) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb2 : Every [b5] := block (decodeOpcodes 52 16116192315045842312296139031) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb3 : Every [b8] := block (decodeOpcodes 36 132429373995533335659923) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb4 : Every [b11,b12] := block (decodeOpcodes 6 13) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb5 : Every [b15,b16,b17,b18] := block (decodeOpcodes 137 250316584860605652589562502887121432319488663387388389015864398740004444751085446791661337973523) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb6 : Every [b19,b20,b21] := block (decodeOpcodes 251 23568961652018377430142733282154937513668446438645871494732914456635908317943446325543565350216857697988248136124521521284137355415) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb7 : Every [b22,b23] := block (decodeOpcodes 28 130880112273) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb14 : Safe b14 := split b14 (join gb5 (join gb6 gb7)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb8 : Every [b24,b25,b26,b27] := block (decodeOpcodes 4 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb9 : Every [b30,b31,b32,b33,b34,b35,b36] := block (decodeOpcodes 162 11904928458809162708332851140148374711441454898049233800132048670861212223392538759797027865649430405574421355380653485532557) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb10 : Every [b38,b39,b40,b41,b42] := block (decodeOpcodes 209 12362143309010372107541887900342926258197198452416708974646180794090786487792721789122005603380658886352013746412618062547959116333021975840442800158956978773) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb11 : Every [b43,b44,b45,b46,b47,b48,b49] := block (decodeOpcodes 231 81113926887736740407342270529131456317608505041635540191338329329754552203054651469140374536931600093724042998102927331468243447889840578205920700136758978045963097363) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb37 : Safe b37 := split b37 (join gb10 gb11) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb12 : Every [b50,b51,b52] := block (decodeOpcodes 181 6805577322552432408475363029705101480278030004539329918365594996655628259304790845505029309569973443827576605044437829336259692339451733934) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb29 : Safe b29 := split b29 (join gb9 (join (singleton hb37) gb12)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb13 : Every [b53,b54,b55,b56,b57,b58,b59,b60,b61] := block (decodeOpcodes 88 9929260800867439477136705080234418411437026093906959) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb14 : Every [b62] := block (decodeOpcodes 245 44116272675666484508443903359028494666202049938575156094910927148406851763126801734129851837835519823902181702316594294861205871205382110220788521930784358944453263975672369032270571713724691259760140887) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb28 : Safe b28 := split b28 (join (singleton hb29) (join gb13 gb14)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb15 : Every [b63,b64,b65,b66] := block (decodeOpcodes 212 1103377405231189407951374946660587284491624178660862368018913971264745171020588267820543020783802177080183890194024975641033051004541859968165025260936534031) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb13 : Safe b13 := split b13 (join (singleton hb14) (join gb8 (join (singleton hb28) gb15))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb16 : Every [b67,b68,b69,b70] := block (decodeOpcodes 42 276856395007895012305) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10 : Safe b10 := split b10 (join gb4 (join (singleton hb13) gb16)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb17 : Every [b71,b72] := block (decodeOpcodes 39 39667734552731098658) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb18 : Every [b75,b76,b77,b78,b79] := block (decodeOpcodes 147 117592287547068151722110333439207405472353534235230011747785965974895512107690181125079) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb19 : Every [b82,b83,b84,b85,b86] := block (decodeOpcodes 179 13020761680922606497744220467016120085534228220238307535542622706088896125298390411658636649446116298849644838082064231433098707952205) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb20 : Every [b87,b88,b89] := block (decodeOpcodes 246 1607845624927769025701130913700274687106526810589650915812941325433878254271140993417975242452817788338654175615710482204440051971330226396333659579242741319021558568491877777) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb21 : Every [b90,b91,b92] := block (decodeOpcodes 142 7118893790889011854895051799301381654567744412448828458360303015193998773955447772431317643588873212682639717275194068755) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb81 : Safe b81 := split b81 (join gb19 (join gb20 gb21)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb22 : Every [b93,b94,b95,b96,b97,b98,b99,b100] := block (decodeOpcodes 233 11433473086615626007799642950935952094278675991085670681297100221649231790662482906873898759530777506159360241477081593119412865772604797713792229591384474827182332018610763440100043) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb80 : Safe b80 := split b80 (join (singleton hb81) gb22) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb23 : Every [b101,b102,b103] := block (decodeOpcodes 141 757893561123920872558033955137564046499369008579204341497832966205194137141465457170617073033464537604937083432805745715215) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb74 : Safe b74 := split b74 (join gb18 (join (singleton hb80) gb23)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb24 : Every [b104,b105] := block (decodeOpcodes 5 11) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb25 : Every [b107,b108,b109] := block (decodeOpcodes 131 1266874250607378308884298747790834430808734743997665154194593785825646994389) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb26 : Every [b111,b112,b113,b114,b115,b116,b117] := block (decodeOpcodes 250 7181023022850951266977105141610034277250248540903341286651084967180838844318901417436050753283812885283406848749094389313365136362843560371173665653325079712009206549636381206836533314135) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb27 : Every [b118] := block (decodeOpcodes 77 1821935708003216983178166459458558653669972444958061571064403) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb110 : Safe b110 := split b110 (join gb26 gb27) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb28 : Every [b119,b120,b121,b122] := block (decodeOpcodes 54 3839069080587816584765041347710886652544158) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb106 : Safe b106 := split b106 (join gb25 (join (singleton hb110) gb28)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb29 : Every [b123,b124,b125,b126] := block (decodeOpcodes 26 8358309790541) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb73 : Safe b73 := split b73 (join (singleton hb74) (join gb24 (join (singleton hb106) gb29))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb30 : Every [b127,b128,b129] := block (decodeOpcodes 7 13) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb9 : Safe b9 := split b9 (join (singleton hb10) (join gb17 (join (singleton hb73) gb30))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb31 : Every [b130,b131,b132,b133] := block (decodeOpcodes 181 2098206929055099669175638498513434237479039321606401427551477195935244124566386278933177723718422712613776114649630197150) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb32 : Every [b136,b137,b138,b139,b140,b141,b142] := block (decodeOpcodes 120 74990908569812854183539838249724225081954347071733916039217812789093991972525319692991652303) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb33 : Every [b143,b144,b145,b146] := block (decodeOpcodes 253 374519137726037630482865637513476009592000207341194428769456080406129116788673386057834299972251793684057637560575230620814205022021450093763328810862682248618750044252764800760099505371) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb34 : Every [b147,b148] := block (decodeOpcodes 30 4098780336966337493) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb135 : Safe b135 := split b135 (join gb32 (join gb33 gb34)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb35 : Every [b149,b150,b151,b152,b153,b154,b155,b156,b157,b158,b159,b160] := block (decodeOpcodes 97 1404658020697672591381464957183710990586440669878138907961439558310413) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb134 : Safe b134 := split b134 (join (singleton hb135) gb35) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb36 : Every [b162,b163] := block (decodeOpcodes 200 187179452381360789641595174546921543288992825616258250466051335128896281077959084714482916756663372407513495534706354323948176724862721703158457793059201905739596751) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb37 : Every [b164,b165,b166] := block (decodeOpcodes 134 2462563631345034736193982158916962166318552828436945271243802481214608289678119786221756797084308559) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb161 : Safe b161 := split b161 (join gb36 gb37) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb38 : Every [b167,b168,b169] := block (decodeOpcodes 116 486017707725733061405864756986187889063571089904684670934997950112977) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb39 : Every [b171,b172,b173,b174,b175,b176,b177,b178,b179,b180] := block (decodeOpcodes 95 1018173231027706412311750652479902621740810848527248504824907566358781761055) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb40 : Every [b182,b183,b184,b185,b186,b187,b188,b189,b190,b191,b192,b193,b194,b195] := block (decodeOpcodes 191 568638890844331348349327362342067334388527603882697899927946300610487126054965974511326045664439544113891644616476418914255887236385970727169450719844399376176700) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb41 : Every [b196,b197] := block (decodeOpcodes 128 1331771942953683743074849401963809194967146947487838874298034990746251494740232420307700235338155967397) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb181 : Safe b181 := split b181 (join gb40 gb41) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb42 : Every [b198,b199,b200,b201,b202] := block (decodeOpcodes 41 69059904770965455564538783) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb170 : Safe b170 := split b170 (join gb39 (join (singleton hb181) gb42)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb43 : Every [b206,b207,b208,b209,b210,b211,b212] := block (decodeOpcodes 59 23367740600650132715146477861211919) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb44 : Every [b215,b216] := block (decodeOpcodes 19 484849175819) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb45 : Every [b217,b218] := block (decodeOpcodes 256 5779517630748064630888185766732961505730909513664093373944046298777053910715679346563704081434247828404822128515343411663536536822467693435181155359720439646966743105130120936389828658766590832840865204712403) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb46 : Every [b219,b220] := block (decodeOpcodes 107 9387375011985655419701545630591022173961809671345573449315544516715754831984116608080587932367) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb214 : Safe b214 := split b214 (join gb44 (join gb45 gb46)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb47 : Every [b221,b222,b223,b224,b225] := block (decodeOpcodes 181 27464167591200730938017573284650865709378567515000882363719380188087507295314887690647884051227217397298736417739155431417508025274351056136335) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb48 : Every [b228,b229,b230] := block (decodeOpcodes 13 183053) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb49 : Every [b232,b233,b234] := block (decodeOpcodes 230 116223196648433376439447904255703495394926979958702584205748214679683157296459044047130854717362827198455576366475659144984686502726648836606399198641138059426434806379001481987359571) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb50 : Every [b235,b236,b237] := block (decodeOpcodes 67 4951573998206961748271300441027793608601346192966479) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb231 : Safe b231 := split b231 (join gb49 gb50) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb51 : Every [b238,b239] := block (decodeOpcodes 4 9) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb227 : Safe b227 := split b227 (join gb48 (join (singleton hb231) gb51)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb52 : Every [b240,b241,b242,b243] := block (decodeOpcodes 12 11294) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb53 : Every [b245,b246,b247,b248,b249,b250,b251] := block (decodeOpcodes 89 1317423763965110964143339173198131300110966715888822040720337) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb54 : Every [b253,b254] := block (decodeOpcodes 27 736602645573501775) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb55 : Every [b256,b257,b258,b259,b260] := block (decodeOpcodes 118 2614586449403003945871467475016689273008157055788016264174705491702266201378401322) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb56 : Every [b261,b262] := block (decodeOpcodes 232 32856590808144985539062082407425381528357336799053685046073789638680294763730131253456400853866864253454205981405733311141122450434077731558253745829794926779363310782687259) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb255 : Safe b255 := split b255 (join gb55 gb56) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb57 : Every [b263,b264,b265] := block (decodeOpcodes 8 60) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb58 : Every [b267,b268,b269,b270,b271,b272,b273] := block (decodeOpcodes 30 1832614093198920) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb59 : Every [b275,b276,b277,b278,b279,b280,b281,b282,b283,b284,b285] := block (decodeOpcodes 235 26344167794302110476299872560425134464523342638580823304239724626965335292489177068999708795077929676850409721482961680874825218376300911661645740179799047008972924826141730058592) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb60 : Every [b286,b287,b288] := block (decodeOpcodes 34 80382011609499927913167) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb274 : Safe b274 := split b274 (join gb59 gb60) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb61 : Every [b289] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb266 : Safe b266 := split b266 (join gb58 (join (singleton hb274) gb61)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb62 : Every [b290,b291,b292] := block (decodeOpcodes 39 240042494316614724692) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb252 : Safe b252 := split b252 (join gb54 (join (singleton hb255) (join gb57 (join (singleton hb266) gb62)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb63 : Every [b293,b294,b295] := block (decodeOpcodes 12 6671) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb244 : Safe b244 := split b244 (join gb53 (join (singleton hb252) gb63)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb64 : Every [b296,b297,b298,b299] := block (decodeOpcodes 148 108502732263334838114867697535120047568673448119250079291366643131037186060967358097818098165426) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb226 : Safe b226 := split b226 (join (singleton hb227) (join gb52 (join (singleton hb244) gb64))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb65 : Every [b300,b301,b302,b303] := block (decodeOpcodes 119 413858607760455018497597551584837369885118314182910890068610915775220603908210271568602790) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb213 : Safe b213 := split b213 (join (singleton hb214) (join gb47 (join (singleton hb226) gb65))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb66 : Every [b304,b305] := block (decodeOpcodes 9 591) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb205 : Safe b205 := split b205 (join gb43 (join (singleton hb213) gb66)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb67 : Every [b306,b307,b308,b309,b310,b311,b312] := block (decodeOpcodes 187 3007966927319533414050205982781599625814787641325494996299501583222016407909351093871269835893921598755773795803850199974484442694371994368362672286458324894) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb68 : Every [b315,b316,b317,b318,b319,b320,b321,b322] := block (decodeOpcodes 166 1454572467627670255558410391245847669436465245651207143234602204293922869138850213857018247517797619059023436867958764623) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb69 : Every [b323,b324,b325] := block (decodeOpcodes 143 12032818837340289349608150831985941139626321333385448192927029826588250669462495534585380038276614941) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb70 : Every [b326,b327] := block (decodeOpcodes 228 266510817162323938997895023734330151344670627729696945702908387803978516613643312114176019752839129736944724027360425899070981279048013281481357382883103911959648064729) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb314 : Safe b314 := split b314 (join gb68 (join gb69 gb70)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb71 : Every [b328,b329,b330,b331,b332,b333] := block (decodeOpcodes 11 9227) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb72 : Every [b334] := block (decodeOpcodes 251 338658179130062020897398774277935351203363931363987641388725856065932472702305158065517079852452512109363723627793480472629267323521391760775004402221939884251894199267397634081953984572339031) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb73 : Every [b335,b336,b337] := block (decodeOpcodes 129 1883802269317233517150557582121589307190041463217508805708058189962566577670820328601706653856333) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb313 : Safe b313 := split b313 (join (singleton hb314) (join gb71 (join gb72 gb73))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb74 : Every [b338] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb75 : Every [b340,b341,b342] := block (decodeOpcodes 185 281757610367611219451168928814700628474497459657686532878468364904561585083467319905716115156649301500587325934890811127657599858562732019286907319249) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb76 : Every [b343,b344,b345] := block (decodeOpcodes 88 105028416284284150102103260668333695356255750877152129224156349259395917676843855) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb339 : Safe b339 := split b339 (join gb75 gb76) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb77 : Every [b346,b347] := block (decodeOpcodes 119 2610658395444117730718107640539348124346428574478097869646287673196579876278354773) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb204 : Safe b204 := split b204 (join (singleton hb205) (join gb67 (join (singleton hb313) (join gb74 (join (singleton hb339) gb77))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb78 : Every [b348,b349,b350,b351] := block (decodeOpcodes 60 6125273163328285446291665281771982832657) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb79 : Every [b354,b355,b356,b357] := block (decodeOpcodes 34 50962963250012325517) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb80 : Every [b359,b360,b361,b362] := block (decodeOpcodes 248 258485065118907828543046736347590132362396590880695933604703974714267722400676728713088559191809978937870768808007031069061076356241188534060528969546673238181391561183733553717846855585884588135011926265226428611935681595279) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb81 : Every [b364,b365,b366] := block (decodeOpcodes 74 1306743128388677898683422325039818230205764) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb82 : Every [b367,b368,b369,b370] := block (decodeOpcodes 220 18921776341613965670717211708323744027767703750455011039155748864224890330851613858493119974126542410837734521196921509529352730332167469329913894572086338387) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb363 : Safe b363 := split b363 (join gb81 gb82) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb83 : Every [b371,b372,b373,b374] := block (decodeOpcodes 52 2110087109800945337552577566710285) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb358 : Safe b358 := split b358 (join gb80 (join (singleton hb363) gb83)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb84 : Every [b375,b376] := block (decodeOpcodes 7 4630) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb353 : Safe b353 := split b353 (join gb79 (join (singleton hb358) gb84)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb85 : Every [b377,b378,b379] := block (decodeOpcodes 56 25107869364539299009884924895690435959375774) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb86 : Every [b381,b382,b383,b384,b385,b386] := block (decodeOpcodes 247 657999734019804148941006989334244189838736956160081531860876837230260486701328663280088793764417459515688655600786337978428702608677070987956761925066146835503829899815537964182153724245898797783) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb87 : Every [b387,b388,b389] := block (decodeOpcodes 114 43649786518544153249245976155597923807617786108159098569655871302385905679466144269005) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb380 : Safe b380 := split b380 (join gb86 gb87) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb88 : Every [b390,b391,b392,b393,b394] := block (decodeOpcodes 134 129726330621992879988307941449768283193502822985837375622730720101448628057981989566567227536059493360690846) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb352 : Safe b352 := split b352 (join (singleton hb353) (join gb85 (join (singleton hb380) gb88))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb89 : Every [b397,b398,b399,b400,b401] := block (decodeOpcodes 24 2018782671422859) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb90 : Every [b403,b404,b405,b406] := block (decodeOpcodes 86 112528141456982167343997104370985215105153629053341423906041540842086925681544062637285837) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb91 : Every [b407,b408,b409,b410] := block (decodeOpcodes 256 307397282195327186940323827664633517329484734250485017201778000614820030238423544944911472833100302958225844581758679606465941448527020291562839633642255234837680381801176419614353105747) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb402 : Safe b402 := split b402 (join gb90 gb91) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb92 : Every [b411,b412] := block (decodeOpcodes 4 329) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb396 : Safe b396 := split b396 (join gb89 (join (singleton hb402) gb92)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb93 : Every [b413,b414,b415,b416,b417,b418,b419,b420,b421,b422,b423] := block (decodeOpcodes 180 1371127227129585724183791362665000514842012309681587129365179022469034740664187221535654148402244870603753539692767287667200420057920846659159702) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb395 : Safe b395 := split b395 (join (singleton hb396) gb93) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb94 : Every [b424,b425,b426,b427,b428] := block (decodeOpcodes 87 76508327672292792115543936173090437538403912451155) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb203 : Safe b203 := split b203 (join (singleton hb204) (join gb78 (join (singleton hb352) (join (singleton hb395) gb94)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb95 : Every [b429,b430,b431] := block (decodeOpcodes 194 34349150134443015916203991389254317378041727181073819248179737438415658502325343988639532103036541108274336092243252538563115258355130604705637197) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb7 : Safe b7 := split b7 (join gb3 (join (singleton hb9) (join gb31 (join (singleton hb134) (join (singleton hb161) (join gb38 (join (singleton hb170) (join (singleton hb203) gb95)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb96 : Every [b432,b433,b434,b435,b436,b437] := block (decodeOpcodes 198 418761328673836461258733438920444226142954430806361357726100050786665410403662907138452456559336378319994310653169036979995110297163112088) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb97 : Every [b439] := block (decodeOpcodes 20 39638299739023) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb98 : Every [b442,b443] := block (decodeOpcodes 8 17) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb99 : Every [b446,b447,b448,b449,b450,b451,b452,b453] := block (decodeOpcodes 191 241460636689831661967841117927166428134577273644523087155516508562135222112889136059192717466273316563959086185380141402108247193603181810229218199324071437) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb100 : Every [b454,b455,b456,b457] := block (decodeOpcodes 221 81334616383030549111240225152251522074471877361766943374509303497292256970039765533387047846194169968967428203407656515965712607718494564146925697836328046657539608695416325113239) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb445 : Safe b445 := split b445 (join gb99 gb100) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb101 : Every [b458,b459,b460,b461,b462,b463,b464,b465,b466] := block (decodeOpcodes 154 948531993791390738355430189060481513834430176385498882085528405726318956078467051901476553627493604091791) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb444 : Safe b444 := split b444 (join (singleton hb445) gb101) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb102 : Every [b467,b468,b469,b470] := block (decodeOpcodes 10 1682) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb441 : Safe b441 := split b441 (join gb98 (join (singleton hb444) gb102)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb103 : Every [b471,b472,b473,b474,b475,b476] := block (decodeOpcodes 48 3492403145557673002059224320166) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb440 : Safe b440 := split b440 (join (singleton hb441) gb103) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb104 : Every [b477,b478,b479,b480,b481,b482] := block (decodeOpcodes 113 3566743181020644861355042718065492152748330071543567174639822337032671207577096424703126) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb105 : Every [b485,b486,b487,b488,b489,b490,b491] := block (decodeOpcodes 246 10522325204459553887200365293661815452080552242960710412185726134784545197300075809816921681532006446134114433269204898211301525779152266585617215662211806191808523200315325015945103820907370079069) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb106 : Every [b492,b493,b494] := block (decodeOpcodes 111 36669389215237604103484583223052510955334369728965935399865749882263843948779859246023471575) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb484 : Safe b484 := split b484 (join gb105 gb106) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb107 : Every [b495,b496,b497,b498] := block (decodeOpcodes 59 809175243675019368058102951991108172533901331) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb108 : Every [b499,b500,b501] := block (decodeOpcodes 239 64289428861216039281513977962162456183804469130581352403341396533164404664604393932350904682603182545820058544993910358528685778685821667087565387380354614657426166287394723122744222817833463572769125717428983419044545764400644605392213) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb109 : Every [b502,b503,b504,b505] := block (decodeOpcodes 24 12996900009123211993803) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb483 : Safe b483 := split b483 (join (singleton hb484) (join gb107 (join gb108 gb109))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb110 : Every [b506] := block (decodeOpcodes 8 74441) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb111 : Every [b509,b510,b511,b512,b513] := block (decodeOpcodes 21 77316333585) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb112 : Every [b515,b516] := block (decodeOpcodes 73 245449914290836062628094865775303834231866457) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb113 : Every [b517,b518,b519,b520,b521] := block (decodeOpcodes 228 18709402350298968800505021843545156529907913209031288975530873646273030019198086595634036566009679286073231591367659626516519854564469839240390845458332102715011025952550785539978707) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb114 : Every [b524,b525,b526,b527,b528,b529,b530,b531] := block (decodeOpcodes 199 2191931221933980448471515153740899293479472597430628079854224519270279199721961666083860968648805199881475098453199554054434642782534670567710225) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb115 : Every [b532,b533] := block (decodeOpcodes 111 40555324151970626618757661187868724355351420038711812364130558992739116778197) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb523 : Safe b523 := split b523 (join gb114 gb115) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb116 : Every [b534,b535,b536,b537,b538,b539] := block (decodeOpcodes 10 13) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb522 : Safe b522 := split b522 (join (singleton hb523) gb116) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb117 : Every [b540,b541] := block (decodeOpcodes 2 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb514 : Safe b514 := split b514 (join gb112 (join gb113 (join (singleton hb522) gb117))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb118 : Every [b542,b543,b544,b545] := block (decodeOpcodes 14 4404) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb508 : Safe b508 := split b508 (join gb111 (join (singleton hb514) gb118)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb119 : Every [b546,b547,b548,b549,b550,b551,b552] := block (decodeOpcodes 96 128774752004441293850979646331604754113704904861519774145938319399212364822) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb507 : Safe b507 := split b507 (join (singleton hb508) gb119) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb120 : Every [b553] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb438 : Safe b438 := split b438 (join gb97 (join (singleton hb440) (join gb104 (join (singleton hb483) (join gb110 (join (singleton hb507) gb120)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb121 : Every [b554,b555,b556] := block (decodeOpcodes 23 759941959439) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb6 : Safe b6 := split b6 (join (singleton hb7) (join gb96 (join (singleton hb438) gb121))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb122 : Every [b557,b558,b559,b560,b561,b562] := block (decodeOpcodes 134 11722264659837736857624443991599367810632906632663428924147786353801742727381355818643693281644433043229476) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb123 : Every [b565,b566,b567,b568,b569,b570] := block (decodeOpcodes 149 926303108235612887392390455832854770199544978654157266028914632225623278956600884548974723758668023823) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb124 : Every [b572,b573,b574,b575,b576] := block (decodeOpcodes 239 1135081077927197376946120144629541390939803577553036476764006558359581436602340645083291057827149663532222510171203247047954734687339810059935049877533284470706331218931119462453030709219522507680140875314391) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb125 : Every [b577,b578,b579,b580,b581,b582] := block (decodeOpcodes 232 51119677982600061246953602698899661354791647208086028400025705497140211698820777237810604078023465895861556330781596442518728415017555581779151023277999580708917112225953735212209129746017870661139239213250684145553937625) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb571 : Safe b571 := split b571 (join gb124 gb125) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb126 : Every [b583] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb127 : Every [b586,b587,b588,b589,b590] := block (decodeOpcodes 256 10277753827787733798008427669801988826450383301049182726993667688114636514518324060444598118292513844866640610686886004314712016657808652376506166159457518140731259336085277353051136237663945425) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb128 : Every [b591,b592,b593,b594,b595,b596] := block (decodeOpcodes 229 205949515538247921956300768021712992394573490379854072961703083126123767129901571485382424347745263515495893513490148032369640864214719692802064543999012156107) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb585 : Safe b585 := split b585 (join gb127 gb128) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb129 : Every [b597,b598,b599,b600,b601,b602] := block (decodeOpcodes 45 128759205564658034154108365876) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb130 : Every [b606,b607,b608] := block (decodeOpcodes 67 4530308933769222197281142264327435015374487) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb131 : Every [b610,b611,b612,b613] := block (decodeOpcodes 40 491301378748369019214404) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb132 : Every [b615,b616,b617,b618,b619,b620,b621,b622,b623,b624,b625,b626] := block (decodeOpcodes 71 20060609805172602489226838450411726732967152436) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb133 : Every [b628,b629,b630,b631,b632,b633,b634,b635,b636,b637,b638,b639,b640,b641,b642] := block (decodeOpcodes 249 141563710628367151313997709185734338649273095821239595672984870240004316536338871885023247676805976692787889564670407080189951153427139837006256852600839315036258163403081379059628579327388302891437830394893) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb134 : Every [b644,b645,b646,b647,b648,b649,b650,b651,b652,b653,b654] := block (decodeOpcodes 256 1853524643929761478457756236896786236690358570583299885582171817565908083361077237144802035599538688886396864505121745207593657337297656726353855534681641269471465209795739511091586470708422801) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb135 : Every [b655,b656,b657] := block (decodeOpcodes 13 427911) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb643 : Safe b643 := split b643 (join gb134 gb135) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb627 : Safe b627 := split b627 (join gb133 (singleton hb643)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb136 : Every [b658,b659,b660,b661,b662] := block (decodeOpcodes 96 1897476861781112750285035530110374909025469607091088684356421688924) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb614 : Safe b614 := split b614 (join gb132 (join (singleton hb627) gb136)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb137 : Every [b663] := block (decodeOpcodes 9 3341) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb138 : Every [b665,b666,b667,b668,b669,b670,b671,b672,b673] := block (decodeOpcodes 178 20932328188195219499105198113792072780068097271140758757103857094752351062695600668931024272439871295734918594041496) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb139 : Every [b674,b675] := block (decodeOpcodes 87 167297439413573995357813192867086873873666147110009520248632021) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb664 : Safe b664 := split b664 (join gb138 gb139) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb140 : Every [b676] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb609 : Safe b609 := split b609 (join gb131 (join (singleton hb614) (join gb137 (join (singleton hb664) gb140)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb141 : Every [b677,b678,b679,b680,b681,b682] := block (decodeOpcodes 77 343542621036216426468171494391085253180637841500926221839) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb605 : Safe b605 := split b605 (join gb130 (join (singleton hb609) gb141)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb142 : Every [b683,b684,b685] := block (decodeOpcodes 47 111989114590613927553409602716619) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb143 : Every [b687,b688,b689,b690,b691,b692,b693,b694,b695,b696,b697] := block (decodeOpcodes 52 7555786573437577535752500) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb144 : Every [b698,b699] := block (decodeOpcodes 253 1775609125230105077722891912237537319078616542174484069058983964217358223290942646487695671348102856878584612494983132467069710407935859278724934851364818848916555835278919138435289514855) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb145 : Every [b700,b701] := block (decodeOpcodes 26 1321818843704750543) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb686 : Safe b686 := split b686 (join gb143 (join gb144 gb145)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb146 : Every [b702,b703,b704,b705,b706] := block (decodeOpcodes 14 9442829) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb604 : Safe b604 := split b604 (join (singleton hb605) (join gb142 (join (singleton hb686) gb146))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb147 : Every [b707,b708,b709,b710,b711,b712,b713,b714,b715,b716] := block (decodeOpcodes 114 1069128267892979377375297470267223109857037860958511914948516519677854789110718481) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb603 : Safe b603 := split b603 (join (singleton hb604) gb147) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb148 : Every [b717,b718,b719,b720] := block (decodeOpcodes 17 1476953225) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb584 : Safe b584 := split b584 (join (singleton hb585) (join gb129 (join (singleton hb603) gb148))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb149 : Every [b721,b722,b723] := block (decodeOpcodes 25 511181779) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb564 : Safe b564 := split b564 (join gb123 (join (singleton hb571) (join gb126 (join (singleton hb584) gb149)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb150 : Every [b724,b725,b726] := block (decodeOpcodes 3 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb151 : Every [b728,b729,b730,b731,b732,b733] := block (decodeOpcodes 236 761658638916749037019388016784359907390954038447860713485662710460598715492979762275222349678678492442979254646597449144179645011215840178039599793279601680656400443273995971134044702110) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb152 : Every [b734,b735] := block (decodeOpcodes 30 199368961243218895) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb727 : Safe b727 := split b727 (join gb151 gb152) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb153 : Every [b736,b737] := block (decodeOpcodes 8 296073) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb563 : Safe b563 := split b563 (join (singleton hb564) (join gb150 (join (singleton hb727) gb153))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb154 : Every [b738,b739] := block (decodeOpcodes 2 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb155 : Every [b742,b743,b744,b745] := block (decodeOpcodes 39 4323467737064098854) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb156 : Every [b748,b749] := block (decodeOpcodes 2 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb157 : Every [b751,b752,b753,b754,b755] := block (decodeOpcodes 58 1531459041138882281186219544495752570257) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb158 : Every [b757,b758,b759,b760,b761,b762] := block (decodeOpcodes 106 482962875323235963619394497147208463328762296282696713158361412565) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb159 : Every [b765,b766,b767,b768,b769,b770,b771,b772] := block (decodeOpcodes 214 599176581881395246670637918084711265746031651308438674311216480060262426277575646566390320276629338515484102537310985999927761586052301435064154853418338573) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb160 : Every [b773,b774] := block (decodeOpcodes 96 8553829601060558925522370558261368806978687912341606664981129436458530506778444369) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb764 : Safe b764 := split b764 (join gb159 gb160) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb161 : Every [b775,b776,b777,b778,b779] := block (decodeOpcodes 20 23629149197) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb763 : Safe b763 := split b763 (join (singleton hb764) gb161) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb756 : Safe b756 := split b756 (join gb158 (singleton hb763)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb162 : Every [b780,b781,b782,b783] := block (decodeOpcodes 78 2096387227927664018338169494384090398807422010534038) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb750 : Safe b750 := split b750 (join gb157 (join (singleton hb756) gb162)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb163 : Every [b784,b785,b786,b787,b788] := block (decodeOpcodes 23 2040546315) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb747 : Safe b747 := split b747 (join gb156 (join (singleton hb750) gb163)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb164 : Every [b789,b790,b791,b792,b793,b794,b795,b796] := block (decodeOpcodes 239 40865443170991349828579986685039606461843928097017926587157614848199762997733295637379671904380510921736718110665860068655718355951228892768472254223862496184516604262672619034783916711219750) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb746 : Safe b746 := split b746 (join (singleton hb747) gb164) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb165 : Every [b797,b798,b799] := block (decodeOpcodes 177 8252077215242682631237166699583140926260118411525367947890657745301471179928058207542705051034666858519429085963822698533354110824747289871) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb166 : Every [b801,b802,b803,b804,b805] := block (decodeOpcodes 191 49499892896556471442735435838750154846974338153984185283713529189086849284816520905207004690366415015248104967032043223489973519) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb167 : Every [b806,b807,b808,b809] := block (decodeOpcodes 137 5220604173854629864566435111674308559176633665580875372994596965125574757169022551) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb800 : Safe b800 := split b800 (join gb166 gb167) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb168 : Every [b810,b811,b812,b813] := block (decodeOpcodes 62 40074148358687459506137337492743079313) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb169 : Every [b816,b817] := block (decodeOpcodes 76 19000012690220851764095795447098271999935969199195) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb170 : Every [b819,b820,b821,b822,b823,b824,b825] := block (decodeOpcodes 246 153897946761351543734449633885059694759169929336285485483975568637949829416145360490124520335912616492689337513882104959437599824395346620692892271828417453943779459528188436931091801045) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb171 : Every [b826] := block (decodeOpcodes 36 435804330128105109393058870225) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb818 : Safe b818 := split b818 (join gb170 gb171) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb172 : Every [b827,b828,b829,b830] := block (decodeOpcodes 77 17121059158403633201672669707852285342206779020450835114) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb173 : Every [b834,b835,b836,b837,b838,b839,b840,b841,b842] := block (decodeOpcodes 47 449699094057014963039436169859102) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb174 : Every [b844,b845,b846,b847,b848,b849,b850,b851,b852,b853,b854,b855,b856,b857] := block (decodeOpcodes 130 38523039647815295718176776719898142418325579286222957459042463212968675112662743678335670776367369) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb175 : Every [b859,b860,b861,b862,b863] := block (decodeOpcodes 69 6589612007564625617438473679899505083587262735437) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb176 : Every [b864] := block (decodeOpcodes 208 11055723990313177072984503645874957986314176543184308397943846813436189073413788461662252284229912004522370552914825505392835286373233921423706574233419875286336878127584765859) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb177 : Every [b865,b866,b867,b868,b869,b870,b871,b872,b873,b874,b875,b876,b877,b878] := block (decodeOpcodes 146 25840568383276355989234590844636722783721693682738015156121273735475888405872185370978694508868102517126915281) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb858 : Safe b858 := split b858 (join gb175 (join gb176 gb177)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb843 : Safe b843 := split b843 (join gb174 (singleton hb858)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb178 : Every [b879,b880,b881,b882,b883,b884,b885,b886,b887] := block (decodeOpcodes 218 1658561957958148916896317946737471845599100844120808957367545391239723263119467410429265339784678126599719789146395933571299490128676202632723572) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb833 : Safe b833 := split b833 (join gb173 (join (singleton hb843) gb178)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb179 : Every [b889,b890,b891,b892,b893,b894,b895,b896] := block (decodeOpcodes 249 175049191754134382790347288700073717705038397727467270429451655514022987667036598031280360147228882295252351680096886078418381157885000786550454348524220727661205739338616969384) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb180 : Every [b897] := block (decodeOpcodes 13 1219674571) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb888 : Safe b888 := split b888 (join gb179 gb180) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb181 : Every [b898,b899,b900] := block (decodeOpcodes 22 8040320068291866) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb182 : Every [b902,b903,b904,b905,b906,b907] := block (decodeOpcodes 33 51524854320381693210) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb183 : Every [b909,b910,b911,b912,b913,b914,b915,b916] := block (decodeOpcodes 85 1257117773961574969950152100539743289626085873424051322228715823443569078302) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb184 : Every [b918,b919,b920,b921,b922,b923,b924,b925,b926,b927] := block (decodeOpcodes 112 350528676360580160390489009845037997839292645009715280173847053109274) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb185 : Every [b928,b929,b930,b931] := block (decodeOpcodes 202 232981002582635482907756638508740165835826524658814795376729729839830896266500133785690972482079913713676155191658383221474079613405) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb917 : Safe b917 := split b917 (join gb184 gb185) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb186 : Every [b932,b933,b934,b935,b936,b937] := block (decodeOpcodes 160 1298689781681818623065568336668629576609522212586266250801202178720992365918646161390062580592021810) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb908 : Safe b908 := split b908 (join gb183 (join (singleton hb917) gb186)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb187 : Every [b938,b939,b940,b941,b942,b943,b944,b945,b946] := block (decodeOpcodes 255 2240949844992748462082342512368696406524980118650006758488429155380553845283814819819027048762489172514234133354124125166376860611761253324431718721119544895921129530460) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb901 : Safe b901 := split b901 (join gb182 (join (singleton hb908) gb187)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb188 : Every [b948,b949,b950,b951,b952,b953,b954,b955,b956,b957,b958] := block (decodeOpcodes 91 42231895547183034764585737492451230597302274859048994) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb189 : Every [b959,b960,b961,b962,b963] := block (decodeOpcodes 256 1307695299867144273092688219934672591029242584396524045821972321752717453261382316597134356002161323449446761722743370474535561356165173545439568967064591899857659088584245680245750515345016733) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb190 : Every [b964,b965,b966] := block (decodeOpcodes 100 2289887808836310975415519373999166011975472046731645410347196885) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb947 : Safe b947 := split b947 (join gb188 (join gb189 gb190)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb191 : Every [b967,b968,b969,b970] := block (decodeOpcodes 25 8304763379405031055) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb192 : Every [b972,b973,b974,b975,b976,b977] := block (decodeOpcodes 256 28313915573660075301938966457675344174659518722368493563537346540719647206569528927449383560458253985204584138697428897580178781313215315277073937771211757253656286005262081070264971956762) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb193 : Every [b978,b979,b980] := block (decodeOpcodes 207 1140621851958998876363618167811845933469873087761493829571694015304930144375135448195049111417447813881832651694119824237417121951) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb194 : Every [b982,b983,b984,b985,b986,b987,b988] := block (decodeOpcodes 26 2017772890686698548) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb195 : Every [b990,b991,b992,b993,b994,b995,b996,b997,b998] := block (decodeOpcodes 82 488654536620882649757582112299044044818212118962742341) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb196 : Every [b999,b1000,b1001,b1002] := block (decodeOpcodes 245 11101561796098035690078245609118129173170764068385678006085196527609714135203051575669304986884789201342178721263444913851796528897920071503988710002315932782806674823068399761041711664005387986267) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb989 : Safe b989 := split b989 (join gb195 gb196) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb197 : Every [b1003,b1004,b1005,b1006,b1007] := block (decodeOpcodes 33 2886264164154) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb981 : Safe b981 := split b981 (join gb194 (join (singleton hb989) gb197)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb198 : Every [b1008,b1009] := block (decodeOpcodes 17 557079) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb971 : Safe b971 := split b971 (join gb192 (join gb193 (join (singleton hb981) gb198))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb199 : Every [b1010] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb200 : Every [b1012,b1013,b1014,b1015,b1016,b1017,b1018] := block (decodeOpcodes 49 12233315786507795585225926031595853846) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb201 : Every [b1019,b1020,b1021,b1022,b1023,b1024,b1025] := block (decodeOpcodes 252 34461040645431055400421656102346966100517077765934934044129385052086460883193018973325799547551039767558428437171189683409543821816128084533907597294878572739932516213300030736033) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1011 : Safe b1011 := split b1011 (join gb200 gb201) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb202 : Every [b1026] := block (decodeOpcodes 9 3341) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb832 : Safe b832 := split b832 (join (singleton hb833) (join (singleton hb888) (join gb181 (join (singleton hb901) (join (singleton hb947) (join gb191 (join (singleton hb971) (join gb199 (join (singleton hb1011) gb202))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb203 : Every [b1028] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb204 : Every [b1030,b1031,b1032] := block (decodeOpcodes 10 76) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb205 : Every [b1034,b1035,b1036,b1037,b1038,b1039,b1040,b1041,b1042,b1043,b1044] := block (decodeOpcodes 153 128079372076872779882488304952367893714826890051550473854675546607190557165992413987593233075543310064715959630961724) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb206 : Every [b1045,b1046,b1047] := block (decodeOpcodes 246 406501370095220832940029649963180253856611014859098635391747453998402698608111017044454310232570050958836957404343046750236417221171840629005236266860535153740751842537114913) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb207 : Every [b1048,b1049] := block (decodeOpcodes 99 401988914130694112191977277448556732607734146699981010668998863298742977689) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1033 : Safe b1033 := split b1033 (join gb205 (join gb206 gb207)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb208 : Every [b1050,b1051,b1052] := block (decodeOpcodes 3 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1029 : Safe b1029 := split b1029 (join gb204 (join (singleton hb1033) gb208)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb209 : Every [b1053,b1054,b1055,b1056] := block (decodeOpcodes 19 251892300) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1027 : Safe b1027 := split b1027 (join gb203 (join (singleton hb1029) gb209)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb210 : Every [b1057,b1058,b1059] := block (decodeOpcodes 252 113205225611897421953768044246730413978932145481397358071821287678457879091202722418147060078994169222437291451451234058277348767079985488200240585506844898520878618643910535568706242663505) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb211 : Every [b1060,b1061,b1062,b1063,b1064,b1065,b1066,b1067,b1068] := block (decodeOpcodes 233 7606895528147379550319481918877580596269674998754184633184888250683407041286109342893046451958836857720938888492614296479313152146994378101881853980807725752676840621576515552203) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb831 : Safe b831 := split b831 (join (singleton hb832) (join (singleton hb1027) (join gb210 gb211))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb212 : Every [b1069,b1070,b1071,b1072,b1073] := block (decodeOpcodes 217 16227820687354928283609013336094736387602284854660217011520593318601489162500734585577697079540453444147468900157354184386210631695470631933718980968618591230014152) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb213 : Every [b1074,b1075] := block (decodeOpcodes 92 2158194466040380745049692402434444127337421751161099195987) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb815 : Safe b815 := split b815 (join gb169 (join (singleton hb818) (join gb172 (join (singleton hb831) (join gb212 gb213))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb214 : Every [b1076,b1077,b1078,b1079,b1080,b1081,b1082,b1083] := block (decodeOpcodes 139 1249710499291950559420482485741258536613873144394757428971171366856767398766288076823104782863060160925928772) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb215 : Every [b1085,b1086,b1087,b1088,b1089,b1090,b1091,b1092] := block (decodeOpcodes 229 1758399073574759529580616963158079532488994024426654644198404836781481648011157336732079308971226285242331152377620016545162243148164922695672894890112744035451740677133370197) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb216 : Every [b1093,b1094,b1095,b1096,b1097] := block (decodeOpcodes 156 64164590181195456707651131960006054620679750266936327520208534440618447383319751868579846255303334094196793463854165) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1084 : Safe b1084 := split b1084 (join gb215 gb216) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb217 : Every [b1098] := block (decodeOpcodes 43 223117899238073729281444977103693) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb218 : Every [b1100] := block (decodeOpcodes 248 8004434117765361013906222271017411829923905397291731863435986370424901462636267565726654429092624495438815535391067826675886630501945448219709074993430968012493474388045368462410749546223340839) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb219 : Every [b1101,b1102,b1103,b1104,b1105,b1106,b1107,b1108,b1109,b1110,b1111,b1112] := block (decodeOpcodes 82 4569712441949128328622617582930723102970824066164467502627042483725552277) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1099 : Safe b1099 := split b1099 (join gb218 gb219) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb220 : Every [b1113,b1114,b1115,b1116] := block (decodeOpcodes 34 2162643851873485651) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb814 : Safe b814 := split b814 (join (singleton hb815) (join gb214 (join (singleton hb1084) (join gb217 (join (singleton hb1099) gb220))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb221 : Every [b1117] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb741 : Safe b741 := split b741 (join gb155 (join (singleton hb746) (join gb165 (join (singleton hb800) (join gb168 (join (singleton hb814) gb221)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb222 : Every [b1118,b1119,b1120,b1121,b1122,b1123,b1124,b1125] := block (decodeOpcodes 10 36) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb740 : Safe b740 := split b740 (join (singleton hb741) gb222) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb223 : Every [b1126] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb4 : Safe b4 := split b4 (join gb2 (join (singleton hb6) (join gb122 (join (singleton hb563) (join gb154 (join (singleton hb740) gb223)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb224 : Every [b1127] := block (decodeOpcodes 13 852939) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb225 : Every [b1129,b1130,b1131,b1132] := block (decodeOpcodes 208 214429105003649525757193858897184210496836015398237316708570980221446086172937355997369478548920599877171056682383841673627207957954118846357) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb226 : Every [b1135,b1136,b1137,b1138,b1139,b1140,b1141,b1142] := block (decodeOpcodes 250 547500188356591702178628292447365485427478558085982908674225117934839428665575949445974252682709126325158415385145019351944695854057330014281377669879261587457243190102833345812657778001541765692) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb227 : Every [b1144,b1145,b1146,b1147] := block (decodeOpcodes 7 22) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb228 : Every [b1149,b1150,b1151,b1152,b1153,b1154] := block (decodeOpcodes 112 260551642148345115522476132581360624797713292208459554668773384042449205763595) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb229 : Every [b1156] := block (decodeOpcodes 24 340213669384926674571733) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb230 : Every [b1159,b1160,b1161,b1162,b1163,b1164,b1165,b1166,b1167,b1168,b1169,b1170,b1171] := block (decodeOpcodes 253 1151551508455552817836806446421002816200673836684122773679687439724253115801336477752853681153355507546695810066430860773207802926410352656314080214425029179602266320089786639920272621082030914340363617522737993) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb231 : Every [b1172] := block (decodeOpcodes 4 11) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1158 : Safe b1158 := split b1158 (join gb230 gb231) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb232 : Every [b1173,b1174,b1175,b1176,b1177,b1178,b1179,b1180] := block (decodeOpcodes 27 1268974011815433) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1157 : Safe b1157 := split b1157 (join (singleton hb1158) gb232) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb233 : Every [b1181,b1182,b1183,b1184,b1185,b1186] := block (decodeOpcodes 43 393199967441793239694105834189214292945042) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1155 : Safe b1155 := split b1155 (join gb229 (join (singleton hb1157) gb233)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb234 : Every [b1187] := block (decodeOpcodes 12 90957) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1148 : Safe b1148 := split b1148 (join gb228 (join (singleton hb1155) gb234)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb235 : Every [b1188,b1189,b1190] := block (decodeOpcodes 102 1661057485619954682327950817393150138857611654630767634031308109183960839143752843) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1143 : Safe b1143 := split b1143 (join gb227 (join (singleton hb1148) gb235)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1134 : Safe b1134 := split b1134 (join gb226 (singleton hb1143)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb236 : Every [b1193,b1194] := block (decodeOpcodes 50 217305229361047962883064655) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb237 : Every [b1197,b1198,b1199,b1200] := block (decodeOpcodes 170 1635790276925360412086091293940868693787023976602690840306639893100508507252289868561177097546851997867115929777727436840351720347763283) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb238 : Every [b1201,b1202,b1203] := block (decodeOpcodes 100 20871074494212913335814885948274346558577174828379286235838579421939712062678910035) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1196 : Safe b1196 := split b1196 (join gb237 gb238) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb239 : Every [b1204,b1205,b1206,b1207,b1208,b1209] := block (decodeOpcodes 63 196006299797160166435362231754348155965455) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1195 : Safe b1195 := split b1195 (join (singleton hb1196) gb239) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb240 : Every [b1210,b1211,b1212] := block (decodeOpcodes 62 61356996312853721780751021922046109099816147) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1192 : Safe b1192 := split b1192 (join gb236 (join (singleton hb1195) gb240)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb241 : Every [b1213,b1214,b1215,b1216,b1217] := block (decodeOpcodes 15 5767885) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1191 : Safe b1191 := split b1191 (join (singleton hb1192) gb241) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb242 : Every [b1218,b1219,b1220,b1221,b1222] := block (decodeOpcodes 5 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1133 : Safe b1133 := split b1133 (join (singleton hb1134) (join (singleton hb1191) gb242)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb243 : Every [b1223,b1224,b1225] := block (decodeOpcodes 3 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1128 : Safe b1128 := split b1128 (join gb225 (join (singleton hb1133) gb243)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb244 : Every [b1226,b1227] := block (decodeOpcodes 2 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb245 : Every [b1229] := block (decodeOpcodes 14 303696143) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb246 : Every [b1232,b1233] := block (decodeOpcodes 2 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb247 : Every [b1235,b1236] := block (decodeOpcodes 189 12899934050794571202233665617297656439665595332123617156068333703516643665628753267465680184455067590957818758639984745681494449906404112546531904406150117968611425656509072465) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb248 : Every [b1237,b1238,b1239] := block (decodeOpcodes 111 50709782381988083557775807513219907479004995116027133146681233947263687733201919402961) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1234 : Safe b1234 := split b1234 (join gb247 gb248) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb249 : Every [b1240] := block (decodeOpcodes 213 5087377475011502926961052961503014744695784270885751619154599809660397154937577732960680805929998283931372272003519811652664960281863545067679436693233657104143868749) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb250 : Every [b1241] := block (decodeOpcodes 82 2263221759226889794716781914114585332639446248197763603591107535) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1231 : Safe b1231 := split b1231 (join gb246 (join (singleton hb1234) (join gb249 gb250))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb251 : Every [b1242,b1243] := block (decodeOpcodes 2 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1230 : Safe b1230 := split b1230 (join (singleton hb1231) gb251) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb252 : Every [b1244,b1245,b1246,b1247] := block (decodeOpcodes 83 57852549555623522452112174013951819970194513804547205312897995) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1228 : Safe b1228 := split b1228 (join gb245 (join (singleton hb1230) gb252)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb253 : Every [b1248,b1249,b1250,b1251,b1252,b1253,b1254] := block (decodeOpcodes 47 259814953761576458659611918793) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb2 : Safe b2 := split b2 (join gb1 (join (singleton hb4) (join gb224 (join (singleton hb1128) (join gb244 (join (singleton hb1228) gb253)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb254 : Every [b1256] := block (decodeOpcodes 27 180389053273) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb255 : Every [b1259,b1260,b1261,b1262,b1263,b1264,b1265,b1266,b1267] := block (decodeOpcodes 250 631967572928396426092292242493113141055468862610972264255733983807511295147187110665485310490209039569462409758708963316514148933283032625407466575644162543175601848165580814939916366567364945801207750318573489935) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb256 : Every [b1268] := block (decodeOpcodes 102 47043851495462588791734822579791144285983550896108269906826826576193042875291) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1258 : Safe b1258 := split b1258 (join gb255 gb256) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb257 : Every [b1269,b1270,b1271,b1272] := block (decodeOpcodes 7 11) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb258 : Every [b1275,b1276,b1277,b1278,b1279,b1280,b1281,b1282,b1283] := block (decodeOpcodes 178 329627749700898866726064897967613200869048346410125973026160400475784521752145128620287603091620211854258825974523760898472628179120580623) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb259 : Every [b1286] := block (decodeOpcodes 116 223612377012295906231114898276598713071447805105773792549445136286902579914157096626034211) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb260 : Every [b1287,b1288] := block (decodeOpcodes 238 63004291421127439464442270892681648517671803383888344663246452643014176716270045173754032437299717753380297881945755286069725036902908513604225603066563428108993787278551705374852488789500955) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb261 : Every [b1289,b1290,b1291,b1292,b1293,b1294,b1295,b1296] := block (decodeOpcodes 94 6082884273809754335828606339723705267287038996748849876639688121519371) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb262 : Every [b1298,b1299,b1300,b1301,b1302,b1303,b1304] := block (decodeOpcodes 249 60585191350341360761844685962314704323157153984309913022992989051508599002920981090061074117122136442202241368761223930795952592280158091976087383476642348853154508542494019054425543121538218177100460578068281719612883863837309235944883282509) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb263 : Every [b1305,b1306,b1307,b1308,b1309,b1310] := block (decodeOpcodes 205 8566202642183885239755234296210955735383107005683424693829083032451974075950492860344042994854688705169106566569552127148535159796319673560928011533) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb264 : Every [b1312,b1313,b1314,b1315,b1316,b1317,b1318,b1319,b1320,b1321,b1322,b1323,b1324,b1325,b1326,b1327] := block (decodeOpcodes 189 634218312915755018315662739168422342343396333044811588248084067021419710360181820949462562871006333597791218675622642596894038597933251403481813) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb265 : Every [b1329,b1330,b1331,b1332,b1333,b1334,b1335,b1336,b1337,b1338,b1339,b1340,b1341,b1342] := block (decodeOpcodes 167 6218953436319235818738260565933029668190794931380622828113603321196547266268288677958642804520555538803261981718) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb266 : Every [b1343,b1344,b1345,b1346,b1347,b1348] := block (decodeOpcodes 253 24456634455407270058496323275376410131805537759835492325339154456883326534799530029176840946813398002670396532211829753221264737856014770943915860530010123668751362041362348900171341179591343414511003) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb267 : Every [b1349,b1350,b1351] := block (decodeOpcodes 100 3729711677350918792539857139995658907582539420857602475163) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1328 : Safe b1328 := split b1328 (join gb265 (join gb266 gb267)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb268 : Every [b1352,b1353,b1354] := block (decodeOpcodes 3 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1311 : Safe b1311 := split b1311 (join gb264 (join (singleton hb1328) gb268)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb269 : Every [b1355] := block (decodeOpcodes 8 4623) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1297 : Safe b1297 := split b1297 (join gb262 (join gb263 (join (singleton hb1311) gb269))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb270 : Every [b1356,b1357,b1358,b1359,b1360,b1361] := block (decodeOpcodes 138 10833286178362038441030481706691414720321361874284522288610132547596541847476416445297380730638428694786806652451) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1285 : Safe b1285 := split b1285 (join gb259 (join gb260 (join gb261 (join (singleton hb1297) gb270)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb271 : Every [b1363,b1364,b1365,b1366,b1367,b1368,b1369,b1370,b1371,b1372] := block (decodeOpcodes 226 3991886138188285044412377686138733278607065650365321657627233237491047187717842773719056067499586575048367367702775097028563870393084773237904203142606876697429) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb272 : Every [b1373,b1374,b1375] := block (decodeOpcodes 104 18109389764229069590682370848577617771151748813531500296607946069) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1362 : Safe b1362 := split b1362 (join gb271 gb272) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb273 : Every [b1376,b1377,b1378,b1379,b1380,b1381,b1382,b1383,b1384,b1385] := block (decodeOpcodes 215 2853237682731873159566359228442656304394889029018359768474657800182574036885032433069546445617867898404257350077760340975931667167574282083171069953909889346177752184113449171026513) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb274 : Every [b1388,b1389,b1390,b1391,b1392,b1393,b1394,b1395,b1396,b1397] := block (decodeOpcodes 214 99518208517719009497230738968602319068426453693923949524556903128559850612196255078325598546286007746828475248020350824284706263825585091880969564932362358342743) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb275 : Every [b1398,b1399,b1400,b1401,b1402,b1403] := block (decodeOpcodes 142 9994032226218759230355671992857832931836184792473349108361066198374871234755019597315831664770373198356800987) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1387 : Safe b1387 := split b1387 (join gb274 gb275) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb276 : Every [b1404,b1405,b1406,b1407,b1408,b1409,b1410,b1411,b1412,b1413,b1414,b1415] := block (decodeOpcodes 79 92431105399459787835235692755433244602180479386450329129888088653) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb277 : Every [b1418,b1419,b1420,b1421,b1422,b1423,b1424,b1425,b1426,b1427,b1428] := block (decodeOpcodes 236 30476693213574325913722815125980488718082524155166134178803557511997661731008105622176636789104757250385605584262480394585854114011187761169113043143307118588259805431709930188538352157) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb278 : Every [b1429,b1430,b1431,b1432,b1433,b1434] := block (decodeOpcodes 117 113642743938107928537059516207794517374405510379678569169848105610146867797856976539095589) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb279 : Every [b1436,b1437,b1438,b1439] := block (decodeOpcodes 9 1345888715) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb280 : Every [b1441,b1442,b1443,b1444,b1445,b1446,b1447,b1448,b1449,b1450,b1451,b1452] := block (decodeOpcodes 231 2227323129554051374056580924812642608896808574453356882363827184283325950550902705385135480822975229967371167650106480205880960931754272032671447052788459318717086162428855443) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb281 : Every [b1453,b1454] := block (decodeOpcodes 40 277840583893103028175233934553) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1440 : Safe b1440 := split b1440 (join gb280 gb281) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb282 : Every [b1455,b1456,b1457,b1458,b1459,b1460,b1461,b1462,b1463] := block (decodeOpcodes 36 99540240260855240129046972182) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1435 : Safe b1435 := split b1435 (join gb279 (join (singleton hb1440) gb282)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb283 : Every [b1464] := block (decodeOpcodes 7 17) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1417 : Safe b1417 := split b1417 (join gb277 (join gb278 (join (singleton hb1435) gb283))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb284 : Every [b1465,b1466,b1467,b1468,b1469,b1470,b1471,b1472,b1473,b1474,b1475,b1476,b1477] := block (decodeOpcodes 107 1048473613157444990010809281919752638379194389179552802840646989993130687398739) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1416 : Safe b1416 := split b1416 (join (singleton hb1417) gb284) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1386 : Safe b1386 := split b1386 (join (singleton hb1387) (join gb276 (singleton hb1416))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb285 : Every [b1478] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb286 : Every [b1481,b1482,b1483,b1484,b1485,b1486,b1487,b1488,b1489,b1490,b1491,b1492,b1493] := block (decodeOpcodes 250 22918515161263309158536564428562640063244236145293852785959081202992165549394827411615187837553679999525891739630918138922511646614768809255807753336058794328619260357929697231814060387028419454924589003454406069521) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb287 : Every [b1494,b1495] := block (decodeOpcodes 35 6233400987643670913628866457) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1480 : Safe b1480 := split b1480 (join gb286 gb287) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb288 : Every [b1496,b1497,b1498,b1499,b1500,b1501,b1502,b1503,b1504,b1505] := block (decodeOpcodes 36 26058764443936274663695) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1479 : Safe b1479 := split b1479 (join (singleton hb1480) gb288) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb289 : Every [b1506,b1507,b1508] := block (decodeOpcodes 14 1954) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1284 : Safe b1284 := split b1284 (join (singleton hb1285) (join (singleton hb1362) (join gb273 (join (singleton hb1386) (join gb285 (join (singleton hb1479) gb289)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb290 : Every [b1511,b1512,b1513,b1514,b1515,b1516,b1517] := block (decodeOpcodes 94 1910488648018253125694255116380884027728268052913431861004941624279) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb291 : Every [b1518,b1519,b1520,b1521,b1522] := block (decodeOpcodes 177 202771931914680425001749684157826508441861777758499741115691076719135943829967185023385279854999974804772313) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1510 : Safe b1510 := split b1510 (join gb290 gb291) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb292 : Every [b1523,b1524,b1525] := block (decodeOpcodes 42 441740268784700202019577909873555882216764) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb293 : Every [b1528,b1529] := block (decodeOpcodes 254 822428682567890084845388158660468019020865902410450344107006646424124870282931829223421152303310317583187698091711401232421289423877213811578629291813878114525319186727559992468789122675402795599761) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb294 : Every [b1530,b1531,b1532,b1533,b1534] := block (decodeOpcodes 244 139977357227250763391208770149025740957181544938260853928079521349264074227336191815411905084872072929100836551732145571209876999725524082835555605577600972677502566913277676994787754386544833849642370001) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1527 : Safe b1527 := split b1527 (join gb293 gb294) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb295 : Every [b1535,b1536,b1537,b1538] := block (decodeOpcodes 70 1053606886954005431355463164806863579548519498919397018) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1526 : Safe b1526 := split b1526 (join (singleton hb1527) gb295) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb296 : Every [b1539,b1540,b1541,b1542,b1543,b1544] := block (decodeOpcodes 30 207827985982849400496717) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1509 : Safe b1509 := split b1509 (join (singleton hb1510) (join gb292 (join (singleton hb1526) gb296))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb297 : Every [b1545,b1546,b1547] := block (decodeOpcodes 5 9) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1274 : Safe b1274 := split b1274 (join gb258 (join (singleton hb1284) (join (singleton hb1509) gb297))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb298 : Every [b1548,b1549,b1550,b1551,b1552,b1553,b1554,b1555] := block (decodeOpcodes 19 109054733) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1273 : Safe b1273 := split b1273 (join (singleton hb1274) gb298) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb299 : Every [b1556,b1557,b1558] := block (decodeOpcodes 3 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1257 : Safe b1257 := split b1257 (join (singleton hb1258) (join gb257 (join (singleton hb1273) gb299))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb300 : Every [b1559,b1560,b1561,b1562,b1563,b1564,b1565,b1566] := block (decodeOpcodes 253 796501410141386697679779564416736337064168879932093177718354954962449180797853937755089965807076876940073525011784103215044155768196565981127576834260330926582497208441795646569636048843912659) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb301 : Every [b1567,b1568,b1569,b1570] := block (decodeOpcodes 67 50185538689601966101327880453002361741337739) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1255 : Safe b1255 := split b1255 (join gb254 (join (singleton hb1257) (join gb300 gb301))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb302 : Every [b1571,b1572,b1573,b1574] := block (decodeOpcodes 23 312226088335) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb303 : Every [b1577] := block (decodeOpcodes 68 11852310580179891038922476705) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb304 : Every [b1580,b1581,b1582,b1583,b1584,b1585,b1586,b1587] := block (decodeOpcodes 97 17700121772286909408280785806442689931351134527839303904081772909797384915) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb305 : Every [b1589,b1590,b1591,b1592,b1593] := block (decodeOpcodes 62 329960088944640509201998451705624003759312210015061) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb306 : Every [b1594] := block (decodeOpcodes 227 1340221600368579459957013915606166429776005957612342629685509855327010928988793395796878798704994316930357442105523480148186005359129196535730725794893) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb307 : Every [b1595,b1596,b1597,b1598] := block (decodeOpcodes 170 513336238737835345075797076444834794388728303231419852005166730096972556702700289512652342626510306308620862579064981958184738964963103823) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1588 : Safe b1588 := split b1588 (join gb305 (join gb306 gb307)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb308 : Every [b1599,b1600,b1601] := block (decodeOpcodes 155 36356100696589671187420625683653759038480350099089473265355291310468633080204856904082090706501142329125519300114685979042) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1579 : Safe b1579 := split b1579 (join gb304 (join (singleton hb1588) gb308)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb309 : Every [b1602,b1603,b1604,b1605,b1606,b1607,b1608,b1609,b1610,b1611,b1612,b1613,b1614,b1615] := block (decodeOpcodes 238 87334754067568624209596044952123132197942859247375510935193875490858384237301530184646649433775849140524962687016252472379893824063863355611673407507739756350254227137651412224346456144320008910389592803364196) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1578 : Safe b1578 := split b1578 (join (singleton hb1579) gb309) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb310 : Every [b1616,b1617] := block (decodeOpcodes 153 1251968812100188929481558729191154432904243346630979817005754272685220992188166425480119428344109467344944822052400652201516613593782) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb311 : Every [b1620] := block (decodeOpcodes 30 1328400816401667371601) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb312 : Every [b1623,b1624] := block (decodeOpcodes 28 6422293895938966219) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb313 : Every [b1626,b1627,b1628,b1629,b1630] := block (decodeOpcodes 37 257525721359991821444154159951) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb314 : Every [b1632,b1633,b1634] := block (decodeOpcodes 3 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb315 : Every [b1635] := block (decodeOpcodes 256 738135939984144760627096861709973479578458931208221552811291689626735947671957670975278590023273618151746069256049169319422532446885616054225434634480898974259539845233678238591151562316899861329) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb316 : Every [b1636,b1637,b1638] := block (decodeOpcodes 8 2825) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1631 : Safe b1631 := split b1631 (join gb314 (join gb315 gb316)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb317 : Every [b1639,b1640,b1641] := block (decodeOpcodes 89 43903918494663827713430870203704635489728692089220003328589971145161) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1625 : Safe b1625 := split b1625 (join gb313 (join (singleton hb1631) gb317)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb318 : Every [b1642,b1643,b1644,b1645,b1646,b1647] := block (decodeOpcodes 34 425809012392275994268567561) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1622 : Safe b1622 := split b1622 (join gb312 (join (singleton hb1625) gb318)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb319 : Every [b1648,b1649,b1650,b1651,b1652,b1653] := block (decodeOpcodes 135 477371005657939229525705717674022129826479241192368676976844020349303156490143361898326753462158755373843145) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb320 : Every [b1654,b1655] := block (decodeOpcodes 128 1309854661335692606696358537450437920948780636129742265139015226258594648661553507497501959255783263797482087991657260959733158993) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1621 : Safe b1621 := split b1621 (join (singleton hb1622) (join gb319 gb320)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb321 : Every [b1656,b1657,b1658,b1659,b1660,b1661,b1662,b1663] := block (decodeOpcodes 248 239104416812150465965824852006614487876997015456611052486883261369229551882870953901767212838358530412404149794718778759546527274177759037990942477201200094356176238988291278455736761941546345874) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1619 : Safe b1619 := split b1619 (join gb311 (join (singleton hb1621) gb321)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb322 : Every [b1664,b1665,b1666,b1667,b1668,b1669,b1670,b1671,b1672] := block (decodeOpcodes 115 109890746776682121537789197599680897984903014445362364583375404376839375321414172842022) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1618 : Safe b1618 := split b1618 (join (singleton hb1619) gb322) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb323 : Every [b1675,b1676,b1677,b1678,b1679,b1680] := block (decodeOpcodes 246 143028719262161132690958115815536634869326565574008405945280438807884877168853373421190355038052362341159067703493756360837890457165119196202826480997939422931758307456796037607725614) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb324 : Every [b1681,b1682,b1683,b1684] := block (decodeOpcodes 63 1571098497979000016532072056969951485135637) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1674 : Safe b1674 := split b1674 (join gb323 gb324) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb325 : Every [b1685,b1686,b1687,b1688,b1689,b1690] := block (decodeOpcodes 21 21542) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1673 : Safe b1673 := split b1673 (join (singleton hb1674) gb325) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb326 : Every [b1691,b1692] := block (decodeOpcodes 109 3353662371703303116600611161524075284833041091934143321747089569737875987704317269) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb327 : Every [b1693,b1694,b1695,b1696,b1697] := block (decodeOpcodes 229 2992235649865060618149898124770537344612710938002059023587116599899762651205620149016496088909238305632617555161247553471746059151915767073164254573952269133944638962204262418844106744783) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb328 : Every [b1698,b1699,b1700,b1701,b1702] := block (decodeOpcodes 159 107341193929746083940241737911822392799945832529086566966189303374121395782538019060066268301354442445307395496932678387988631964642492331223) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1576 : Safe b1576 := split b1576 (join gb303 (join (singleton hb1578) (join gb310 (join (singleton hb1618) (join (singleton hb1673) (join gb326 (join gb327 gb328))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb329 : Every [b1703,b1704,b1705,b1706,b1707,b1708,b1709,b1710,b1711] := block (decodeOpcodes 20 738304052) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1575 : Safe b1575 := split b1575 (join (singleton hb1576) gb329) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb330 : Every [b1713] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb331 : Every [b1715,b1716,b1717,b1718] := block (decodeOpcodes 196 13719663848259992026656523980889222826581692321091742276357544541460380591891513337628321910049682422149052988031894233028313384175705048746767) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb332 : Every [b1720] := block (decodeOpcodes 15 251732559) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb333 : Every [b1723,b1724,b1725,b1726,b1727,b1728,b1729,b1730,b1731] := block (decodeOpcodes 213 1203025866684002998411890642268822061776582547502638058236949189294029132480729330465406978570449974811221978722271448456281953776194443465324117892542929708095453489861931253786) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb334 : Every [b1733,b1734,b1735,b1736,b1737,b1738,b1739,b1740] := block (decodeOpcodes 41 2819560335053578728692406283) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb335 : Every [b1744,b1745,b1746,b1747,b1748,b1749,b1750] := block (decodeOpcodes 225 83061091923096081806642508701323099654970286312011105141887072435510216522415447394485140565270521508688134690908031722292375179044966567205425774856269317737821918294997) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb336 : Every [b1751,b1752,b1753] := block (decodeOpcodes 210 164374039759483403014297333690110530920531731763163910427883196298632667754158010833922717460192016455265233625268848660620339645485926410258615978094155079477930518143182564472112665133203162775) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1743 : Safe b1743 := split b1743 (join gb335 gb336) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb337 : Every [b1754,b1755,b1756,b1757,b1758,b1759,b1760] := block (decodeOpcodes 104 8537213330117746260865923706561712507451141890982642754305945372578756355231564621) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1742 : Safe b1742 := split b1742 (join (singleton hb1743) gb337) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb338 : Every [b1761,b1762,b1763,b1764,b1765,b1766,b1767,b1768,b1769] := block (decodeOpcodes 236 168291756038980465279969419409967627601642852693745850214263029704333912540277061738042764595568597610980033730956728076335495859141774586113337361073012384049567662891052335486568231988929534892559) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1741 : Safe b1741 := split b1741 (join (singleton hb1742) gb338) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb339 : Every [b1770] := block (decodeOpcodes 102 1119116501168582736343324225684997204490690618422007025494374269348998257360288379642575) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1732 : Safe b1732 := split b1732 (join gb334 (join (singleton hb1741) gb339)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1722 : Safe b1722 := split b1722 (join gb333 (singleton hb1732)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb340 : Every [b1771,b1772,b1773,b1774,b1775,b1776] := block (decodeOpcodes 34 117177158065654604) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1721 : Safe b1721 := split b1721 (join (singleton hb1722) gb340) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb341 : Every [b1777,b1778,b1779,b1780] := block (decodeOpcodes 220 113224006345571262378536531378058683582789386493861475147961593886544083295828169669235485252115746522802029758442379955061456788573680259966532326622947913072694832354092) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1719 : Safe b1719 := split b1719 (join gb332 (join (singleton hb1721) gb341)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb342 : Every [b1781,b1782,b1783] := block (decodeOpcodes 26 1832068238616474) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1714 : Safe b1714 := split b1714 (join gb331 (join (singleton hb1719) gb342)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb343 : Every [b1784] := block (decodeOpcodes 10 973) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb344 : Every [b1786] := block (decodeOpcodes 4 11) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb345 : Every [b1788,b1789,b1790,b1791,b1792] := block (decodeOpcodes 49 192573122838261055389880470491029877581) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb346 : Every [b1795,b1796,b1797] := block (decodeOpcodes 246 18253386871667153032144876043462334663197739684612175419902513443676570719839594005178522245809916319892574935529282853498973895594082329147563717249949936027157387548495347663959) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb347 : Every [b1798,b1799,b1800,b1801,b1802,b1803] := block (decodeOpcodes 41 63847502446176390280186637) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1794 : Safe b1794 := split b1794 (join gb346 gb347) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb348 : Every [b1804,b1805,b1806] := block (decodeOpcodes 17 22476105524875) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1793 : Safe b1793 := split b1793 (join (singleton hb1794) gb348) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb349 : Every [b1807] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1787 : Safe b1787 := split b1787 (join gb345 (join (singleton hb1793) gb349)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb350 : Every [b1808,b1809,b1810,b1811] := block (decodeOpcodes 212 360155605540338141106187993331300140250026422819000679964886989115721258650467798531914898889493019362105482569708706964145347318225324457995612945177633984611795671609573208949321) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1785 : Safe b1785 := split b1785 (join gb344 (join (singleton hb1787) gb350)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb351 : Every [b1812,b1813,b1814,b1815,b1816] := block (decodeOpcodes 24 577247864) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1712 : Safe b1712 := split b1712 (join gb330 (join (singleton hb1714) (join gb343 (join (singleton hb1785) gb351)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb352 : Every [b1818,b1819,b1820,b1821,b1822,b1823,b1824,b1825] := block (decodeOpcodes 196 25270604280676580909077045095517579272151936675662742956581902043973825807280999295885669104475717612077759512525069834874417463424900493651209339348236515) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb353 : Every [b1826,b1827] := block (decodeOpcodes 91 2291493903229870743735015103147242929235780873320679466946397143) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1817 : Safe b1817 := split b1817 (join gb352 gb353) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb354 : Every [b1828] := block (decodeOpcodes 145 1152433880544072929580471412345452170196731816373784702794886215744538596890813121873371095534453902287946998560424788815) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb355 : Every [b1830] := block (decodeOpcodes 4 11) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb356 : Every [b1832] := block (decodeOpcodes 9 11279) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb357 : Every [b1835,b1836] := block (decodeOpcodes 2 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb358 : Every [b1838,b1839,b1840,b1841] := block (decodeOpcodes 27 1156588049) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb359 : Every [b1844,b1845,b1846,b1847] := block (decodeOpcodes 77 13795891772826181712985669192295066508549405031073530833) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb360 : Every [b1848,b1849,b1850] := block (decodeOpcodes 189 213474169061537001028000699078848989757406908399162862839588791941726659181984965134588346209807135503896528330642716164678492053700677210351978677569103909958259007075539) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1843 : Safe b1843 := split b1843 (join gb359 gb360) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb361 : Every [b1851,b1852,b1853,b1854,b1855] := block (decodeOpcodes 21 15974536) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1842 : Safe b1842 := split b1842 (join (singleton hb1843) gb361) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb362 : Every [b1856] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1837 : Safe b1837 := split b1837 (join gb358 (join (singleton hb1842) gb362)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb363 : Every [b1857] := block (decodeOpcodes 139 1276986911019229836279965107794036749070862995746287755643575581286904732365706439436160762118429372444905994951517608656070315039593683) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1834 : Safe b1834 := split b1834 (join gb357 (join (singleton hb1837) gb363)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb364 : Every [b1858,b1859] := block (decodeOpcodes 41 73521401939753870010954804168894347) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1833 : Safe b1833 := split b1833 (join (singleton hb1834) gb364) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb365 : Every [b1860] := block (decodeOpcodes 1 0) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb366 : Every [b1864,b1865,b1866,b1867] := block (decodeOpcodes 250 5554562346681382375926759839529269835382916028013549817998184320942770173622861408952610594390639673315287875914452109786776703214915049281674499089166473688063384156042234791720473126982162242666079457) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb367 : Every [b1868,b1869,b1870,b1871,b1872,b1873,b1874,b1875] := block (decodeOpcodes 175 841378300159789939185423393651559723524737369304217445800799940723377211737816742094207766880196734183267077308107834299746842073523962569) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1863 : Safe b1863 := split b1863 (join gb366 gb367) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb368 : Every [b1876,b1877,b1878,b1879,b1880,b1881,b1882,b1883,b1884,b1885] := block (decodeOpcodes 131 325604407596711844045245211205167582287111761803615542291915316115028730006984034666528181379630165607253) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb369 : Every [b1886,b1887,b1888] := block (decodeOpcodes 182 2909869320198518816323555066261796738415064068028424521537882004237166553027391738019170550683854107029144054389410904966562388301622322351476893349463) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1862 : Safe b1862 := split b1862 (join (singleton hb1863) (join gb368 gb369)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb370 : Every [b1889,b1890,b1891,b1892,b1893,b1894] := block (decodeOpcodes 107 2889395147315202504645073544683735151221717681181186743238944652704290857764577312970203967283234043638488) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1861 : Safe b1861 := split b1861 (join (singleton hb1862) gb370) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb371 : Every [b1895,b1896] := block (decodeOpcodes 228 441540529031039507847848544551119072686509080393452465632936221069021464773161808055799094671789284423495027662394096182745625788336419329443676109261144452811556019687236813) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1831 : Safe b1831 := split b1831 (join gb356 (join (singleton hb1833) (join gb365 (join (singleton hb1861) gb371)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb372 : Every [b1897,b1898,b1899,b1900,b1901,b1902] := block (decodeOpcodes 126 300463016133563625087267664151092823136792309068861179570516659858797838838684863453303654416969) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1829 : Safe b1829 := split b1829 (join gb355 (join (singleton hb1831) gb372)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gb373 : Every [b1903,b1904,b1905,b1906,b1907] := block (decodeOpcodes 32 381077532143407545550494) _ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb0 : Safe b0 := split b0 (join gb0 (join (singleton hb2) (join (singleton hb1255) (join gb302 (join (singleton hb1575) (join (singleton hb1712) (join (singleton hb1817) (join gb354 (join (singleton hb1829) gb373))))))))) (by decide +kernel)
theorem with281_initial_absent : ¬ Counterexample b0 := hb0

end FleetCertificate.ForestChunks

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  apply FleetInitialSupport.solution_of_root_exclusions
  · change ¬ FleetCertificate.Counterexample FleetCertificate.no383Initial
    exact FleetCertificate.ForestChunks.no383_initial_absent
  · change ¬ FleetCertificate.Counterexample FleetCertificate.with281Initial
    exact FleetCertificate.ForestChunks.with281_initial_absent
