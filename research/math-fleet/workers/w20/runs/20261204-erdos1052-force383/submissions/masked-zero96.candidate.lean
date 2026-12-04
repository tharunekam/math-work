import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-!
# The force383 reduction

After the forced primes are removed, a counterexample satisfies one of two
residual balances. A forest of prime successors bounds each Euler product.
Composite terminal costs use two prime factors. Pure terminal costs use a finite
Mersenne list and a convergent tail. A conservative floor, an additive estimate, or a rounded
product closes each leaf. Short lists of dyadic exponents omit only certified composites. Each branch checks the complete ordered list of
candidates admitted by the divisor and abundance bounds.

The reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2` was read at revision
`f9ea568c5c40573e7a550f4486500563deba3bc2`.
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

end FleetDivisorEnumeration

end

section

namespace FleetSuccessorCertificates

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


def chargeNum (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  (r + 1) * (parentFloor composite r + 1)

def chargeDen (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  r * (parentFloor composite r - 1)

def roundedCharge (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  ceilDiv (scale * chargeNum composite r) (chargeDen composite r)

def chargeCheck (composite : ℕ → Bool) (r C : ℕ) : Bool :=
  decide (1 < r ∧ 0 < chargeDen composite r ∧
    scale * chargeNum composite r ≤ C * chargeDen composite r)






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


def linearRounded (ps : List ℕ) (W : ℕ → ℕ) : ℕ :=
  ps.foldl (fun B q => ceilDiv (B * (scale + W q)) scale) scale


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



end FleetCertificate

end

section

namespace FleetCertificate




def boundedDivisorFit (U d : ℕ) : Bool := decide (d * 2 - 1 ≤ U)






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

namespace FleetCertificate

/-- Reuse the same cutoff recursively. A positive token contributes only suffix
    values d≤L/p; in particular, no new product p*d greater than L is formed.
    Keep the exclude branch before the include branch exactly as divisorList. -/
def truncatedDivisors (L : ℕ) : List ℕ → List ℕ
  | [] => if 1 ≤ L then [1] else []
  | p :: ps => forceChildTokens (truncatedDivisors L ps) (fun kept =>
      if p = 0 then kept ++ List.replicate (2 ^ ps.length) 0
      else if L < p ∧ 0 ∉ ps then kept
      else kept ++ ((kept.filter (fun d => decide (d ≤ L / p))).map (fun d => p * d)))

private theorem truncated_divisor_count (ps : List ℕ) : (divisorList ps).length = 2 ^ ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [divisorList, List.length_append, List.length_map, List.length_cons,
      ih, pow_succ, Nat.mul_two]

private theorem truncated_positive {ps : List ℕ} (nz : 0 ∉ ps) {d : ℕ}
    (member : d ∈ divisorList ps) : 0 < d := by
  induction ps generalizing d with
  | nil =>
    have e : d = 1 := by simpa [divisorList] using member
    omega
  | cons p ps ih =>
    have pp : 0 < p := Nat.pos_of_ne_zero (fun h => nz (by simp [h]))
    have tail : 0 ∉ ps := fun h => nz (List.mem_cons_of_mem p h)
    rcases List.mem_append.mp member with left | right
    · exact ih tail left
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp right
      exact Nat.mul_pos pp (ih tail hq)

private theorem truncated_tighter (xs : List ℕ) (L k : ℕ) (h : k ≤ L) :
    (xs.filter (fun d => decide (d ≤ L))).filter (fun d => decide (d ≤ k)) =
      xs.filter (fun d => decide (d ≤ k)) := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    by_cases small : d ≤ k
    · have big := small.trans h
      simp [small, big, ih]
    · by_cases big : d ≤ L <;> simp [small, big, ih]

private theorem truncated_map_positive (xs : List ℕ) (L p : ℕ) (pp : 0 < p) :
    (xs.map (fun d => p * d)).filter (fun d => decide (d ≤ L)) =
      (xs.filter (fun d => decide (d ≤ L / p))).map (fun d => p * d) := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have eq : d ≤ L / p ↔ p * d ≤ L := by
      simpa only [Nat.mul_comm] using (show d ≤ L / p ↔ d * p ≤ L from Nat.le_div_iff_mul_le pp)
    by_cases good : d ≤ L / p
    · have fit := eq.mp good
      simp [good, fit, ih]
    · have miss : ¬ p * d ≤ L := fun fit => good (eq.mpr fit)
      simp [good, miss, ih]

private theorem truncated_map_zero (xs : List ℕ) (L : ℕ) :
    (xs.map (fun d => 0 * d)).filter (fun d => decide (d ≤ L)) =
      List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons d ds ih => simp [ih, List.replicate_succ]

private theorem truncated_filter_empty (xs : List ℕ) (k : ℕ)
    (outside : ∀ d ∈ xs, k < d) : xs.filter (fun d => decide (d ≤ k)) = [] := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have hd := outside d List.mem_cons_self
    have rest := ih (fun q hq => outside q (List.mem_cons_of_mem d hq))
    simp [Nat.not_le_of_gt hd, rest]

/-- Exact ordered-list equality, not merely set equality. Zero, one and repeated
    input tokens are all allowed. -/
theorem truncatedDivisors_eq (L : ℕ) (ps : List ℕ) :
    truncatedDivisors L ps = (divisorList ps).filter (fun d => decide (d ≤ L)) := by
  induction ps with
  | nil => by_cases fit : 1 ≤ L <;> simp [truncatedDivisors, divisorList, fit]
  | cons p ps ih =>
    rw [truncatedDivisors, forceChildTokens_eq, ih, divisorList, List.filter_append]
    by_cases zero : p = 0
    · subst p
      simp only [if_pos rfl, truncated_map_zero, truncated_divisor_count, if_true]
    · have pp := Nat.pos_of_ne_zero zero
      rw [if_neg zero, truncated_map_positive _ _ _ pp]
      by_cases skip : L < p ∧ 0 ∉ ps
      · rw [if_pos skip]
        have div0 : L / p = 0 := Nat.div_eq_of_lt skip.1
        have empty := truncated_filter_empty (divisorList ps) (L / p) (by
          intro d hd
          rw [div0]
          exact truncated_positive skip.2 hd)
        simp only [empty, List.map_nil, List.append_nil]
      · rw [if_neg skip, truncated_tighter _ _ _ (Nat.div_le_self L p)]

theorem boundedDivisorFit_iff (U d : ℕ) :
    boundedDivisorFit U d = decide (d ≤ (U + 1) / 2) := by
  have eq : d * 2 - 1 ≤ U ↔ d ≤ (U + 1) / 2 := by omega
  simp only [boundedDivisorFit, eq]





end FleetCertificate

end

section

namespace FleetCertificate

/-- Zero denotes an impossible strict abundance comparison. Otherwise the
    returned positive threshold is the smallest admissible successor. -/
def abundanceFloor (T K : ℕ) : ℕ :=
  if T < K then T / (K - T) + 1 else 0

theorem abundanceFloor_iff (T K r : ℕ) :
    T * (r + 1) < K * r ↔ 0 < abundanceFloor T K ∧ abundanceFloor T K ≤ r := by
  by_cases hk : T < K
  · have gap : 0 < K - T := Nat.sub_pos_of_lt hk
    have sum : (K - T) * r + T * r = K * r := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hk.le]
    have left : T * (r + 1) = T * r + T := by rw [Nat.mul_add, Nat.mul_one]
    have div : T / (K - T) < r ↔ T < (K - T) * r := by
      simpa only [Nat.mul_comm] using (show T / (K - T) < r ↔ T < r * (K - T) from Nat.div_lt_iff_lt_mul gap)
    rw [abundanceFloor, if_pos hk]
    constructor
    · intro valid
      have paid : T < (K - T) * r := by omega
      exact ⟨Nat.zero_lt_succ _, Nat.succ_le_of_lt (div.mpr paid)⟩
    · rintro ⟨_, lower⟩
      have paid := div.mp (Nat.lt_of_succ_le lower)
      omega
  · have smallK : K ≤ T := Nat.le_of_not_gt hk
    have kr := Nat.mul_le_mul_right r smallK
    have tr : T * r ≤ T * (r + 1) := Nat.mul_le_mul_left T (Nat.le_succ r)
    have miss : ¬ T * (r + 1) < K * r := not_lt_of_ge (kr.trans tr)
    rw [abundanceFloor, if_neg hk]
    constructor
    · intro h
      exact False.elim (miss h)
    · rintro ⟨h, _⟩
      exact False.elim ((Nat.lt_irrefl 0) h)

theorem choice_abundance_lower_iff (s : State) (c : Choice) :
    2 ^ (s.exponent + c.dyadicExponent) * c.oddPart < 9 * s.budget * c.value ↔
      0 < abundanceFloor (2 ^ s.exponent) (9 * s.budget) ∧
        abundanceFloor (2 ^ s.exponent) (9 * s.budget) ≤ c.value := by
  rw [← abundanceFloor_iff]
  by_cases zero : c.oddPart = 0
  · simp [Choice.value, zero]
  · have product : 0 < c.oddPart * 2 ^ c.dyadicExponent :=
      Nat.mul_pos (Nat.pos_of_ne_zero zero) (pow_pos (by decide) _)
    have form : c.value + 1 = c.oddPart * 2 ^ c.dyadicExponent :=
      Nat.sub_add_cancel product
    rw [form, pow_add]
    simp only [mul_assoc, mul_comm, mul_left_comm]

/-- Test the inexpensive floor before querying the composite oracle. -/
def choiceActiveAt (composite : ℕ → Bool) (N U F : ℕ) (c : Choice) : Bool :=
  decide (0 < F ∧ F ≤ c.value ∧ N ≤ c.value ∧ c.value ≤ U) && !(composite c.value)

theorem choiceActiveAt_eq (composite : ℕ → Bool) (s : State) (c : Choice) :
    choiceActiveAt composite s.lower (cutoff s)
      (abundanceFloor (2 ^ s.exponent) (9 * s.budget)) c = choiceActive composite s c := by
  cases hc : composite c.value <;>
    simp [choiceActiveAt, choiceActive, hc, choice_abundance_lower_iff, and_assoc,
      and_left_comm, and_comm]



end FleetCertificate

end

section

namespace FleetCertificate



end FleetCertificate

end

section

namespace FleetCertificate



end FleetCertificate

end

section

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


end FleetCertificate

end

section

namespace FleetCertificate.SharedPrice

def cacheCoarseIncrement (bad : ℕ → Bool) (t : PriceTree) (N m q : ℕ) : ℕ :=
  let singleton := match query q N t with
    | some v => v - scale
    | none => ceilDiv (2 * scale) (dyadicFloor bad q N - 1)
  max singleton (ceilDiv scale (linearLower N m q - 1))

def cacheCoarseSumLeaf (bad : ℕ → Bool) (t : PriceTree) (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let U := (s.tokens.map (cacheCoarseIncrement bad t s.lower m)).sum
  let P := roundedPure bad s.lower
  let T := 2 ^ s.exponent
  let K := 9 * s.budget
  decide (U < scale ∧ K ≤ 2 * T ∧ (P + 1) * T < K * (scale - U))

end FleetCertificate.SharedPrice

end

section

namespace FleetCertificate.SharedPrice

theorem cacheCoarseChecks (bad : ℕ → Bool) (t : PriceTree) (valid : treeValid bad t = true)
    (s : State) (primes : ∀ q ∈ s.tokens, q.Prime) (large : 3 < s.lower) :
    linearChecks bad s (linearMinimum s.tokens)
      (cacheCoarseIncrement bad t s.lower (linearMinimum s.tokens)) = true := by
  let m := linearMinimum s.tokens
  let W := cacheCoarseIncrement bad t s.lower m
  apply linear_all_intro
  intro q hq
  let r := dyadicFloor bad q s.lower
  let L := linearLower s.lower m q
  have rlarge : 1 < r := dyadicFloor_one_lt_of_token bad q s.lower (primes q hq)
  have Lge : s.lower ≤ L := le_max_left _ _
  have Lden : 0 < L - 1 := by omega
  have halfWeight : ceilDiv scale (L - 1) ≤ W q := le_max_right _ _
  have half := (ceilDiv_cover scale (L - 1) Lden).trans
    (Nat.mul_le_mul_right (L - 1) halfWeight)
  have price : chargeCheck bad r (scale + W q) = true := by
    cases hit : query q s.lower t with
    | none =>
      have first : ceilDiv (2 * scale) (r - 1) ≤ W q := by
        change _ ≤ cacheCoarseIncrement bad t s.lower m q
        unfold cacheCoarseIncrement
        rw [hit]
        exact le_max_left _ _
      have den : 0 < r - 1 := by omega
      exact coarseSum_price bad r (W q) rlarge
        ((ceilDiv_cover (2 * scale) (r - 1) den).trans (Nat.mul_le_mul_right (r - 1) first))
    | some v =>
      have exactPrice : roundedCharge bad r = v := query_ok bad q s.lower v t valid hit
      have first : v - scale ≤ W q := by
        change _ ≤ cacheCoarseIncrement bad t s.lower m q
        unfold cacheCoarseIncrement
        rw [hit]
        exact le_max_left _ _
      exact roundedCharge_checked_of_le bad r (scale + W q) rlarge (by omega)
  have row : (decide (m ≤ q) && chargeCheck bad r (scale + W q) &&
      decide (scale ≤ W q * (L - 1))) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨decide_eq_true (linearMinimum_le s.tokens q hq), price⟩, decide_eq_true half⟩
  exact row

theorem cacheCoarseSumLeaf_sound (bad : ℕ → Bool)
    (sound : ∀ n, bad n = true → ¬ n.Prime) (small : smallPureCheck bad = true)
    (t : PriceTree) (valid : treeValid bad t = true) (s : State)
    (accepted : cacheCoarseSumLeaf bad t s = true) : ¬ Counterexample s := by
  rintro ⟨w⟩
  exact w.false_of_checked_sum bad sound small (linearMinimum s.tokens)
    (cacheCoarseIncrement bad t s.lower (linearMinimum s.tokens))
    (cacheCoarseChecks bad t valid s w.token_primes w.lower_large)
    (of_decide_eq_true accepted)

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


def hotHybridPureLeaf (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let U := (s.tokens.map (cacheCoarseIncrement isComposite hotTable s.lower m)).sum
  let P := ShortPureTable.concretePureTable s.lower
  let T := 2 ^ s.exponent
  let K := 9 * s.budget
  decide (U < scale ∧ K ≤ 2 * T ∧ (P + 1) * T < K * (scale - U))

theorem hotHybridPureLeaf_eq (s : State) :
    hotHybridPureLeaf s = cacheCoarseSumLeaf isComposite hotTable s := by
  simp only [hotHybridPureLeaf, cacheCoarseSumLeaf, ShortPureTable.roundedPure_eq_concretePureTable]

theorem hotHybridPureLeaf_sound (small : smallPureCheck isComposite = true) (s : State)
    (accepted : hotHybridPureLeaf s = true) : ¬ Counterexample s :=
  cacheCoarseSumLeaf_sound isComposite (@W20ShortFactorDispatch.isComposite_sound) small
    hotTable hotTable_valid s ((hotHybridPureLeaf_eq s).symm.trans accepted)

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

section

namespace FleetCertificate.PowerBands

structure Band where
  top : ℕ
  powers : List ℕ

/-- Every skipped exponent up to top has a proved compositeness witness. -/
def validBand (bad : ℕ → Bool) (d : ℕ) (b : Band) : Bool :=
  (List.range b.top).all (fun k => decide (k+1 ∈ b.powers) || bad (d * 2^(k+1)-1))

theorem power_mem (bad : ℕ → Bool) (sound : ∀ n, bad n = true → ¬ n.Prime)
    (d a : ℕ) (b : Band) (valid : validBand bad d b = true)
    (pos : 0 < a) (top : a ≤ b.top) (prime : (d*2^a-1).Prime) : a ∈ b.powers := by
  cases a with
  | zero => omega
  | succ k =>
    have hit := all_true_of_mem _ _ valid (List.mem_range.mpr (show k < b.top by omega))
    have h : decide (k+1 ∈ b.powers) = true ∨ bad (d*2^(k+1)-1) = true := by
      simpa only [Bool.or_eq_true] using hit
    exact h.elim of_decide_eq_true (fun x => False.elim (sound _ x prime))

inductive Table where
  | empty
  | node (d : ℕ) (b : Band) (l r : Table)

def valid (bad : ℕ → Bool) : Table → Bool
  | .empty => true
  | .node d b l r => validBand bad d b && valid bad l && valid bad r

def get (d : ℕ) : Table → Option Band
  | .empty => none
  | .node k b l r => if d < k then get d l else if k < d then get d r else some b

theorem get_valid (bad : ℕ → Bool) (d : ℕ) (tab : Table) (h : valid bad tab = true)
    (b : Band) (eq : get d tab = some b) : validBand bad d b = true := by
  induction tab with
  | empty => simp [get] at eq
  | node k c l r hl hr =>
    simp only [valid, Bool.and_eq_true] at h
    by_cases less : d < k
    · exact hl h.1.2 (by simpa only [get, if_pos less] using eq)
    · by_cases more : k < d
      · exact hr h.2 (by simpa only [get, if_neg less, if_pos more] using eq)
      · have same : d = k := by omega
        subst k
        have bc : c = b := Option.some.inj (by simpa only [get, if_neg less, if_neg more] using eq)
        simpa only [← bc] using h.1.1

def powersFor (tab : Table) (d N U : ℕ) : List Choice :=
  match get d tab with
  | none => choiceRange d N U exponentLimit 1
  | some b =>
    if U < d * 2^(b.top+1)-1 then
      (b.powers.filter (fun a => let r := d*2^a-1; decide (N ≤ r ∧ r ≤ U))).map (fun a => ⟨d,a⟩)
    else choiceRange d N U exponentLimit 1

theorem powersFor_complete (bad : ℕ → Bool) (sound : ∀ n, bad n = true → ¬ n.Prime)
    (t : Table) (h : valid bad t = true) (d a N U : ℕ)
    (pos : 0 < a) (bound : a ≤ exponentLimit) (lo : N ≤ d * 2^a - 1)
    (hi : d * 2^a - 1 ≤ U) (pp : (d * 2^a - 1).Prime) :
    (⟨d,a⟩ : Choice) ∈ powersFor t d N U := by
  have ordinary := choiceRange_complete d N U exponentLimit 1 a (by omega) (by omega) lo hi
  cases eq : get d t with
  | none => simpa only [powersFor, eq] using ordinary
  | some b =>
    by_cases use : U < d * 2^(b.top+1)-1
    · have fits : a ≤ b.top := by
        by_contra! contrary
        have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show b.top+1 ≤ a by omega)
        have cross := Nat.sub_le_sub_right (Nat.mul_le_mul_left d p) 1
        omega
      have inband := power_mem bad sound d a b (get_valid bad d t h b eq) pos fits pp
      simp only [powersFor, eq, if_pos use, List.mem_map, List.mem_filter]
      exact ⟨a, ⟨inband, decide_eq_true ⟨lo, hi⟩⟩, rfl⟩
    · simpa only [powersFor, eq, if_neg use] using ordinary

def divisorPowers (t : Table) (s : State) : List Choice :=
  let U := cutoff s
  ((divisorList s.tokens).filter (boundedDivisorFit U)).eraseDups.flatMap (fun d =>
    powersFor t d s.lower U)

theorem divisorPowers_complete (bad : ℕ → Bool) (sound : ∀ n, bad n = true → ¬ n.Prime)
    (t : Table) (valid : PowerBands.valid bad t = true) (s : State) (d a : ℕ)
    (member : d ∈ divisorList s.tokens) (pos : 0 < a) (bound : a ≤ exponentLimit)
    (lo : s.lower ≤ d * 2^a - 1) (hi : d * 2^a - 1 ≤ cutoff s)
    (pp : (d * 2^a - 1).Prime) : (⟨d,a⟩ : Choice) ∈ divisorPowers t s := by
  have pow : 2^1 ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by decide) (by omega)
  have fit : boundedDivisorFit (cutoff s) d = true := by
    apply decide_eq_true
    change d * 2^1 - 1 ≤ cutoff s
    exact (Nat.sub_le_sub_right (Nat.mul_le_mul_left d pow) 1).trans hi
  apply List.mem_flatMap.mpr
  refine ⟨d, ?_, powersFor_complete bad sound t valid d a s.lower (cutoff s) pos bound lo hi pp⟩
  have inList : d ∈ (divisorList s.tokens).filter (boundedDivisorFit (cutoff s)) := List.mem_filter.mpr ⟨member,fit⟩
  simpa using inList

end FleetCertificate.PowerBands

end

section

namespace FleetCertificate

def coveredChildren (composite : ℕ → Bool) (gen : State → List Choice) (s : State) :
    Option (List State) :=
  if stepGate s then collectValidChildren (choiceActive composite s) (choiceValid s)
    (fun c => c.child s) (gen s) else none

private theorem coveredChildren_checked (composite : ℕ → Bool) (gen : State → List Choice)
    (s : State) (cs : List State) (h : coveredChildren composite gen s = some cs) :
    stepGate s = true ∧
    (gen s).all (fun c => if choiceActive composite s c then choiceValid s c else true) = true ∧
    ((gen s).filter (choiceActive composite s)).map (fun c => c.child s) = cs := by
  unfold coveredChildren at h
  cases gate : stepGate s with
  | false => simp [gate] at h
  | true =>
    simp only [gate, if_true, collectValidChildren_eq] at h
    split at h
    next ok => exact ⟨rfl,ok,Option.some.inj h⟩
    next => contradiction

theorem coveredChildren_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (gen : State → List Choice)
    (covers : ∀ s d a, d ∈ divisorList s.tokens → 0 < a → a ≤ exponentLimit →
      s.lower ≤ d * 2^a - 1 → d * 2^a - 1 ≤ cutoff s → (d * 2^a - 1).Prime →
      (⟨d,a⟩ : Choice) ∈ gen s) (s : State) (cs : List State)
    (accepted : coveredChildren composite gen s = some cs) (counterexample : Counterexample s) :
    ∃ t ∈ cs, Counterexample t := by
  obtain ⟨w⟩ := counterexample
  have parts := coveredChildren_checked composite gen s cs accepted
  have gate := parts.1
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
  have raw : c ∈ gen s := covers s d a enumerated apos (by omega)
      (by simpa only [← value, c, Choice.value] using (w.support_primes r member).2)
      (by simpa only [← value, c, Choice.value] using upper)
      (by simpa only [← value, c, Choice.value] using (w.support_primes r member).1)
  have live : composite r = false := composite_false_of_prime composite sound r
    (w.support_primes r member).1
  have abundant := w.choice_abundance r a d member dpos form
  have active : choiceActive composite s c = true := by
    apply decide_eq_true
    rw [value]
    exact ⟨(w.support_primes r member).2, upper, live, abundant⟩
  have row := all_true_of_mem _ _ parts.2.1 raw
  have good : choiceValid s c = true := by simpa only [active, if_true] using row
  have valid := choice_valid_facts s c good
  have next := w.erase r a d (c.rest s) member small form dpos valid.2.2.1.symm
    valid.2.2.2.2 valid.2.2.2.1
    (fun q hq => by
      obtain ⟨ne, hq⟩ := Finset.mem_erase.mp hq
      have lower := minimum q hq
      omega)
  have belongs : c.child s ∈ cs := by
    rw [← parts.2.2]
    exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨raw, active⟩, rfl⟩
  refine ⟨c.child s, belongs, ?_⟩
  have same : c.child s = ⟨r :: c.rest s, s.exponent + a, r + 1⟩ := by
    simp only [Choice.child, value, c]
  rw [same]
  exact ⟨next⟩

end FleetCertificate

end

section

namespace FleetCertificate.PowerBands
open W20ShortFactorDispatch
def popularBands : Table := (.node 262111 ⟨28,[1,21]⟩ (.node 8191 ⟨28,[1,5,7]⟩ (.node 1151 ⟨29,[2,10]⟩ (.node 751 ⟨24,[3,13,21]⟩ (.node 127 ⟨41,[1,25]⟩ (.node 3 ⟨43,[1,2,3,4,6,7,11,18,34,38,43]⟩ (.node 1 ⟨48,[1,2,3,5,7,13,17,19,31]⟩ .empty .empty) (.node 9 ⟨35,[1,3,4,7,13,15,21]⟩ .empty .empty)) (.node 381 ⟨33,[1,2,7,9,11,17,21,27]⟩ (.node 281 ⟨38,[2,38]⟩ .empty .empty) .empty)) (.node 991 ⟨32,[3,11]⟩ (.node 843 ⟨35,[2,4,6,7,10,20,24,28]⟩ (.node 761 ⟨36,[22,30]⟩ .empty .empty) .empty) (.node 1143 ⟨21,[4,12,19]⟩ (.node 1123 ⟨28,[7,19]⟩ .empty .empty) .empty))) (.node 6007 ⟨24,[13]⟩ (.node 3369 ⟨22,[1,3,9,13,15]⟩ (.node 2251 ⟨23,[5]⟩ (.node 1523 ⟨25,[2,14,24]⟩ .empty .empty) (.node 2283 ⟨24,[4,7,8,22]⟩ .empty .empty)) (.node 4603 ⟨26,[]⟩ (.node 3967 ⟨32,[1,5,9,17]⟩ .empty .empty) .empty)) (.node 6737 ⟨22,[2,4]⟩ (.node 6143 ⟨25,[2,8,12,14]⟩ (.node 6091 ⟨30,[5,11,19,23,29]⟩ .empty .empty) .empty) (.node 7933 ⟨31,[3,7]⟩ (.node 7927 ⟨28,[21,25]⟩ .empty .empty) .empty)))) (.node 53951 ⟨29,[10]⟩ (.node 24573 ⟨24,[3,16,24]⟩ (.node 23781 ⟨24,[6]⟩ (.node 16381 ⟨29,[11]⟩ (.node 11901 ⟨23,[1,11,23]⟩ .empty .empty) (.node 18429 ⟨19,[1,7,19]⟩ .empty .empty)) (.node 24571 ⟨31,[5,23]⟩ (.node 23799 ⟨23,[3,5,13]⟩ .empty .empty) .empty)) (.node 36857 ⟨24,[4,10,12,18]⟩ (.node 35687 ⟨23,[4]⟩ (.node 26947 ⟨32,[9,21]⟩ .empty .empty) .empty) (.node 49143 ⟨23,[3,23]⟩ (.node 48767 ⟨27,[6,26]⟩ .empty .empty) .empty))) (.node 142621 ⟨19,[3]⟩ (.node 73713 ⟨25,[6,7,11,12,15,22]⟩ (.node 63487 ⟨21,[]⟩ (.node 63463 ⟨24,[]⟩ .empty .empty) .empty) (.node 131071 ⟨30,[5,9,19,23]⟩ (.node 126943 ⟨31,[7,11,15]⟩ .empty .empty) .empty)) (.node 194911 ⟨15,[7]⟩ (.node 146301 ⟨21,[1,5,11,19]⟩ (.node 143743 ⟨29,[3,27]⟩ .empty .empty) .empty) (.node 196583 ⟨23,[4,12]⟩ (.node 195071 ⟨19,[6]⟩ .empty .empty) .empty))))) (.node 2080387 ⟨14,[5,13]⟩ (.node 1007491 ⟨21,[7,21]⟩ (.node 589711 ⟨20,[1,9]⟩ (.node 503809 ⟨19,[5]⟩ (.node 393213 ⟨25,[10,18,19]⟩ (.node 380829 ⟨19,[7]⟩ .empty .empty) (.node 431229 ⟨18,[4,11,16]⟩ .empty .empty)) (.node 524287 ⟨26,[1,5]⟩ (.node 524221 ⟨27,[19,27]⟩ .empty .empty) .empty)) (.node 786333 ⟨18,[7,15]⟩ (.node 786271 ⟨22,[11,17]⟩ (.node 780287 ⟨17,[8]⟩ .empty .empty) .empty) (.node 1006729 ⟨17,[1,7,9,17]⟩ (.node 786431 ⟨25,[]⟩ .empty .empty) .empty))) (.node 1149943 ⟨18,[3,15]⟩ (.node 1048447 ⟨26,[1,13,17]⟩ (.node 1040257 ⟨18,[17]⟩ (.node 1015423 ⟨18,[3]⟩ .empty .empty) .empty) (.node 1140967 ⟨17,[9]⟩ (.node 1048573 ⟨25,[11,23]⟩ .empty .empty) .empty)) (.node 1572663 ⟨19,[]⟩ (.node 1572607 ⟨21,[13]⟩ (.node 1179421 ⟨17,[1,5]⟩ .empty .empty) .empty) (.node 2031103 ⟨21,[3]⟩ (.node 1572861 ⟨21,[1,9,11,19]⟩ .empty .empty) .empty)))) (.node 16248703 ⟨17,[7]⟩ (.node 3449829 ⟨15,[1,8]⟩ (.node 3145341 ⟨22,[1,7,18,21]⟩ (.node 2358841 ⟨22,[3,15]⟩ (.node 2096893 ⟨23,[]⟩ .empty .empty) (.node 3121087 ⟨24,[]⟩ .empty .empty)) (.node 3145721 ⟨18,[6]⟩ (.node 3145719 ⟨22,[1,11,13]⟩ .empty .empty) .empty)) (.node 8123383 ⟨21,[]⟩ (.node 6904451 ⟨22,[22]⟩ (.node 4194271 ⟨25,[3,15]⟩ .empty .empty) .empty) (.node 12582813 ⟨14,[7,8]⟩ (.node 9199543 ⟨21,[]⟩ .empty .empty) .empty))) (.node 33554167 ⟨21,[5]⟩ (.node 16777183 ⟨22,[]⟩ (.node 16646017 ⟨15,[1,9]⟩ (.node 16248823 ⟨19,[]⟩ .empty .empty) .empty) (.node 33548287 ⟨21,[]⟩ (.node 25161727 ⟨15,[]⟩ .empty .empty) .empty)) (.node 536866807 ⟨17,[17]⟩ (.node 67108351 ⟨18,[3,15]⟩ (.node 66584449 ⟨12,[]⟩ .empty .empty) .empty) (.node 2147483647 ⟨17,[]⟩ (.node 2147477503 ⟨16,[15]⟩ .empty .empty) .empty))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem popularBands_valid : valid isComposite popularBands = true := by decide +kernel
theorem fastChildren_sound (s : State) (cs : List State)
    (ok : coveredChildren isComposite (divisorPowers popularBands) s = some cs) (h : Counterexample s) :
    ∃ t ∈ cs, Counterexample t :=
  coveredChildren_sound isComposite (@W20ShortFactorDispatch.isComposite_sound) _
    (divisorPowers_complete isComposite (@W20ShortFactorDispatch.isComposite_sound) popularBands popularBands_valid) s cs ok h
end FleetCertificate.PowerBands

end

section

namespace FleetCertificate.PowerBands
open W20ShortFactorDispatch
def maskedChildren (s : State) : Option (List State) :=
  forceChildNat (cutoff s) (fun U =>
    if decide (s.needDen < s.needNum ∧ U+1 < 2^exponentLimit ∧ U < huge ∧ 3 < s.lower) then
      forceChildNat (abundanceFloor (2^s.exponent) (9*s.budget)) (fun F =>
        collectValidChildren (choiceActiveAt isComposite s.lower U F) (choiceValid s)
          (fun c => c.child s) ((truncatedDivisors ((U+1)/2) s.tokens).eraseDups.flatMap
            (fun d => powersFor popularBands d s.lower U)))
    else none)

theorem maskedChildren_sound (s : State) (cs : List State)
    (ok : maskedChildren s = some cs) (bad : Counterexample s) : ∃ t ∈ cs, Counterexample t := by
  have pred : choiceActiveAt isComposite s.lower (cutoff s)
      (abundanceFloor (2^s.exponent) (9*s.budget)) = choiceActive isComposite s :=
    funext (choiceActiveAt_eq isComposite s)
  have fit : boundedDivisorFit (cutoff s) = fun d => decide (d ≤ (cutoff s+1)/2) :=
    funext (boundedDivisorFit_iff (cutoff s))
  apply fastChildren_sound s cs _ bad
  simpa only [maskedChildren, coveredChildren, forceChildNat_eq, pred, truncatedDivisors_eq,
    divisorPowers, fit, stepGate] using ok

end FleetCertificate.PowerBands

end

section

namespace FleetCertificate.SharedPrice

private theorem zeroScan_stop_or_exhaust (p : ℕ → Bool) (fuel start : ℕ) :
    p (scan p fuel start) = false ∨ scan p fuel start = start + fuel := by
  induction fuel generalizing start with
  | zero => exact Or.inr rfl
  | succ fuel ih =>
    cases h : p start with
    | false => simp [scan, h]
    | true =>
      have e : scan p (fuel + 1) start = scan p fuel (start + 1) := by simp [scan, h]
      rcases ih (start + 1) with stop | exhausted
      · exact Or.inl (by rw [e]; exact stop)
      · exact Or.inr (by omega)

def zeroScanFloor (q N : ℕ) : ℕ := max (min N (2 ^ 100)) (2 * q - 1)

theorem zeroScanFloor_le (bad : ℕ → Bool) (q N : ℕ) (positive : 0 < q) :
    zeroScanFloor q N ≤ dyadicFloor bad q N := by
  let e := fun a : ℕ => decide (q * 2 ^ a - 1 < N) ||
    (decide (q * 2 ^ a - 1 < scanLimit) && bad (q * 2 ^ a - 1))
  let i := scan e 100 1
  have start : 1 ≤ i := scan_ge e 100 1
  have base := Nat.sub_le_sub_right (Nat.mul_le_mul_left q
    (Nat.pow_le_pow_right (by decide : 0 < 2) start)) 1
  have first : 2 * q - 1 ≤ q * 2 ^ i - 1 := by
    simpa only [pow_one, Nat.mul_comm 2 q] using base
  have lower : min N (2 ^ 100) ≤ q * 2 ^ i - 1 := by
    rcases zeroScan_stop_or_exhaust e 100 1 with stop | exhaust
    · have stopped : e i = false := stop
      apply (min_le_left N (2 ^ 100)).trans
      by_contra! small
      have excluded : e i = true := by simp [e, small]
      have impossible : true = false := excluded.symm.trans stopped
      cases impossible
    · have full : i = 101 := exhaust
      rw [full]
      have bound := Nat.mul_le_mul_right (2 ^ 101) (show 1 ≤ q from positive)
      have one : (2 : ℕ)^101 ≤ q * 2^101 := by simpa only [one_mul] using bound
      exact (min_le_right N (2^100)).trans <|
        (by decide : (2:ℕ)^100 ≤ 2^101-1).trans (Nat.sub_le_sub_right one 1)
  exact max_le lower first

def zeroScanIncrement (t : PriceTree) (N m q : ℕ) : ℕ :=
  let singleton := match query q N t with
    | some v => v - scale
    | none => ceilDiv (2 * scale) (zeroScanFloor q N - 1)
  max singleton (ceilDiv scale (linearLower N m q - 1))

def zeroScanLeaf (bad : ℕ → Bool) (t : PriceTree) (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let U := (s.tokens.map (zeroScanIncrement t s.lower m)).sum
  let P := roundedPure bad s.lower
  let T := 2 ^ s.exponent
  let K := 9 * s.budget
  decide (U < scale ∧ K ≤ 2 * T ∧ (P + 1) * T < K * (scale - U))

theorem zeroScanChecks (bad : ℕ → Bool) (t : PriceTree) (valid : treeValid bad t = true)
    (s : State) (primes : ∀ q ∈ s.tokens, q.Prime) (large : 3 < s.lower) :
    linearChecks bad s (linearMinimum s.tokens)
      (zeroScanIncrement t s.lower (linearMinimum s.tokens)) = true := by
  let m := linearMinimum s.tokens
  let W := zeroScanIncrement t s.lower m
  apply linear_all_intro
  intro q hq
  let r := dyadicFloor bad q s.lower
  let z := zeroScanFloor q s.lower
  let L := linearLower s.lower m q
  have qtwo := (primes q hq).two_le
  have rlarge : 1 < r := dyadicFloor_one_lt_of_token bad q s.lower (primes q hq)
  have zsmall : z ≤ r := zeroScanFloor_le bad q s.lower (primes q hq).pos
  have zbase : 2 * q - 1 ≤ z := le_max_right _ _
  have zden : 0 < z - 1 := by omega
  have Lge : s.lower ≤ L := le_max_left _ _
  have Lden : 0 < L - 1 := by omega
  have halfWeight : ceilDiv scale (L - 1) ≤ W q := le_max_right _ _
  have half := (ceilDiv_cover scale (L - 1) Lden).trans
    (Nat.mul_le_mul_right (L - 1) halfWeight)
  have price : chargeCheck bad r (scale + W q) = true := by
    cases hit : query q s.lower t with
    | none =>
      have first : ceilDiv (2 * scale) (z - 1) ≤ W q := by
        change _ ≤ zeroScanIncrement t s.lower m q
        unfold zeroScanIncrement
        rw [hit]
        exact le_max_left _ _
      exact coarseSum_price bad r (W q) rlarge
        ((ceilDiv_cover (2 * scale) (z - 1) zden).trans
          (Nat.mul_le_mul first (Nat.sub_le_sub_right zsmall 1)))
    | some v =>
      have exactPrice : roundedCharge bad r = v := query_ok bad q s.lower v t valid hit
      have first : v - scale ≤ W q := by
        change _ ≤ zeroScanIncrement t s.lower m q
        unfold zeroScanIncrement
        rw [hit]
        exact le_max_left _ _
      exact roundedCharge_checked_of_le bad r (scale + W q) rlarge (by omega)
  have row : (decide (m ≤ q) && chargeCheck bad r (scale + W q) &&
      decide (scale ≤ W q * (L - 1))) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨decide_eq_true (linearMinimum_le s.tokens q hq), price⟩, decide_eq_true half⟩
  exact row

theorem zeroScanLeaf_sound (bad : ℕ → Bool)
    (sound : ∀ n, bad n = true → ¬ n.Prime) (small : smallPureCheck bad = true)
    (t : PriceTree) (valid : treeValid bad t = true) (s : State)
    (accepted : zeroScanLeaf bad t s = true) : ¬ Counterexample s := by
  rintro ⟨w⟩
  exact w.false_of_checked_sum bad sound small (linearMinimum s.tokens)
    (zeroScanIncrement t s.lower (linearMinimum s.tokens))
    (zeroScanChecks bad t valid s w.token_primes w.lower_large)
    (of_decide_eq_true accepted)

end FleetCertificate.SharedPrice

end

section

namespace FleetCertificate.SharedPrice
open W20ShortFactorDispatch

def hotZeroScanPureLeaf (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let U := (s.tokens.map (zeroScanIncrement hotTable s.lower m)).sum
  let P := ShortPureTable.concretePureTable s.lower
  let T := 2 ^ s.exponent
  let K := 9 * s.budget
  decide (U < scale ∧ K ≤ 2 * T ∧ (P + 1) * T < K * (scale - U))

theorem hotZeroScanPureLeaf_sound (small : smallPureCheck isComposite = true)
    (s : State) (accepted : hotZeroScanPureLeaf s = true) : ¬ Counterexample s := by
  apply zeroScanLeaf_sound isComposite (@W20ShortFactorDispatch.isComposite_sound)
    small hotTable hotTable_valid s
  simpa only [hotZeroScanPureLeaf, zeroScanLeaf,
    ShortPureTable.roundedPure_eq_concretePureTable] using accepted

def hotAdaptivePureLeaf (s : State) : Bool := hotHybridPureLeaf s || hotPureLeaf s

theorem hotAdaptivePureLeaf_sound (small : smallPureCheck isComposite = true)
    (s : State) (accepted : hotAdaptivePureLeaf s = true) : ¬ Counterexample s := by
  have either : hotHybridPureLeaf s = true ∨ hotPureLeaf s = true := by
    simpa only [hotAdaptivePureLeaf, Bool.or_eq_true] using accepted
  exact either.elim (hotHybridPureLeaf_sound small s) (hotPureLeaf_sound small s)

end FleetCertificate.SharedPrice

end

namespace FleetCertificate.ForestChunks
open W20ShortFactorDispatch
private def Safe (s : State) : Prop := ¬ Counterexample s
private def Every (xs : List State) : Prop := ∀ s ∈ xs, Safe s
private theorem sg {s : State} (h : Safe s) : Every [s] := by
  intro t ht
  rcases List.mem_singleton.mp ht with rfl
  exact h
private theorem jn {xs ys : List State} (a : Every xs) (b : Every ys) :
    Every (xs ++ ys) := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact a s h
  · exact b s h
private def B := eagerChildrenWith PowerBands.maskedChildren
private def L0 := SharedPrice.hotZeroScanPureLeaf
private def L1 := SharedPrice.hotAdaptivePureLeaf
private theorem B_sound (s : State) (cs : List State)
    (accepted : B s = some cs) (bad : Counterexample s) : ∃ t ∈ cs, Counterexample t := by
  have h : PowerBands.maskedChildren s = some cs :=
    (eagerChildrenWith_eq PowerBands.maskedChildren s).symm.trans accepted
  exact PowerBands.maskedChildren_sound s cs h bad

private theorem sm : smallPureCheck isComposite = true := by decide +kernel
private theorem block (ops : List ℕ) (xs : List State)
    (h : checkPlan L0 L1 B ops xs = true) : Every xs :=
  checkPlan_sound Counterexample L0 L1 B
    (SharedPrice.hotZeroScanPureLeaf_sound sm)
    (SharedPrice.hotAdaptivePureLeaf_sound sm)
    B_sound ops xs h
private theorem split (s : State) {xs : List State} (h : Every xs)
    (v : B s = some xs) : Safe s := by
  intro bad
  obtain ⟨t, ht, next⟩ := B_sound s xs v bad
  exact h t ht next








/-- Low-bit prefix code. Zero: one bit; one: two bits. A branch with
    opcode 2 through 8 uses five bits. Other opcodes carry five literal bits
    after the all-ones escape. The count retains trailing zero opcodes. -/
private def decodeOpcodes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x =>
    if x % 2 = 0 then 0 :: decodeOpcodes n (x / 2)
    else if x % 4 = 1 then 1 :: decodeOpcodes n (x / 4)
    else if x % 32 = 31 then (x / 32 % 32) :: decodeOpcodes n (x / 1024)
    else (2 + x / 4 % 8) :: decodeOpcodes n (x / 32)

/-- Compact notation for a proposed child state. Each split checks the whole
    ordered list of children against the actual state transition. -/
private def child (s : State) (r a : ℕ) : State :=
  ⟨r :: removeCost ((r+1) / 2^a) s.tokens, s.exponent+a, r+1⟩


/-- The low six bits record the dyadic exponent. The remaining bits record the
    candidate prime. A split accepts this proposed vector only when the actual
    child function returns precisely these states in this order. -/
private def cv (s : State) (entries : List ℕ) : List State :=
  entries.map (fun x => child s (x/64) (x%64))

private def ss (xs : List State) (offset count : ℕ) : List State :=
  (xs.drop offset).take count

/-- Each slice supplies its own kernel decision at the concrete application.
    Taking the slice from a named child vector avoids recomputing successors. -/
private theorem vg (xs : List State) (offset count size data : ℕ)
    (checked : checkPlan L0 L1 B (decodeOpcodes size data) (ss xs offset count) = true :=
      by decide +kernel) : Every (ss xs offset count) :=
  block _ _ checked

private theorem vs (s : State) {xs : List State} (covered : Every xs)
    (checked : B s = some xs := by decide +kernel) : Safe s :=
  split s covered checked

private def a0 : State := no383Initial
private def ca0 := cv a0 [48068,63429,48705,97474,36034,47555,95172,73671,35649,27588,55237,214210,41411,165829]
private def a1 := child a0 751 4
private def ca1 := cv a1 [63429,253895,48705,97474,95172,73671,285636,55237,214210,165829]
private def a63 := child a1 761 1
private def ca63 := cv a63 [63429,253895,393163,95172,73671,285636,55237,214210,384451]
private def a64 := child a63 991 5
private def ca64 := cv a64 [524237,393163,73671,442312,384451,576706,507331]
private def a67 := child a64 1151 7
private def ca67 := cv a67 [524237,393163,384451,576706,507331,294594]
private def a84 := child a67 6007 3
private def ca84 := cv a84 [524237,393163,2337732,507331]
private def a89 := child a84 6143 11
private def ca89 := cv a89 [524237,507331,1572546]
private def a90 := child a89 8191 13
private def ca90 := cv a90 [8388561,1572546,16775109]
private def a92 := child a90 24571 2
private def ca92 := cv a92 [8388561,33554387,75431882,112116545,16775109,67100615,50321349]
private def a93 := child a92 131071 17
private def ca93 := cv a93 [129892299,75431882,112116545,292004034,67100615,268433349]
private def a118 := child a93 1048447 7
private def ca118 := cv a118 [1793865669,292004034,3149397965,1170259650,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha118 : Safe a118 := vs a118 (jn (vg ca118 0 4 13 9900014054) (vg ca118 4 1 88 4482209293521070476689229425442407242116267181847595189098953865308324500974281071967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha93 : Safe a93 := vs a93 (jn (vg ca93 0 4 24 8139576306286904267) (jn (sg ha118) (vg ca93 5 1 1 1)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha92 : Safe a92 := vs a92 (jn (sg ha93) (vg ca92 1 6 85 111781401268216783605513482747351730818019782570954388024859))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha90 : Safe a90 := vs a90 (jn (vg ca90 0 1 1 0) (jn (sg ha92) (vg ca90 2 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha89 : Safe a89 := vs a89 (jn (sg ha90) (vg ca89 1 2 21 586681891462347))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha84 : Safe a84 := vs a84 (jn (vg ca84 0 1 4 459) (jn (sg ha89) (vg ca84 2 2 22 283993951933654)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha67 : Safe a67 := vs a67 (jn (vg ca67 0 2 16 744059815727) (jn (sg ha84) (vg ca67 3 3 84 52937726291054973766541406757536508143589575123093294996742327262)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha64 : Safe a64 := vs a64 (jn (vg ca64 0 2 2 2) (jn (sg ha67) (vg ca64 3 4 8 166)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha63 : Safe a63 := vs a63 (jn (sg ha64) (jn (vg ca63 1 5 29 83324938878580857) (vg ca63 6 3 88 7034215083425751477753190198557992429771244255878994916540581575891)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1 : Safe a1 := vs a1 (jn (vg ca1 0 2 61 398402312613959745144338267162063731598551) (jn (sg ha63) (vg ca1 3 7 35 743882915732470058543)))
private def a614 := child a0 563 2
private def ca614 := cv a614 [63429,253895,48705,97474,47555,95172,73671,285636,55237,214210,144066]
private def a615 := child a614 991 5
private def ca615 := cv a615 [393163,97474,73671,442312,438849,144066]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha615 : Safe a615 := vs a615 (jn (vg ca615 0 2 15 1163810606) (vg ca615 2 4 90 5094549474451861936979364068567558018790859118226508424987496838541568319))
private def a722 := child a614 761 1
private def ca722 := cv a722 [63429,253895,393163,95172,73671,285636,144066]
private def a723 := child a722 991 5
private def ca723 := cv a723 [524237,393163,73671,144066,576452,648513,876609,507331]
private def a744 := child a723 2251 2
private def ca744 := cv a744 [524237,393163,876609,507331,1141569,1728706]
private def a754 := child a744 6143 11
private def ca754 := cv a754 [524237,2337732,507331,1728706,1572546,2358849]
private def a775 := child a754 7927 3
private def ca775 := cv a775 [524237,2337732,4609989,1728706,1572546,2358849]
private def a776 := child a775 8191 13
private def ca776 := cv a776 [8388561,2337732,4609989,1728706,1572546,2358849,1048385,12581315]
private def a795 := child a776 24571 2
private def ca795 := cv a795 [8388561,33554387,2337732,18702279,4609989,16775109,12581315]
private def a817 := child a795 72031 5
private def ca817 := cv a817 [8388561,33554387,50331602,18702279,37404616,16775109,12581315,50321349,9219905]
private def a818 := child a817 131071 17
private def ca818 := cv a818 [33554387,50331602,18702279,37404616,97406918,16775109,67100615,12581315,50321349,9219905]
private def a896 := child a818 262111 5
private def ca896 := cv a896 [33554387,50331602,18702279,37404616,97406918,50321349,268433349,33550145]
private def a897 := child a896 524287 19
private def ca897 := cv a897 [50331602,37404616,97406918,50321349,301928390,268433349,67108673,201326145]
private def a909 := child a897 786271 5
private def ca909 := cv a909 [97406918,268433349,67108673,1073739717,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha909 : Safe a909 := vs a909 (jn (vg ca909 0 4 95 582271478422600385610823940883706797996970678819387215549298108721345689346063859) (vg ca909 4 1 2 7))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha897 : Safe a897 := vs a897 (jn (vg ca897 0 3 11 156791503) (jn (sg ha909) (vg ca897 4 4 18 503511004)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha896 : Safe a896 := vs a896 (jn (sg ha897) (vg ca896 1 7 77 40240612069814817642480465141272953507545976427020043871037978958))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha818 : Safe a818 := vs a818 (jn (vg ca818 0 5 77 1750036147823946777007126723739670878377537172712290623) (jn (sg ha896) (jn (vg ca818 6 3 21 132521957092582) (vg ca818 9 1 89 4535413686087544779930838236642396195368506183661775278712675735021737792224763))))
private def a1243 := child a817 144061 1
private def ca1243 := cv a1243 [33554387,50331602,18702279,37404616,97406918,16775109,67100615,12581315,50321349]
private def a1287 := child a1243 262111 5
private def ca1287 := cv a1287 [33554387,50331602,18702279,37404616,97406918,50321349,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1287 : Safe a1287 := vs a1287 (jn (vg ca1287 0 6 34 3649067969744335481156509023) (vg ca1287 6 1 69 13592228533836437610039459413202641189202249415241563455))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1243 : Safe a1243 := vs a1243 (jn (vg ca1243 0 5 43 13519343506130423703501987069115) (jn (sg ha1287) (vg ca1243 6 3 13 5003241020382)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha817 : Safe a817 := vs a817 (jn (sg ha818) (jn (vg ca817 1 7 31 1127974226112432) (sg ha1243)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha795 : Safe a795 := vs a795 (jn (vg ca795 0 4 21 14632685584703) (jn (sg ha817) (vg ca795 5 2 2 1)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha776 : Safe a776 := vs a776 (jn (vg ca776 0 4 18 71031363486) (jn (sg ha795) (vg ca776 5 3 75 6528308057583088017762774096614461168597997622444863664987087)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha775 : Safe a775 := vs a775 (jn (sg ha776) (vg ca775 1 5 8 120))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha754 : Safe a754 := vs a754 (jn (vg ca754 0 2 20 11377970971) (jn (sg ha775) (vg ca754 3 3 3 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha744 : Safe a744 := vs a744 (jn (vg ca744 0 1 9 15447) (jn (sg ha754) (vg ca744 2 4 16 19502310)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha723 : Safe a723 := vs a723 (jn (vg ca723 0 3 20 31923348314045) (jn (sg ha744) (vg ca723 4 4 12 13208)))
private def a1529 := child a722 1151 7
private def ca1529 := cv a1529 [524237,253895,144066,576452,294594]
private def a1541 := child a1529 2251 2
private def ca1541 := cv a1541 [524237,253895,294594]
private def a1543 := child a1541 3967 7
private def ca1543 := cv a1543 [524237,294594,507713]
private def a1545 := child a1543 4603 2
private def ca1545 := cv a1545 [524237,4609989,507713]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1545 : Safe a1545 := vs a1545 (jn (vg ca1545 0 2 88 364780889369608527637896761973882692793571311464407005694999949041878343123) (vg ca1545 2 1 31 8891447353573524124949455))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1543 : Safe a1543 := vs a1543 (jn (vg ca1543 0 1 1 1) (jn (sg ha1545) (vg ca1543 2 1 8 1372647)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1541 : Safe a1541 := vs a1541 (jn (vg ca1541 0 1 1 1) (jn (sg ha1543) (vg ca1541 2 1 2 39)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1529 : Safe a1529 := vs a1529 (jn (vg ca1529 0 2 11 39214694) (jn (sg ha1541) (vg ca1529 3 2 2 2)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha722 : Safe a722 := vs a722 (jn (sg ha723) (jn (vg ca722 1 3 9 175257) (jn (sg ha1529) (vg ca722 5 2 6 678))))
private def a1687 := child a614 743 3
private def ca1687 := cv a1687 [393163,48705,97474,73671,144066,190146,285249]
private def a1689 := child a1687 761 1
private def ca1689 := cv a1689 [524237,393163,144066,576452,190146,760772,285249]
private def a1708 := child a1689 6143 11
private def ca1708 := cv a1708 [524237,576452,760772,1572546]
private def a1709 := child a1708 8191 13
private def ca1709 := cv a1709 [576452,760772,1572546,1048385]
private def a1710 := child a1709 9007 4
private def ca1710 := cv a1710 [760772,1572546,1048385,1152833]
private def a1711 := child a1710 11887 4
private def ca1711 := cv a1711 [1572546,1048385,1152833,1521473]
private def a1734 := child a1711 18013 1
private def ca1734 := cv a1734 [8388561,1572546,1521473,9222595]
private def a1736 := child a1734 24571 2
private def ca1736 := cv a1736 [8388561,33554387,16775109,67100615,24344517,9222595,50321349]
private def a1737 := child a1736 131071 17
private def ca1737 := cv a1737 [33554387,16775109,67100615,24344517,50321349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1737 : Safe a1737 := vs a1737 (jn (vg ca1737 0 1 95 71646195110706307849829924666380224368629937335079093208808781320985122504869903423987) (vg ca1737 1 4 66 27088145492646120378193408662268143983252575068180151986667))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1736 : Safe a1736 := vs a1736 (jn (sg ha1737) (vg ca1736 1 6 68 864948788027484641900954405349559024645789009656928878288589))
private def a1967 := child a1734 23773 1
private def ca1967 := cv a1967 [8388561,33554387,16775109,67100615,9222595]
private def a1968 := child a1967 131071 17
private def ca1968 := cv a1968 [33554387,100646856,67100615,194748359,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1968 : Safe a1968 := vs a1968 (vg ca1968 0 5 96 7593579564908368928173863785401155536115912099275170072153237143541111)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1967 : Safe a1967 := vs a1967 (jn (sg ha1968) (vg ca1967 1 4 53 102330603158709210935490978558328068288064701))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1734 : Safe a1734 := vs a1734 (jn (vg ca1734 0 1 1 0) (jn (sg ha1736) (jn (sg ha1967) (vg ca1734 3 1 1 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1711 : Safe a1711 := vs a1711 (jn (vg ca1711 0 2 22 779847087523606333) (jn (sg ha1734) (vg ca1711 3 1 1 1)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1710 : Safe a1710 := vs a1710 (jn (sg ha1711) (vg ca1710 1 3 5 2733))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1709 : Safe a1709 := vs a1709 (jn (sg ha1710) (vg ca1709 1 3 3 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1708 : Safe a1708 := vs a1708 (jn (sg ha1709) (vg ca1708 1 3 3 5))
private def a2131 := child a1689 2251 2
private def ca2131 := cv a2131 [524237,760772,4564933,2337732,4609989,1728706]
private def a2132 := child a2131 8191 13
private def ca2132 := cv a2132 [8388561,33554387,12173256,4564933,18702279,37404616,4609989,16775109,12581315]
private def a2133 := child a2132 131071 17
private def ca2133 := cv a2133 [33554387,50331602,12173256,18702279,37404616,16775109,67100615,12581315]
private def a2136 := child a2133 190207 8
private def ca2136 := cv a2136 [33554387,50331602,18702279,37404616,16775109,67100615,12581315,73039425]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha2136 : Safe a2136 := vs a2136 (jn (vg ca2136 0 7 96 8091815016488923003924485316049280523884679129194991850688374597747241419963) (vg ca2136 7 1 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha2133 : Safe a2133 := vs a2133 (jn (vg ca2133 0 2 2 1) (jn (sg ha2136) (vg ca2133 3 5 21 555357574073)))
private def a2286 := child a2132 72031 5
private def ca2286 := cv a2286 [8388561,33554387,50331602,12173256,18702279,37404616,16775109,67100615,12581315,9219905]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha2286 : Safe a2286 := vs a2286 (jn (vg ca2286 0 3 72 517287704378188201482118004762565881027590822316078931) (jn (vg ca2286 3 3 63 31688048569141261439840016145616229870191001177769095035) (vg ca2286 6 4 64 1955214139323468561692328532259587522078306107440705399)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha2132 : Safe a2132 := vs a2132 (jn (sg ha2133) (jn (vg ca2132 1 5 31 29991353439510390421814) (jn (sg ha2286) (vg ca2132 7 2 6 1107))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha2131 : Safe a2131 := vs a2131 (jn (sg ha2132) (vg ca2131 1 5 72 55419778607890670701259141119092668435822248465123896023))
private def a2565 := child a1689 2971 2
private def ca2565 := cv a2565 [524237,393163,576452,2337732,1521091]
private def a2566 := child a2565 8191 13
private def ca2566 := cv a2566 [576452,2337732,1521091,6084549,1048385]
private def a2567 := child a2566 9007 4
private def ca2567 := cv a2567 [8388561,33554387,18702279,37404616,6084549,24338375,9126852,16775109,12581315]
private def a2568 := child a2567 131071 17
private def ca2568 := cv a2568 [33554387,50331602,18702279,37404616,24338375,9126852,73015239,16775109,67100615,12581315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha2568 : Safe a2568 := vs a2568 (jn (vg ca2568 0 7 92 7098197269726313758448799557583699897405790503333876267566856366579895) (vg ca2568 7 3 88 1182338012115290916283403993327041025791439839070026235137818248705396031))
private def a2752 := child a2567 95071 5
private def ca2752 := cv a2752 [8388561,33554387,50331602,18702279,37404616,16775109,67100615,12581315,48676291,73014466]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha2752 : Safe a2752 := vs a2752 (jn (vg ca2752 0 3 87 2240968865745724027167624691083676597879178168215294315001230906424156787) (jn (vg ca2752 3 2 20 3074442702987654639) (jn (vg ca2752 5 2 84 132097608304540627251137753322313579741823780148169960602242584262129024319) (vg ca2752 7 3 19 1309815664524783))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha2567 : Safe a2567 := vs a2567 (jn (sg ha2568) (jn (vg ca2567 1 3 3 2) (jn (sg ha2752) (vg ca2567 5 4 16 22655851181))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha2566 : Safe a2566 := vs a2566 (jn (sg ha2567) (vg ca2566 1 4 45 849526896345782454160712674083089741))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha2565 : Safe a2565 := vs a2565 (jn (sg ha2566) (vg ca2565 1 4 56 45464666296483817350315827987734806285169619))
private def a3081 := child a1689 4457 1
private def ca3081 := cv a3081 [524237,576452,1140930]
private def a3082 := child a3081 8191 13
private def ca3082 := cv a3082 [576452,1140930,1048385]
private def a3083 := child a3082 9007 4
private def ca3083 := cv a3083 [1140930,1048385,1152833]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3083 : Safe a3083 := vs a3083 (jn (vg ca3083 0 1 66 511949334731386956387075861817432277376592254975435) (vg ca3083 1 2 35 6280151636078842791005084623))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3082 : Safe a3082 := vs a3082 (jn (sg ha3083) (vg ca3082 1 2 2 5))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3081 : Safe a3081 := vs a3081 (jn (sg ha3082) (vg ca3081 1 2 2 1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1689 : Safe a1689 := vs a1689 (jn (vg ca1689 0 1 18 186182181801583) (jn (sg ha1708) (jn (sg ha2131) (jn (vg ca1689 3 1 1 1) (jn (sg ha2565) (jn (vg ca1689 5 1 1 0) (sg ha3081)))))))
private def a3189 := child a1687 1523 2
private def ca3189 := cv a3189 [524237,393163,144066,576452,190146,285249,389826,584769]
private def a3192 := child a3189 2251 2
private def ca3192 := cv a3192 [524237,393163,190146,760772,285249,389826,584769]
private def a3195 := child a3192 2971 2
private def ca3195 := cv a3195 [524237,393163,389826,584769,1521091]
private def a3231 := child a3195 6091 2
private def ca3231 := cv a3231 [524237,393163,1728706,1521091]
private def a3283 := child a3231 6143 11
private def ca3283 := cv a3283 [524237,4609989,1521091,1572546]
private def a3284 := child a3283 8191 13
private def ca3284 := cv a3284 [8388561,33554387,4609989,6084549,24338375,12474309,16775109]
private def a3285 := child a3284 131071 17
private def ca3285 := cv a3285 [33554387,24338375,12474309,100646856,16775109,67100615]
private def a3299 := child a3285 194911 5
private def ca3299 := cv a3299 [33554387,24338375,100646856,67100615,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3299 : Safe a3299 := vs a3299 (vg ca3299 0 5 96 4662922147740418880553707465208056920746751897793230470698773060695858099)
private def a3397 := child a3285 262111 5
private def ca3397 := cv a3397 [33554387,24338375,100646856,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3397 : Safe a3397 := vs a3397 (jn (vg ca3397 0 3 61 1525633755389344718383305370459652682921242573261) (vg ca3397 3 1 36 349611794429813120147763951))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3285 : Safe a3285 := vs a3285 (jn (vg ca3285 0 2 13 304507325) (jn (sg ha3299) (jn (vg ca3285 3 1 1 0) (jn (sg ha3397) (vg ca3285 5 1 1 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3284 : Safe a3284 := vs a3284 (jn (sg ha3285) (vg ca3284 1 6 95 8458891961142474483235987077011609098338930130461843957849156114449575270767838))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3283 : Safe a3283 := vs a3283 (jn (sg ha3284) (vg ca3283 1 3 25 5950640262414750558))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3231 : Safe a3231 := vs a3231 (jn (vg ca3231 0 1 51 2962877787760605998620675660731223) (jn (sg ha3283) (vg ca3231 2 2 2 2)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3195 : Safe a3195 := vs a3195 (jn (vg ca3195 0 2 35 341666906351296078167095) (jn (sg ha3231) (vg ca3195 3 2 2 1)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3192 : Safe a3192 := vs a3192 (jn (vg ca3192 0 2 2 5) (jn (sg ha3195) (vg ca3192 3 4 10 179578)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3189 : Safe a3189 := vs a3189 (jn (vg ca3189 0 2 2 0) (jn (sg ha3192) (vg ca3189 3 5 15 2729277806)))
private def a3645 := child a1687 1151 7
private def ca3645 := cv a3645 [524237,144066,576452,190146,294594]
private def a3647 := child a3645 2251 2
private def ca3647 := cv a3647 [524237,190146,760772,294594]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3647 : Safe a3647 := vs a3647 (jn (vg ca3647 0 3 92 605256626749580781971999764340728669517693820944076950508108879311163034823101) (vg ca3647 3 1 13 45727300971))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3645 : Safe a3645 := vs a3645 (jn (vg ca3645 0 1 1 0) (jn (sg ha3647) (vg ca3645 2 3 19 319230641159518)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha1687 : Safe a1687 := vs a1687 (jn (vg ca1687 0 1 1 0) (jn (sg ha1689) (jn (sg ha3189) (jn (sg ha3645) (vg ca1687 4 3 11 2968403)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha614 : Safe a614 := vs a614 (jn (sg ha615) (jn (vg ca614 1 1 1 0) (jn (sg ha722) (jn (vg ca614 3 1 4 303) (jn (sg ha1687) (vg ca614 5 6 23 10340133005127339))))))
private def a3806 := child a0 743 3
private def ca3806 := cv a3806 [48068,48705,97474,73671,55237,190146]
private def a3807 := child a3806 751 4
private def ca3807 := cv a3807 [393163,48705,97474,73671,55237,190146,285249,384451]
private def a3912 := child a3807 1151 7
private def ca3912 := cv a3912 [524237,393163,97474,190146,285249,384451,576706,294594]
private def a3915 := child a3912 1523 2
private def ca3915 := cv a3915 [524237,190146,760772,384451,294594,389826]
private def a3917 := child a3915 2971 2
private def ca3917 := cv a3917 [524237,384451,294594,389826,1521091]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3917 : Safe a3917 := vs a3917 (jn (vg ca3917 0 2 91 146023635143801324786540740994363124253344027637836534404241388219520701) (vg ca3917 2 3 19 5921441116659))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3915 : Safe a3915 := vs a3915 (jn (vg ca3915 0 1 1 0) (jn (sg ha3917) (vg ca3915 2 4 33 206297730759154947461004442)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3912 : Safe a3912 := vs a3912 (jn (vg ca3912 0 2 2 0) (jn (sg ha3915) (vg ca3912 3 5 16 19954047319)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3807 : Safe a3807 := vs a3807 (jn (vg ca3807 0 2 91 1089682410128657340141281483335084512725795844591963804463806) (jn (vg ca3807 2 1 13 22171035) (jn (sg ha3912) (vg ca3807 4 4 4 5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha3806 : Safe a3806 := vs a3806 (jn (sg ha3807) (vg ca3806 1 5 12 42677423))
private def a4097 := child a0 557 1
private def ca4097 := cv a4097 [48068,48705,97474,36034,73671]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4097 : Safe a4097 := vs a4097 (jn (vg ca4097 0 3 31 656178271568455171543) (vg ca4097 3 2 80 558190802433025970745498248724456584146186029437408897663756935837079))
private def a4209 := child a0 431 4
private def ca4209 := cv a4209 [48068,63429,253895,48705,97474,36034,47555,95172,110274,330946]
private def a4210 := child a4209 751 4
private def ca4210 := cv a4210 [524237,63429,253895,503873,393163,48705,97474,95172,110274,330946,384451,576706]
private def a4212 := child a4210 991 5
private def ca4212 := cv a4212 [524237,393163,1765318,330946,661955,384451,576706,507331]
private def a4228 := child a4212 6143 11
private def ca4228 := cv a4228 [524237,1765318,507331,1572546]
private def a4229 := child a4228 8191 13
private def ca4229 := cv a4229 [8388561,1765318,12208193,1572546,1048385]
private def a4237 := child a4229 24571 2
private def ca4237 := cv a4237 [8388561,1765318,14012610,12208193,16775109]
private def a4243 := child a4237 27583 6
private def ca4243 := cv a4243 [33554387,129892299,95262785,67100615,50321349,225959879]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4243 : Safe a4243 := vs a4243 (jn (vg ca4243 0 4 80 7900118135536922814779035501425499767680627913903243925897887120824415583) (vg ca4243 4 2 43 368130283675535030925232925042030632620759))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4237 : Safe a4237 := vs a4237 (jn (vg ca4237 0 1 5 659) (jn (sg ha4243) (vg ca4237 2 3 3 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4229 : Safe a4229 := vs a4229 (jn (vg ca4229 0 3 7 102) (jn (sg ha4237) (vg ca4229 4 1 21 4417303633651)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4228 : Safe a4228 := vs a4228 (jn (sg ha4229) (vg ca4228 1 3 12 3086238))
private def a4425 := child a4212 6007 3
private def ca4425 := cv a4425 [524237,393163,3121095,1765318,661955,507331]
private def a4426 := child a4425 8191 13
private def ca4426 := cv a4426 [8388561,3121095,12484553,1765318,12177350,9226691,1048385,12581315]
private def a4489 := child a4426 16381 1
private def ca4489 := cv a4489 [8388561,33554387,50331602,12484553,49938379,14012610,21018945,12177350,48709576,9226691,36906949,25161155]
private def a4490 := child a4489 131071 17
private def ca4490 := cv a4490 [33554387,50331602,12484553,49938379,14012610,21018945,129892299,12177350,48709576,9226691,36906949,73813958,25161155]
private def a4578 := child a4490 218947 2
private def ca4578 := cv a4578 [33554387,50331602,129892299,48709576,36906949,73813958,25161155,268433349]
private def a4579 := child a4578 524287 19
private def ca4579 := cv a4579 [50331602,129892299,48709576,73813958,268433349,448403397,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4579 : Safe a4579 := vs a4579 (jn (vg ca4579 0 6 71 15800328842403091808075381816430954544379209579112193172741363) (vg ca4579 6 2 59 226822132576045519280597611352102543818259351))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4578 : Safe a4578 := vs a4578 (jn (sg ha4579) (vg ca4578 1 7 20 2940701223009621))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4490 : Safe a4490 := vs a4490 (jn (vg ca4490 0 4 87 1941421786220460537172609465652394397484568822033388119038246239) (jn (sg ha4578) (vg ca4490 5 8 85 35530521082181861301952869476318739827639557141593981680784561707)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4489 : Safe a4489 := vs a4489 (jn (sg ha4490) (vg ca4489 1 11 44 40023566165653042458225852105))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4426 : Safe a4426 := vs a4426 (jn (vg ca4426 0 6 62 96231524649582598648530621323747848849708530) (jn (sg ha4489) (vg ca4426 7 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4425 : Safe a4425 := vs a4425 (jn (sg ha4426) (vg ca4425 1 5 36 78984359257997121241639467))
private def a4897 := child a4212 7927 3
private def ca4897 := cv a4897 [524237,3121095,1765318,661955,576706]
private def a4898 := child a4897 8191 13
private def ca4898 := cv a4898 [8388561,3121095,1765318,661955,576706,1048385]
private def a5038 := child a4898 16381 1
private def ca5038 := cv a5038 [8388561,3121095,12484553,1765318,14012610,12208193]
private def a5047 := child a5038 27583 6
private def ca5047 := cv a5047 [8388561,33554387,50331602,12484553,49938379,12208193,18456519,25161155,14122435]
private def a5048 := child a5047 131071 17
private def ca5048 := cv a5048 [33554387,50331602,12484553,49938379,12208193,18456519,73249474,25161155,14122435]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5048 : Safe a5048 := vs a5048 (jn (vg ca5048 0 4 68 27984503425043711120382029183267963021231662959515671) (jn (vg ca5048 4 4 45 3170894595375423181582621492365047) (vg ca5048 8 1 52 14256248134692336954839770298394512522591)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5047 : Safe a5047 := vs a5047 (jn (sg ha5048) (vg ca5047 1 8 23 89862006351460))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5038 : Safe a5038 := vs a5038 (jn (vg ca5038 0 3 8 1047) (jn (sg ha5047) (vg ca5038 4 2 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4898 : Safe a4898 := vs a4898 (jn (vg ca4898 0 4 85 258933412429786603764075168220459006284087575351633513469145180) (jn (vg ca4898 4 1 54 55005879517024690716631420300891593211175460764283) (sg ha5038)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4897 : Safe a4897 := vs a4897 (jn (sg ha4898) (vg ca4897 1 4 4 20))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4212 : Safe a4212 := vs a4212 (jn (vg ca4212 0 1 15 986057190743) (jn (sg ha4228) (jn (vg ca4212 2 3 22 12745180641201118) (jn (sg ha4425) (jn (vg ca4212 6 1 1 1) (sg ha4897))))))
private def a5304 := child a4210 1523 2
private def ca5304 := cv a5304 [524237,253895,110274,384451,389826]
private def a5306 := child a5304 3967 7
private def ca5306 := cv a5306 [524237,384451,389826,507713]
private def a5308 := child a5306 6007 3
private def ca5308 := cv a5308 [524237,1765318,389826,507713]
private def a5311 := child a5308 6091 2
private def ca5311 := cv a5311 [524237,1765318,507713]
private def a5312 := child a5311 8191 13
private def ca5312 := cv a5312 [8388561,33554387,8124357,12474309,16775109,67100615]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5312 : Safe a5312 := vs a5312 (jn (vg ca5312 0 3 94 246179602158409224085162263993821810076467134399323168611553948277421848179) (vg ca5312 3 3 26 50515285894188842330607))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5311 : Safe a5311 := vs a5311 (jn (sg ha5312) (vg ca5311 1 2 19 5016829653738957))
private def a5452 := child a5308 7933 1
private def ca5452 := cv a5452 [524237,1765318,4061635]
private def a5453 := child a5452 8191 13
private def ca5453 := cv a5453 [8388561,1765318,4061635,16775109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5453 : Safe a5453 := vs a5453 (vg ca5453 0 4 96 7231897460896443882988181699750039130259842304247865326819869957606)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5452 : Safe a5452 := vs a5452 (jn (sg ha5453) (vg ca5452 1 2 2 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5308 : Safe a5308 := vs a5308 (jn (vg ca5308 0 2 2 1) (jn (sg ha5311) (sg ha5452)))
private def a5552 := child a5306 6091 2
private def ca5552 := cv a5552 [524237,1765318,507713]
private def a5555 := child a5552 7933 1
private def ca5555 := cv a5555 [524237,1765318,4061635]
private def a5556 := child a5555 8191 13
private def ca5556 := cv a5556 [8388561,1765318,12474309,4061635,16775109]
private def a5558 := child a5556 27583 6
private def ca5558 := cv a5558 [8388561,33554387,12474309,4061635,16775109,14122435]
private def a5559 := child a5558 131071 17
private def ca5559 := cv a5559 [33554387,12474309,64987079,16775109,67100615,14122435]
private def a5561 := child a5559 194911 5
private def ca5561 := cv a5561 [33554387,64987079,16775109,67100615,225959879]
private def a5562 := child a5561 524287 19
private def ca5562 := cv a5562 [393740237,64987079,67100615,225959879,268433349,67108673]
private def a5602 := child a5562 1048447 7
private def ca5602 := cv a5602 [393740237,225959879,268433349,67108673,1073739717,134201153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5602 : Safe a5602 := vs a5602 (jn (vg ca5602 0 5 15 21059757773) (vg ca5602 5 1 84 4619065948092915758352100638473688884998447986433095127750325290367415))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5562 : Safe a5562 := vs a5562 (jn (vg ca5562 0 2 39 716084606272525385118496622) (jn (sg ha5602) (vg ca5562 3 3 12 140426617)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5561 : Safe a5561 := vs a5561 (jn (sg ha5562) (vg ca5561 1 4 14 1402749679))
private def a5729 := child a5559 262111 5
private def ca5729 := cv a5729 [33554387,64987079,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5729 : Safe a5729 := vs a5729 (jn (vg ca5729 0 2 15 676520563) (vg ca5729 2 1 84 2307216901761416817374673172999667514382043328806845981705319703338174886771))
private def a5830 := child a5559 220663 3
private def ca5830 := cv a5830 [33554387,64987079,16775109,67100615]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5830 : Safe a5830 := vs a5830 (jn (vg ca5830 0 2 96 4765273760745059780702760040825198381641861901729727203562204291639927576442327) (vg ca5830 2 2 8 306991))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5559 : Safe a5559 := vs a5559 (jn (vg ca5559 0 1 1 1) (jn (sg ha5561) (jn (vg ca5559 2 1 1 0) (jn (sg ha5729) (jn (vg ca5559 4 1 1 0) (sg ha5830))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5558 : Safe a5558 := vs a5558 (jn (sg ha5559) (vg ca5558 1 5 66 117743169539693931512476780854401149285584636761752362606))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5556 : Safe a5556 := vs a5556 (jn (vg ca5556 0 1 1 0) (jn (sg ha5558) (vg ca5556 2 3 3 2)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5555 : Safe a5555 := vs a5555 (jn (sg ha5556) (vg ca5555 1 2 2 1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5552 : Safe a5552 := vs a5552 (jn (vg ca5552 0 2 2 1) (sg ha5555))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5306 : Safe a5306 := vs a5306 (jn (vg ca5306 0 1 1 1) (jn (sg ha5308) (jn (sg ha5552) (vg ca5306 3 1 1 1))))
private def a6007 := child a5304 1723 2
private def ca6007 := cv a6007 [524237,4063179]
private def a6008 := child a6007 8191 13
private def ca6008 := cv a6008 [8388561,33554387,16252877,11919811,14114759,16775109]
private def a6009 := child a6008 131071 17
private def ca6009 := cv a6009 [33554387,16252877,11919811,14114759,16775109,67100615]
private def a6021 := child a6009 253951 13
private def ca6021 := cv a6021 [33554387,67100615,268433349,32505665]
private def a6022 := child a6021 524287 19
private def ca6022 := cv a6022 [393740237,67100615,268433349,520091589,67108673]
private def a6024 := child a6022 1048447 7
private def ca6024 := cv a6024 [393740237,1596981198,268433349,520091589,2080366535,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha6024 : Safe a6024 := vs a6024 (jn (vg ca6024 0 2 43 694963882742554550710666169785783) (vg ca6024 2 4 70 250994297753185616832150799672856998114923074286097498363749840703355))
private def a6140 := child a6022 1048573 1
private def ca6140 := cv a6140 [393740237,1596981198,268433349,520091589,2080366535]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha6140 : Safe a6140 := vs a6140 (vg ca6140 0 5 96 9428406621549624524888143277369920242826683347326499579348214819635179451522187201805235)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha6022 : Safe a6022 := vs a6022 (jn (vg ca6022 0 1 1 0) (jn (sg ha6024) (jn (vg ca6022 2 2 2 1) (sg ha6140))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha6021 : Safe a6021 := vs a6021 (jn (sg ha6022) (vg ca6021 1 3 18 742427064220815))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha6009 : Safe a6009 := vs a6009 (jn (vg ca6009 0 1 11 29946831) (jn (sg ha6021) (vg ca6009 2 4 83 958969550559300090573199369902922698101921556931845598714049899)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha6008 : Safe a6008 := vs a6008 (jn (sg ha6009) (vg ca6008 1 5 84 1674180704221037383741065802200741429173637286444759019387198668748947530145485))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha6007 : Safe a6007 := vs a6007 (jn (sg ha6008) (vg ca6007 1 1 1 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha5304 : Safe a5304 := vs a5304 (jn (vg ca5304 0 1 1 1) (jn (sg ha5306) (jn (sg ha6007) (vg ca5304 3 2 6 38315))))
private def a6433 := child a4210 1723 2
private def ca6433 := cv a6433 [524237,253895,503873,393163,761799,384451,576706,661569]
private def a6435 := child a6433 3967 7
private def ca6435 := cv a6435 [524237,393163,384451,576706,661569,507713,1523265]
private def a6526 := child a6435 6007 3
private def ca6526 := cv a6526 [524237,393163,661569,507713,1523265]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha6526 : Safe a6526 := vs a6526 (jn (vg ca6526 0 3 45 799572940302154444828497820759) (vg ca6526 3 2 82 1646689492599170187197482053430341709905265793653385052736690931))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha6435 : Safe a6435 := vs a6435 (jn (vg ca6435 0 2 90 277238536751880469435293479158381584716896828688834739778255653116245171) (jn (sg ha6526) (vg ca6435 3 4 15 142169977)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha6433 : Safe a6433 := vs a6433 (jn (vg ca6433 0 1 1 1) (jn (sg ha6435) (vg ca6433 2 6 21 1423670066917)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4210 : Safe a4210 := vs a4210 (jn (vg ca4210 0 1 1 0) (jn (sg ha4212) (jn (vg ca4210 2 4 61 16462375715456857704362250802572984061972268132671) (jn (sg ha5304) (jn (vg ca4210 7 1 4 4527) (jn (sg ha6433) (vg ca4210 9 3 3 5)))))))
private def a6750 := child a4209 563 2
private def ca6750 := cv a6750 [524237,253895,503873,110274,144066,576452]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha6750 : Safe a6750 := vs a6750 (jn (vg ca6750 0 4 35 1558167018231642877962074020541) (vg ca6750 4 2 66 51412609201982496722775929244293924488165115576576367))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha4209 : Safe a4209 := vs a4209 (jn (sg ha4210) (jn (vg ca4209 1 4 57 6764567016414592795148653973539013008370821531) (jn (sg ha6750) (vg ca4209 6 4 29 218211605379125255379))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ha0 : Safe a0 := vs a0 (jn (sg ha1) (jn (vg ca0 1 3 20 644215784281519) (jn (sg ha614) (jn (sg ha3806) (jn (vg ca0 6 2 4 685) (jn (sg ha4097) (jn (sg ha4209) (vg ca0 10 4 8 152815))))))))
theorem no383_initial_absent : ¬ Counterexample a0 := ha0
private def b0 : State := with281Initial
private def cb0 := cv b0 [524237,71874,63429,253895,503873,393163,215746,48705,97474,47555,95172,73671,285636,55237,442312,438849,214210]
private def b2 := child b0 1123 2
private def cb2 := cv b2 [524237,253895,503873,393163,761799,1170372,285636,442312,438849,1755587,214210,1714117,431169,1724867]
private def b15 := child b2 3967 7
private def cb15 := cv b15 [524237,393163,3121095,1170372,442312,1769418,438849,1755587,431169,1724867,2587330,507713,1523265]
private def b68 := child b15 6143 11
private def cb68 := cv b68 [524237,3121095,4718541,1170372,431169,1724867,2587330,507713,1523265,1572546,2358849]
private def b69 := child b68 8191 13
private def cb69 := cv b69 [8388561,3121095,12484553,4718541,18874319,9199559,1724867,2587330,8124357,1523265,9139906,1572546,2358849,7076673,16775109,12581315]
private def b106 := child b69 48767 7
private def cb106 := cv b106 [8388561,33554387,9199559,8124357,16775109,12581315,18726465]
private def b107 := child b106 131071 17
private def cb107 := cv b107 [33554387,50331602,9199559,16775109,67100615,12581315,18726465]
private def b114 := child b107 143743 7
private def cb114 := cv b114 [33554387,50331602,129990601,100646856,150970311,16775109,67100615,12581315,18726465,73596355]
private def b115 := child b114 524287 19
private def cb115 := cv b115 [50331602,129990601,100646856,150970311,67100615,199749574,73596355,67108673,201326145]
private def b116 := child b115 786431 18
private def cb116 := cv b116 [129990601,100646856,67100615,199749574,268433349,73596355,67108673]
private def b119 := child b116 1048447 7
private def cb119 := cv b119 [129990601,100646856,199749574,268433349,73596355,67108673,134201153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb119 : Safe b119 := vs b119 (jn (vg cb119 0 5 36 250307398196592) (vg cb119 5 2 85 1472250685747919903502569287931768660479252198571969912027))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb116 : Safe b116 := vs b116 (jn (vg cb116 0 2 2 0) (jn (sg hb119) (vg cb116 3 4 9 184)))
private def b253 := child b115 1048447 7
private def cb253 := cv b253 [129990601,100646856,150970311,199749574,268433349,73596355,67108673,201326145,134201153]
private def b307 := child b253 1048573 1
private def cb307 := cv b307 [129990601,100646856,150970311,199749574,299624389,268433349,73596355,134201153]
private def b353 := child b307 1149943 3
private def cb353 := cv b353 [129990601,100646856,150970311,199749574,299624389,268433349,134201153,402603585,402651969,441578049]
private def b376 := child b353 1572607 8
private def cb376 := cv b376 [129990601,199749574,299624389,268433349,134201153,402603585,402651969,588770755,441578049,603881025]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb376 : Safe b376 := vs b376 (vg cb376 0 10 96 557813356611969694789432642780354558879938123201919)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb353 : Safe b353 := vs b353 (jn (vg cb353 0 1 22 1565507967) (jn (sg hb376) (vg cb353 2 8 15 5104)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb307 : Safe b307 := vs b307 (jn (vg cb307 0 6 45 6788462661610221519167) (jn (sg hb353) (vg cb307 7 1 6 23)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb253 : Safe b253 := vs b253 (jn (vg cb253 0 6 53 14236333991265362483411386422) (jn (sg hb307) (vg cb253 7 2 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb115 : Safe b115 := vs b115 (jn (sg hb116) (jn (vg cb115 1 3 3 0) (jn (sg hb253) (vg cb115 5 4 36 52187078963254))))
private def b536 := child b114 262111 5
private def cb536 := cv b536 [33554387,50331602,129990601,100646856,150970311,199749574,18726465,299624389,268433349,73596355,33550145]
private def b537 := child b536 524287 19
private def cb537 := cv b537 [50331602,129990601,100646856,150970311,199749574,299624389,268433349,73596355,441578436,67108673,201326145]
private def b587 := child b537 1572607 8
private def cb587 := cv b587 [129990601,199749574,299624389,268433349,441578436,1073739717,201326145,603881025]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb587 : Safe b587 := vs b587 (jn (vg cb587 0 3 91 16676266586800224990082289944281888378965257968671926165528012778847) (vg cb587 3 5 10 23))
private def b700 := child b537 1149943 3
private def cb700 := cv b700 [129990601,1559887819,100646856,1610350540,150970311,199749574,299624389,268433349,1073739717,201326145,588770755,441578049]
private def b701 := child b700 2031103 9
private def cb701 := cv b701 [1610350540,6441402318,4294934473,6441639879,1073739717,588770755,441578049,1039924675]
private def b719 := child b701 9199543 3
private def cb719 := cv b719 [1610350540,6441402318,4294934473,6441639879,1073739717,1039924675,3532624449,14130497987]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb719 : Safe b719 := vs b719 (jn (vg cb719 0 5 83 56690386080471762279527348521738053456611293438367781556507117019) (vg cb719 5 3 48 5467632059082512632453511889559907679))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb701 : Safe b701 := vs b701 (jn (vg cb701 0 5 17 12049419) (jn (sg hb719) (vg cb701 6 2 42 18853901967574293726502131)))
private def b910 := child b700 3121087 6
private def cb910 := cv b910 [1559887819,1610350540,268433349,1073739717,201326145,588770755,441578049]
private def b913 := child b910 4194271 5
private def cb913 := cv b913 [1559887819,1610350540,6441402318,6441639879,1073739717,588770755,4793989571,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb913 : Safe b913 := vs b913 (jn (vg cb913 0 5 70 3873464202716234654741225100273513322024300546246003) (vg cb913 5 3 40 1191659541042262169240952625535))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb910 : Safe b910 := vs b910 (jn (vg cb910 0 2 2 0) (jn (sg hb913) (vg cb910 3 4 37 9451465982840403458443)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb700 : Safe b700 := vs b700 (jn (sg hb701) (jn (vg cb700 1 4 17 141516065254) (jn (sg hb910) (vg cb700 6 6 80 92174927652361069483114973440189529652347584507498841341))))
private def b1142 := child b537 1048573 1
private def cb1142 := cv b1142 [129990601,1559887819,1610350540,150970311,199749574,299624389,268433349,441578436,402651969]
private def b1192 := child b1142 3121087 6
private def cb1192 := cv b1192 [1559887819,1610350540,268433349,4294934473,441578436,402651969]
private def b1197 := child b1192 4194271 5
private def cb1197 := cv b1197 [1559887819,1610350540,6441402318,6441639879,4793989571,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1197 : Safe b1197 := vs b1197 (jn (vg cb1197 0 5 20 286694796171) (vg cb1197 5 1 78 1133592619921837251558683622207588656792155546986100433084044539263))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1192 : Safe b1192 := vs b1192 (jn (vg cb1192 0 2 4 22) (jn (sg hb1197) (vg cb1192 3 3 3 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1142 : Safe b1142 := vs b1142 (jn (vg cb1142 0 4 49 72702040315195956422170001530170743) (jn (sg hb1192) (vg cb1142 5 4 22 140489077558)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb537 : Safe b537 := vs b537 (jn (vg cb537 0 2 49 12043133767303834678671705660371) (jn (sg hb587) (jn (vg cb537 3 4 11 1443261) (jn (sg hb700) (jn (vg cb537 8 1 1 0) (jn (sg hb1142) (vg cb537 10 1 1 0)))))))
private def b1410 := child b536 524221 1
private def cb1410 := cv b1410 [50331602,129990601,100646856,150970311,199749574,299624389,268433349,73596355,441578436]
private def b1497 := child b1410 1149943 3
private def cb1497 := cv b1497 [129990601,1559887819,100646856,1610350540,150970311,199749574,299624389,268433349,588770755,441578049]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1497 : Safe b1497 := vs b1497 (jn (vg cb1497 0 5 74 6997545948089229218243506756348725688122781498572410417399) (vg cb1497 5 5 82 17285033790314049757162677022864517933049836398672820518295))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1410 : Safe b1410 := vs b1410 (jn (vg cb1410 0 7 86 580728155762294880255363133890380333901848895769551724349039066059) (jn (sg hb1497) (vg cb1410 8 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb536 : Safe b536 := vs b536 (jn (sg hb537) (jn (vg cb536 1 9 88 907329134510708244425796564595600049918986481175) (sg hb1410)))
private def b1747 := child b114 292601 1
private def cb1747 := cv b1747 [33554387,129990601,100646856,67100615,73596355]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1747 : Safe b1747 := vs b1747 (jn (vg cb1747 0 3 91 4612517444440793423059284046617397525613352307195673421061193679404731) (vg cb1747 3 2 27 18736411369664636503))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb114 : Safe b114 := vs b114 (jn (sg hb115) (jn (vg cb114 1 4 4 1) (jn (sg hb536) (jn (vg cb114 6 2 92 119232727078716401316289625607753449293660508178821244926001740823) (jn (sg hb1747) (vg cb114 9 1 1 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb107 : Safe b107 := vs b107 (jn (vg cb107 0 2 6 19) (jn (sg hb114) (vg cb107 3 4 42 188921207720487340999419)))
private def b1948 := child b106 126943 5
private def cb1948 := cv b1948 [8388561,33554387,50331602,9199559,16775109,67100615,12581315,18726465]
private def b1949 := child b1948 131071 17
private def cb1949 := cv b1949 [33554387,50331602,110395337,100646856,150970311,16775109,67100615,12581315,18726465]
private def b1950 := child b1949 524287 19
private def cb1950 := cv b1950 [50331602,110395337,100646856,150970311,67100615,199749574,268433349,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1950 : Safe b1950 := vs b1950 (jn (vg cb1950 0 4 50 911142148905896508529740381655) (vg cb1950 4 5 92 68462473797750847190283515504063230891441569528191))
private def b2097 := child b1949 262111 5
private def cb2097 := cv b2097 [33554387,50331602,110395337,100646856,150970311,199749574,299624389,268433349,33550145]
private def b2098 := child b2097 524287 19
private def cb2098 := cv b2098 [110395337,1766326221,100646856,1610350540,150970311,199749574,299624389,1039916999,268433349,1073739717,201326145]
private def b2110 := child b2098 1572607 8
private def cb2110 := cv b2110 [137438953439,37681627091,42059781826,84119563715,266218766287,113030650689,51539509193,206158036939,154593558473,226052820545]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb2110 : Safe b2110 := vs b2110 (jn (vg cb2110 0 2 93 4369972907622804883557023737789834245506831426225069760562968372910174583) (vg cb2110 2 8 67 16011548064918915367089248681533242546892333951728678255))
private def b2278 := child b2098 3121087 6
private def cb2278 := cv b2278 [1766326221,1610350540,1039916999,3119751111,268433349,1073739717]
private def b2308 := child b2278 4194271 5
private def cb2308 := cv b2308 [1766326221,7065305039,1610350540,6441402318,5298116290,1039916999,3119751111,6441639879,1073739717,4793989571,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb2308 : Safe b2308 := vs b2308 (jn (vg cb2308 0 5 80 189374105926027649584867209403876483202578615622633150544275) (jn (vg cb2308 5 3 33 1574526166517174122847) (vg cb2308 8 3 86 57881449410108900905834167009475575413105262333025868834984456698239)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb2278 : Safe b2278 := vs b2278 (jn (vg cb2278 0 4 29 933602242078) (jn (sg hb2308) (vg cb2278 5 1 10 1239)))
private def b2524 := child b2098 4194271 5
private def cb2524 := cv b2524 [1766326221,1610350540,299624389,1039916999,3119751111,1073739717,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb2524 : Safe b2524 := vs b2524 (vg cb2524 0 7 96 4300318151071017910920130937185696748520355047877150615903962674814756744924)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb2098 : Safe b2098 := vs b2098 (jn (vg cb2098 0 2 11 293235) (jn (sg hb2110) (jn (vg cb2098 3 2 7 37598) (jn (sg hb2278) (jn (vg cb2098 6 2 6 19) (jn (sg hb2524) (vg cb2098 9 2 45 4885917471648305782965931512821534)))))))
private def b2690 := child b2097 524221 1
private def cb2690 := cv b2690 [110395337,1766326221,100646856,1610350540,150970311,199749574,299624389,1039916999,268433349]
private def b2753 := child b2690 3121087 6
private def cb2753 := cv b2753 [1766326221,1610350540,1039916999,3119751111,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb2753 : Safe b2753 := vs b2753 (jn (vg cb2753 0 4 10 3900) (vg cb2753 4 1 96 4127346570805125892880453430014418736818946242797703071195472237250891135))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb2690 : Safe b2690 := vs b2690 (jn (vg cb2690 0 5 62 16149288449928243113089754854603080943803743263291763) (jn (sg hb2753) (vg cb2690 6 3 39 75741823643463361548017413647)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb2097 : Safe b2097 := vs b2097 (jn (sg hb2098) (jn (vg cb2097 1 7 24 6210538122735) (sg hb2690)))
private def b2934 := child b1949 292601 1
private def cb2934 := cv b2934 [33554387,100646856,67100615,268433349]
private def b2935 := child b2934 524287 19
private def cb2935 := cv b2935 [100646856,67100615,1039916999,268433349,67108673,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb2935 : Safe b2935 := vs b2935 (vg cb2935 0 6 96 20015454263474885338796188009775698335446224008333602094478520211358044589189412783)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb2934 : Safe b2934 := vs b2934 (jn (sg hb2935) (vg cb2934 1 3 8 37598))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1949 : Safe b1949 := vs b1949 (jn (sg hb1950) (jn (vg cb1949 1 4 4 0) (jn (sg hb2097) (jn (vg cb1949 6 2 35 79656062849933912774921239) (sg hb2934)))))
private def b3045 := child b1948 143743 7
private def cb3045 := cv b3045 [33554387,50331602,100646856,16775109,67100615,12581315,18726465,73596355]
private def b3046 := child b3045 524287 19
private def cb3046 := cv b3046 [50331602,100646856,150970311,67100615,199749574,73596355,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb3046 : Safe b3046 := vs b3046 (jn (vg cb3046 0 3 35 295490305055055275479) (vg cb3046 3 5 93 729397999710994048198498748428148028180861682732351))
private def b3177 := child b3045 262111 5
private def cb3177 := cv b3177 [33554387,50331602,100646856,150970311,199749574,299624389,73596355,33550145]
private def b3178 := child b3177 524287 19
private def cb3178 := cv b3178 [50331602,100646856,150970311,199749574,299624389,73596355,441578436,67108673,201326145]
private def b3208 := child b3178 1149943 3
private def cb3208 := cv b3208 [1610350540,150970311,199749574,299624389,1039916999,1073739717,201326145,588770755,441578049]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb3208 : Safe b3208 := vs b3208 (jn (vg cb3208 0 3 81 57595905138507042518795824556548932434265701375771567632270) (vg cb3208 3 6 74 25958745735694932688646351159942151222515304891281503191))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb3178 : Safe b3178 := vs b3178 (jn (vg cb3178 0 5 29 5548740646643605387) (jn (sg hb3208) (vg cb3178 6 3 36 35262780303539318069621374)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb3177 : Safe b3177 := vs b3177 (jn (sg hb3178) (jn (vg cb3177 1 6 28 5515244874430351) (vg cb3177 7 1 77 17533415389357046185083688544552409140286545861630957071679)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb3045 : Safe b3045 := vs b3045 (jn (sg hb3046) (jn (vg cb3045 1 2 2 0) (jn (sg hb3177) (vg cb3045 4 4 54 6436335366251542285079137340039436664456669))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb1948 : Safe b1948 := vs b1948 (jn (sg hb1949) (jn (vg cb1948 1 2 5 15) (jn (sg hb3045) (vg cb1948 4 4 26 1127521619247731))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb106 : Safe b106 := vs b106 (jn (sg hb107) (jn (vg cb106 1 2 39 47231618366946993827446) (jn (sg hb1948) (vg cb106 4 3 7 19))))
private def b3593 := child b69 73727 13
private def cb3593 := cv b3593 [8388561,33554387,9199559,8124357,16775109]
private def b3612 := child b3593 126943 5
private def cb3612 := cv b3612 [8388561,33554387,9199559,16775109]
private def b3613 := child b3612 131071 17
private def cb3613 := cv b3613 [33554387,9199559,73021891,16775109,67100615]
private def b3615 := child b3613 143743 7
private def cb3615 := cv b3615 [33554387,100646856,16775109,67100615,73596355]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb3615 : Safe b3615 := vs b3615 (jn (vg cb3615 0 2 59 15643438682326375877804483450491837851) (vg cb3615 2 3 67 1480444433201833531652703909182818770203876219))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb3613 : Safe b3613 := vs b3613 (jn (vg cb3613 0 1 1 1) (jn (sg hb3615) (vg cb3613 2 3 14 9026662)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb3612 : Safe b3612 := vs b3612 (jn (sg hb3613) (vg cb3612 1 3 10 1192798))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb3593 : Safe b3593 := vs b3593 (jn (vg cb3593 0 3 18 154833153231) (jn (sg hb3612) (vg cb3593 4 1 1 0)))
private def b3773 := child b69 26951 3
private def cb3773 := cv b3773 [33554387,50331602,12484553,49938379,129990601,193462593,100646856,150970311,16775109,67100615,12581315,41396675,82793412]
private def b3774 := child b3773 524287 19
private def cb3774 := cv b3774 [50331602,49938379,129990601,193462593,100646856,199721154,150970311,67100615,41396675,82793412,331173830,67108673,201326145]
private def b3895 := child b3774 1048447 7
private def cb3895 := cv b3895 [129990601,193462593,100646856,199721154,150970311,82793412,331173830,67108673,201326145,134201153,402603585]
private def b3965 := child b3895 1048573 1
private def cb3965 := cv b3965 [129990601,193462593,100646856,199721154,150970311,599163586,82793412,331173830,134201153,402603585,402651969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb3965 : Safe b3965 := vs b3965 (jn (vg cb3965 0 6 89 59860870410763757506620195147362062116771973305332594365666458024575946111) (vg cb3965 6 5 34 51152726981783777783))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb3895 : Safe b3895 := vs b3895 (jn (vg cb3895 0 7 69 870691122590710932229251935819592078955610431) (jn (sg hb3965) (vg cb3895 8 3 8 174)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb3774 : Safe b3774 := vs b3774 (jn (vg cb3774 0 1 78 472574945338900577069781874064456115716021963589630199) (jn (vg cb3774 1 6 42 1794165779417178571668011411) (jn (sg hb3895) (vg cb3774 8 5 81 11343328466130164572260840056907890245176055319020399129847))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb3773 : Safe b3773 := vs b3773 (jn (sg hb3774) (jn (vg cb3773 1 11 96 2027177981732035943813947830527328799554759577265385647086430208791315) (vg cb3773 12 1 1 0)))
private def b4275 := child b69 40427 2
private def cb4275 := cv b4275 [8388561,33554387,8124357,16775109,41397188]
private def b4276 := child b4275 131071 17
private def cb4276 := cv b4276 [33554387,100646856,16775109,67100615,41397188]
private def b4288 := child b4276 262111 5
private def cb4288 := cv b4288 [33554387,129990601,100646856,41397188,33550145]
private def b4318 := child b4288 524221 1
private def cb4318 := cv b4318 [33554387,129990601,100646856,199721154,41397188]
private def b4319 := child b4318 524287 19
private def cb4319 := cv b4319 [129990601,100646856,199721154,41397188,268433349,67108673]
private def b4325 := child b4319 646831 4
private def cb4325 := cv b4325 [129990601,1031800773,100646856,199721154,268433349,1073739717,1324709829]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb4325 : Safe b4325 := vs b4325 (jn (vg cb4325 0 2 89 66172374250983106911094708181703777865734504577913935248690528742596982940097010015) (vg cb4325 2 5 33 177880447215720045307))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb4319 : Safe b4319 := vs b4319 (jn (vg cb4319 0 3 5 173) (jn (sg hb4325) (vg cb4319 4 2 17 179777095805926)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb4318 : Safe b4318 := vs b4318 (jn (sg hb4319) (vg cb4318 1 4 8 1432))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb4288 : Safe b4288 := vs b4288 (jn (vg cb4288 0 4 29 4909059755765970715) (sg hb4318))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb4276 : Safe b4276 := vs b4276 (jn (vg cb4276 0 2 11 37655) (jn (sg hb4288) (vg cb4276 3 2 2 0)))
private def b4476 := child b4275 126943 5
private def cb4476 := cv b4476 [8388561,33554387,16775109,67100615,41397188]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb4476 : Safe b4476 := vs b4476 (jn (vg cb4476 0 1 96 559935309683858778666313877677244877760829813884943156168576092352379) (vg cb4476 1 4 35 406781559748070552095181))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb4275 : Safe b4275 := vs b4275 (jn (sg hb4276) (jn (vg cb4275 1 1 1 0) (jn (sg hb4476) (vg cb4275 3 2 2 1))))
private def b4726 := child b69 24571 2
private def cb4726 := cv b4726 [50331602,49938379,299630540,73021891,110395337,438131652,164299329,129990601,193462593,570232385,67100615,50321349,399426113,301928390,603856839,113223107]
private def b4822 := child b4726 1048447 7
private def cb4822 := cv b4822 [1207959509,299630540,110395337,438131652,164299329,129990601,1031800773,1559887819,193462593,570232385,399426113,301928390,603856839,113223107,134201153,402603585]
private def b4847 := child b4822 2031103 9
private def cb4847 := cv b4847 [3196059601,1207959509,299630540,1766326221,438131652,1752526790,3505053639,399426113,301928390,603856839,1811570631,402603585,1039924675]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb4847 : Safe b4847 := vs b4847 (jn (vg cb4847 0 11 90 1138297120524765622203314564142121317008203656020611909125828419940902286) (vg cb4847 11 2 40 1377738157620588661958715274559))
private def b5014 := child b4822 2096893 1
private def cb5014 := cv b5014 [3196059601,1207959509,299630540,1766326221,438131652,1752526790,3505053639,1031800773,1559887819,570232385,399426113,301928390,603856839,1811570631,805206849,2415620673]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5014 : Safe b5014 := vs b5014 (jn (vg cb5014 0 12 86 401552105465512720932405007973310447469567540745133580263957253028177294) (vg cb5014 12 4 33 274179617465634300675115359))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb4822 : Safe b4822 := vs b4822 (jn (vg cb4822 0 5 24 83936464509919919578810) (jn (sg hb4847) (jn (vg cb4822 6 8 36 16377721403262449294517380956) (jn (sg hb5014) (vg cb4822 15 1 8 164159)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb4726 : Safe b4726 := vs b4726 (jn (vg cb4726 0 10 95 1229238774121488839555986413949130326263726292537140396540355578712678911) (jn (sg hb4822) (vg cb4726 11 5 41 284137908464456337362336255)))
private def b5183 := child b69 36857 1
private def cb5183 := cv b5183 [8388561,33554387,50331602,12484553,49938379,9199559,8124357,16775109,67100615,12581315,37741508,28306114]
private def b5184 := child b5183 131071 17
private def cb5184 := cv b5184 [33554387,50331602,12484553,49938379,9199559,73021891,110395337,129990601,16775109,67100615,12581315,37741508,28306114]
private def b5185 := child b5184 524287 19
private def cb5185 := cv b5185 [50331602,49938379,73021891,110395337,129990601,193462593,67100615,37741508,67108673,201326145]
private def b5245 := child b5185 589711 4
private def cb5245 := cv b5245 [50331602,49938379,73021891,110395337,129990601,193462593,67100615,268433349,67108673,201326145,75482945]
private def b5246 := child b5245 786431 18
private def cb5246 := cv b5246 [73021891,129990601,67100615,268433349,67108673,75482945]
private def b5266 := child b5246 1048447 7
private def cb5266 := cv b5266 [73021891,129990601,570232385,268433349,67108673,75482945,134201153]
private def b5383 := child b5266 1179421 1
private def cb5383 := cv b5383 [129990601,1031800773,570232385,268433349,1073739717,134201153,150965825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5383 : Safe b5383 := vs b5383 (jn (vg cb5383 0 5 54 9972163530063334558060626853018480251) (vg cb5383 5 2 80 188938487520137866129127557419659432799872763477567478374000959))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5266 : Safe b5266 := vs b5266 (jn (vg cb5266 0 4 32 35680927322599013879) (jn (vg cb5266 4 1 84 1249503472743556565633190867190215046847108166105158694317559) (jn (sg hb5383) (vg cb5266 6 1 3 11))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5246 : Safe b5246 := vs b5246 (jn (vg cb5246 0 2 19 2214300563855) (jn (sg hb5266) (jn (vg cb5246 3 2 92 394983935494759358017330792937772086642989396835132906339074606072423406) (vg cb5246 5 1 16 40266340723))))
private def b5629 := child b5245 780287 11
private def cb5629 := cv b5629 [129990601,67100615,268433349,67108673,75482945]
private def b5631 := child b5629 1048447 7
private def cb5631 := cv b5631 [129990601,570232385,268433349,67108673,75482945,134201153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5631 : Safe b5631 := vs b5631 (jn (vg cb5631 0 4 24 8074878849844171) (vg cb5631 4 2 94 101440767449146414277202198710212872437033725558376486226484895490100987))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5629 : Safe b5629 := vs b5629 (jn (vg cb5629 0 1 1 0) (jn (sg hb5631) (vg cb5629 2 3 41 365555915281187654575384102)))
private def b5810 := child b5245 1048447 7
private def cb5810 := cv b5810 [73021891,110395337,129990601,193462593,268433349,67108673,201326145,75482945,134201153,402603585]
private def b5811 := child b5810 1140967 3
private def cb5811 := cv b5811 [129990601,268433349,201326145,75482945,134201153,402603585]
private def b5825 := child b5811 1179421 1
private def cb5825 := cv b5825 [129990601,268433349,201326145,134201153,402603585,150965825]
private def b5826 := child b5825 2031103 9
private def cb5826 := cv b5826 [268433349,1073739717,201326145,134201153,402603585,150965825,1039924675]
private def b5834 := child b5826 2096893 1
private def cb5834 := cv b5834 [268433349,1073739717,201326145,1752525251,2415454149,1039924675,805206849]
private def b5835 := child b5834 4194271 5
private def cb5835 := cv b5835 [1073739717,1752525251,2415454149,1039924675,805206849,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5835 : Safe b5835 := vs b5835 (jn (vg cb5835 0 3 39 1061384632438800266391975319940467) (vg cb5835 3 3 67 84434081005201659978576067894570008212349251202035))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5834 : Safe b5834 := vs b5834 (jn (sg hb5835) (vg cb5834 1 6 28 4458888140263511947))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5826 : Safe b5826 := vs b5826 (jn (vg cb5826 0 3 7 19) (jn (sg hb5834) (vg cb5826 4 3 83 35928765826701496864597498391546773686029649904096629587434110)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5825 : Safe b5825 := vs b5825 (jn (sg hb5826) (vg cb5825 1 5 70 51344768613550006421067091576323320823183198818220935))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5811 : Safe b5811 := vs b5811 (jn (vg cb5811 0 3 13 63379) (jn (sg hb5825) (vg cb5811 4 2 4 11)))
private def b6139 := child b5810 1048573 1
private def cb6139 := cv b6139 [73021891,110395337,438131652,129990601,193462593,570232385,268433349,75482945,134201153,402603585,402651969]
private def b6229 := child b6139 1179421 1
private def cb6229 := cv b6229 [110395337,438131652,129990601,193462593,570232385,268433349,134201153,402603585,402651969,150965825]
private def b6257 := child b6229 2031103 9
private def cb6257 := cv b6257 [438131652,268433349,134201153,402603585,402651969,150965825,1039924675]
private def b6274 := child b6257 2096893 1
private def cb6274 := cv b6274 [3196059601,1766326221,438131652,1752526790,3505053639,268433349,4294934473,2130690113,402651969,2415454149,1039924675,805206849]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb6274 : Safe b6274 := vs b6274 (jn (vg cb6274 0 11 91 16797808000025775841087347355875707650520256902386543841534435745356) (vg cb6274 11 1 8 85779))
private def b6376 := child b6257 2358841 1
private def cb6376 := cv b6376 [3196059601,1766326221,438131652,1752526790,3505053639,268433349,2130690113,402603585,402651969,1039924675,1207726531]
private def b6382 := child b6376 4194271 5
private def cb6382 := cv b6382 [3196059601,1766326221,7065305039,1752526790,3505053639,1039924675,1207726531,2147466691]
private def b6391 := child b6382 16248823 3
private def cb6391 := cv b6391 [3196059601,1766326221,7065305039,1752526790,3505053639,25766633415,2147466691]
private def b6420 := child b6391 33554167 3
private def cb6420 := cv b6420 [137438953439,51136954325,37681627091,112161718220,25766633415,137438560203,68718933957,12884800065,51539200451]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb6420 : Safe b6420 := vs b6420 (jn (vg cb6420 0 7 36 69311731204854159468) (vg cb6420 7 2 66 130500854539101769076926094159232714166858202071547))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb6391 : Safe b6391 := vs b6391 (jn (vg cb6391 0 6 28 789508082494669895597511) (sg hb6420))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb6382 : Safe b6382 := vs b6382 (jn (vg cb6382 0 5 8 35286) (jn (sg hb6391) (vg cb6382 6 2 37 11812575857619546697232759103)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb6376 : Safe b6376 := vs b6376 (jn (vg cb6376 0 5 5 4) (jn (sg hb6382) (vg cb6376 6 5 47 133762818009305820410801770278)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb6257 : Safe b6257 := vs b6257 (jn (vg cb6257 0 2 16 127124158) (jn (sg hb6274) (jn (vg cb6257 3 2 2 1) (jn (sg hb6376) (vg cb6257 6 1 1 0)))))
private def b6616 := child b6229 2096893 1
private def cb6616 := cv b6616 [438131652,1031800773,1559887819,193462593,570232385,268433349,402651969,150965825,805206849]
private def b6647 := child b6616 2358841 1
private def cb6647 := cv b6647 [3196059601,1766326221,438131652,1752526790,3505053639,1031800773,1559887819,193462593,570232385,268433349,2130690113,402651969,805206849,1207726531]
private def b6681 := child b6647 4194271 5
private def cb6681 := cv b6681 [3196059601,1766326221,7065305039,1752526790,3505053639,1031800773,1559887819,570232385,805206849,1207726531,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb6681 : Safe b6681 := vs b6681 (jn (vg cb6681 0 7 23 354459818920395222) (jn (vg cb6681 7 1 74 17057360301207913891952176154021058801207063580639178798825023) (jn (vg cb6681 8 1 64 113379247734739505432877180386981636758342751822125799) (vg cb6681 9 2 39 23527561925976535073838042431))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb6647 : Safe b6647 := vs b6647 (jn (vg cb6647 0 9 33 10324374196301394884) (jn (sg hb6681) (vg cb6647 10 4 35 64450816486860818002926)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb6616 : Safe b6616 := vs b6616 (jn (vg cb6616 0 7 30 93515714407354200) (jn (sg hb6647) (vg cb6616 8 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb6229 : Safe b6229 := vs b6229 (jn (vg cb6229 0 2 27 7278237684195959) (jn (sg hb6257) (jn (vg cb6229 3 3 8 185) (jn (sg hb6616) (vg cb6229 7 3 39 97106434931982641839981948)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb6139 : Safe b6139 := vs b6139 (jn (vg cb6139 0 7 89 3708699072552780937945397529047614464062883940367621883) (jn (sg hb6229) (vg cb6139 8 3 12 4887)))
private def b6970 := child b5810 1179421 1
private def cb6970 := cv b6970 [110395337,438131652,129990601,193462593,570232385,268433349,201326145,134201153,402603585,150965825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb6970 : Safe b6970 := vs b6970 (jn (vg cb6970 0 2 50 49450319258633188315510038829555) (vg cb6970 2 8 90 3967449514790489040311088582450959959341790036922521371))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5810 : Safe b5810 := vs b5810 (jn (sg hb5811) (jn (vg cb5810 1 4 12 7726) (jn (sg hb6139) (jn (vg cb5810 6 1 1 0) (jn (sg hb6970) (vg cb5810 8 2 6 19))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5245 : Safe b5245 := vs b5245 (jn (sg hb5246) (jn (sg hb5629) (jn (vg cb5245 2 4 19 11856376595) (jn (sg hb5810) (jn (vg cb5245 7 1 1 0) (jn (vg cb5245 8 1 96 60175148818947950460073837161183244004111889868194474014690399991745855) (vg cb5245 9 2 22 326543969270)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5185 : Safe b5185 := vs b5185 (jn (vg cb5185 0 7 59 223164676738465573563267096873879) (jn (sg hb5245) (vg cb5185 8 2 9 375)))
private def b7246 := child b5184 195071 9
private def cb7246 := cv b7246 [33554387,129990601,67100615,37741508,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb7246 : Safe b7246 := vs b7246 (jn (vg cb7246 0 3 86 8790686279941472272418290108756425549104290815779748542963923853175) (vg cb7246 3 2 13 157523443))
private def b7432 := child b5184 262111 5
private def cb7432 := cv b7432 [33554387,50331602,49938379,73021891,110395337,129990601,193462593,37741508,28306114,268433349,33550145]
private def b7433 := child b7432 524287 19
private def cb7433 := cv b7433 [50331602,49938379,73021891,110395337,438131652,129990601,193462593,570232385,37741508,452898758,268433349,67108673,201326145]
private def b7600 := child b7433 589711 4
private def cb7600 := cv b7600 [3196059601,1766326221,438131652,1752526790,3505053639,1031800773,1559887819,570232385,4294934473,2130690113,6441639879,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb7600 : Safe b7600 := vs b7600 (jn (vg cb7600 0 7 60 40287768133195324774775998156309633402) (vg cb7600 7 5 77 94692965021202049078166022798119921053619138558575622997435))
private def b7743 := child b7433 1048573 1
private def cb7743 := cv b7743 [73021891,110395337,438131652,129990601,1031800773,193462593,570232385,452898758,268433349,402651969]
private def b7827 := child b7743 2031103 9
private def cb7827 := cv b7827 [1766326221,438131652,1752526790,2415460298,452898758,268433349,2130690113,402651969,1039924675]
private def b7836 := child b7827 4194271 5
private def cb7836 := cv b7836 [3196059601,1766326221,438131652,1752526790,3505053639,2415460298,452898758,3623190473,402651969,1039924675,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb7836 : Safe b7836 := vs b7836 (jn (vg cb7836 0 10 87 148088606831693038407615181382393288223977547877321765711075738) (vg cb7836 10 1 11 4891))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb7827 : Safe b7827 := vs b7827 (jn (vg cb7827 0 5 8 1264) (jn (sg hb7836) (vg cb7827 6 3 14 1511198)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb7743 : Safe b7743 := vs b7743 (jn (vg cb7743 0 3 83 2821405414897204363376471614867461257250612350022564533142880177471) (jn (sg hb7827) (vg cb7743 4 6 21 6197683815382)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb7433 : Safe b7433 := vs b7433 (jn (vg cb7433 0 2 90 84040698000747311692305975150449798548238312494579624067309018999) (jn (vg cb7433 2 6 76 7876551499655003035967737208546972524268354423) (jn (sg hb7600) (jn (vg cb7433 9 2 5 30) (jn (sg hb7743) (vg cb7433 12 1 1 0))))))
private def b7982 := child b7432 589711 4
private def cb7982 := cv b7982 [50331602,49938379,73021891,110395337,438131652,129990601,193462593,268433349,75482945]
private def b8056 := child b7982 1179421 1
private def cb8056 := cv b8056 [110395337,438131652,129990601,193462593,570232385,268433349,150965825]
private def b8077 := child b8056 2031103 9
private def cb8077 := cv b8077 [438131652,268433349,150965825,1039924675]
private def b8085 := child b8077 2358841 1
private def cb8085 := cv b8085 [3196059601,1766326221,438131652,1752526790,268433349,2130690113,1039924675,1207726531]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb8085 : Safe b8085 := vs b8085 (jn (vg cb8085 0 4 4 4) (jn (vg cb8085 4 2 95 652574412280212125725651069147356769062049111755929050797698592171943745919) (vg cb8085 6 2 19 48262171)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb8077 : Safe b8077 := vs b8077 (jn (vg cb8077 0 2 7 46) (jn (sg hb8085) (vg cb8077 3 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb8056 : Safe b8056 := vs b8056 (jn (vg cb8056 0 2 20 5414973465203) (jn (sg hb8077) (vg cb8056 3 4 28 298641674970388601)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb7982 : Safe b7982 := vs b7982 (jn (vg cb7982 0 8 73 67472747589444111928596235524131872743260417251132943859) (sg hb8056))
private def b8245 := child b7432 524221 1
private def cb8245 := cv b8245 [50331602,49938379,73021891,110395337,438131652,129990601,193462593,570232385,37741508,452898758,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb8245 : Safe b8245 := vs b8245 (jn (vg cb8245 0 8 85 34892401895873657968144778914606955815338638229404271822451) (vg cb8245 8 3 31 131260391035428843935))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb7432 : Safe b7432 := vs b7432 (jn (sg hb7433) (jn (vg cb7432 1 6 11 5647) (jn (sg hb7982) (jn (vg cb7432 8 2 12 82460019) (sg hb8245)))))
private def b8363 := child b5184 196583 3
private def cb8363 := cv b8363 [33554387,73021891,129990601,37741508,268433349,201300932]
private def b8364 := child b8363 524287 19
private def cb8364 := cv b8364 [129990601,1031800773,570232385,268433349,201300932,1073739717]
private def b8428 := child b8364 3145327 4
private def cb8428 := cv b8428 [1031800773,570232385,2415460298,268433349,2130690113,1073739717]
private def b8439 := child b8428 4194271 5
private def cb8439 := cv b8439 [2415460298,9661841356,1073739717,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb8439 : Safe b8439 := vs b8439 (jn (vg cb8439 0 3 30 5535701428933287765704387) (vg cb8439 3 1 71 141814327852084673342564869916065995035739085538241901966799))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb8428 : Safe b8428 := vs b8428 (jn (vg cb8428 0 3 10 620749) (jn (sg hb8439) (vg cb8428 4 2 5 30)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb8364 : Safe b8364 := vs b8364 (jn (vg cb8364 0 4 63 3149740994629464345729199191693655412626979136759) (jn (sg hb8428) (vg cb8364 5 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb8363 : Safe b8363 := vs b8363 (jn (sg hb8364) (vg cb8363 1 5 90 284918067889493619580856380825760311794675964732627645624975992202130360035189))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5184 : Safe b5184 := vs b5184 (jn (sg hb5185) (jn (vg cb5184 1 1 1 0) (jn (sg hb7246) (jn (vg cb5184 3 5 86 94757152265072342086107002481507249390502764842698221072705093630654) (jn (sg hb7432) (jn (vg cb5184 9 1 1 0) (jn (sg hb8363) (jn (vg cb5184 11 1 67 51740865911474663734408696125284399598943) (vg cb5184 12 1 52 88708021163757463990184729747994371827)))))))))
private def b8816 := child b5183 143743 7
private def cb8816 := cv b8816 [33554387,50331602,12484553,49938379,16775109,67100615,12581315,37741508,28306114,73596355]
private def b8817 := child b8816 524287 19
private def cb8817 := cv b8817 [50331602,49938379,129990601,67100615,37741508,73596355,67108673]
private def b8852 := child b8817 589711 4
private def cb8852 := cv b8852 [50331602,49938379,129990601,193462593,67100615,73596355,67108673,201326145,75482945]
private def b8853 := child b8852 786431 18
private def cb8853 := cv b8853 [129990601,67100615,73596355,67108673,75482945]
private def b8855 := child b8853 1048447 7
private def cb8855 := cv b8855 [129990601,73596355,67108673,75482945,134201153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb8855 : Safe b8855 := vs b8855 (jn (vg cb8855 0 3 90 19488863961633365538776531036771486588934818685470907328042658664725558098918) (vg cb8855 3 2 21 1221496289681685871))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb8853 : Safe b8853 := vs b8853 (jn (vg cb8853 0 1 1 0) (jn (sg hb8855) (vg cb8853 2 3 45 117998138120526665138039348663404616651)))
private def b9101 := child b8852 1048447 7
private def cb9101 := cv b9101 [129990601,193462593,73596355,67108673,201326145,75482945,134201153]
private def b9176 := child b9101 1048573 1
private def cb9176 := cv b9176 [129990601,193462593,73596355,75482945,134201153,402603585,402651969]
private def b9185 := child b9176 1149943 3
private def cb9185 := cv b9185 [129990601,193462593,75482945,134201153,402603585,402651969,588770755,441578049]
private def b9198 := child b9185 1179421 1
private def cb9198 := cv b9198 [129990601,1031800773,193462593,134201153,402603585,402651969,588770755,441578049,150965825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb9198 : Safe b9198 := vs b9198 (jn (vg cb9198 0 6 96 103830904860998769597640714918436342759739186750919112616808422971033568890175) (vg cb9198 6 3 20 4658400544124))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb9185 : Safe b9185 := vs b9185 (jn (vg cb9185 0 2 12 759) (jn (sg hb9198) (vg cb9185 3 5 10 23)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb9176 : Safe b9176 := vs b9176 (jn (vg cb9176 0 2 8 723) (jn (sg hb9185) (vg cb9176 3 4 46 18178774873251969576164671)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb9101 : Safe b9101 := vs b9101 (jn (vg cb9101 0 3 74 64119867700755816459032608195536591290894828) (jn (sg hb9176) (vg cb9101 4 3 25 298049535600110)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb8852 : Safe b8852 := vs b8852 (jn (sg hb8853) (jn (vg cb8852 1 3 89 423810779294932919959857804872129787749999019027162460713727447) (jn (sg hb9101) (vg cb8852 5 4 52 6062675301167659493122286678803))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb8817 : Safe b8817 := vs b8817 (jn (vg cb8817 0 4 34 2183162167356417235) (jn (sg hb8852) (vg cb8817 5 2 7 2846)))
private def b9511 := child b8816 262111 5
private def cb9511 := cv b9511 [33554387,50331602,49938379,129990601,193462593,37741508,28306114,73596355,33550145]
private def b9512 := child b9511 524287 19
private def cb9512 := cv b9512 [50331602,49938379,129990601,193462593,37741508,73596355,441578436,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb9512 : Safe b9512 := vs b9512 (jn (vg cb9512 0 7 73 906328047313958614492700987110289324678100272335) (vg cb9512 7 2 77 135926096526571182520373781896465311462622742239747473915))
private def b9774 := child b9511 524221 1
private def cb9774 := cv b9774 [33554387,50331602,49938379,129990601,193462593,37741508,73596355]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb9774 : Safe b9774 := vs b9774 (jn (vg cb9774 0 6 89 1836475428686562668304846254703757173589518031331550662954588634463) (vg cb9774 6 1 9 503))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb9511 : Safe b9511 := vs b9511 (jn (sg hb9512) (jn (vg cb9511 1 5 96 19484880427731402348994291354824744694491164801020479563497064679190026379) (jn (vg cb9511 6 2 15 23809697267) (sg hb9774))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb8816 : Safe b8816 := vs b8816 (jn (sg hb8817) (jn (vg cb8816 1 3 56 1830657798988415642849149113543030011374) (jn (sg hb9511) (jn (vg cb8816 5 2 68 261706689111214003910786810125034616329319594367105334510) (vg cb8816 7 3 66 1645662811252068031171684523098401680706673275)))))
private def b10007 := child b5183 126943 5
private def cb10007 := cv b10007 [33554387,50331602,12484553,49938379,9199559,73021891,110395337,16775109,67100615,12581315,37741508,28306114]
private def b10008 := child b10007 524287 19
private def cb10008 := cv b10008 [50331602,49938379,73021891,110395337,67100615,37741508,67108673,201326145]
private def b10033 := child b10008 589711 4
private def cb10033 := cv b10033 [50331602,49938379,73021891,110395337,67100615,67108673,201326145,75482945]
private def b10120 := child b10033 1048447 7
private def cb10120 := cv b10120 [73021891,110395337,67108673,201326145,75482945,134201153,402603585]
private def b10174 := child b10120 1048573 1
private def cb10174 := cv b10174 [73021891,110395337,438131652,75482945,134201153,402603585,402651969]
private def b10201 := child b10174 1179421 1
private def cb10201 := cv b10201 [110395337,438131652,1039916999,134201153,402603585,402651969,150965825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10201 : Safe b10201 := vs b10201 (jn (vg cb10201 0 6 96 372329828621499795187384840626766562100241574388750329555910875083) (vg cb10201 6 1 12 93686079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10174 : Safe b10174 := vs b10174 (jn (vg cb10174 0 3 26 505075523088243927) (jn (sg hb10201) (vg cb10174 4 3 6 15)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10120 : Safe b10120 := vs b10120 (jn (vg cb10120 0 2 53 9519758919704209839313568108068828371) (jn (sg hb10174) (vg cb10120 3 4 33 50999152385709603574)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10033 : Safe b10033 := vs b10033 (jn (vg cb10033 0 4 86 830759738962214473503324758967954127227390222994468180375882094758239672415475) (jn (sg hb10120) (vg cb10033 5 3 27 12817438550887705971)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10008 : Safe b10008 := vs b10008 (jn (vg cb10008 0 5 24 32854201381839) (jn (sg hb10033) (vg cb10008 6 2 4 107)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10007 : Safe b10007 := vs b10007 (jn (sg hb10008) (jn (vg cb10007 1 6 30 12779369324466529502) (jn (vg cb10007 7 2 91 37361973548454267768443605628136463415176460192907703754612341570911) (vg cb10007 9 3 59 6584912533873282846807886533769619557437008499))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb5183 : Safe b5183 := vs b5183 (jn (sg hb5184) (jn (vg cb5183 1 4 60 24923790455577796448079290947426334235) (jn (sg hb8816) (jn (sg hb10007) (vg cb5183 7 5 87 6923774764513569099698822821470648448803881574741863743)))))
private def b10647 := child b69 110573 1
private def cb10647 := cv b10647 [8388561,9199559,8124357,16775109]
private def b10657 := child b10647 126943 5
private def cb10657 := cv b10657 [8388561,33554387,9199559,16775109,28306626]
private def b10658 := child b10657 131071 17
private def cb10658 := cv b10658 [33554387,9199559,16775109,28306626]
private def b10660 := child b10658 143743 7
private def cb10660 := cv b10660 [33554387,16775109,67100615,28306626,73596355]
private def b10662 := child b10660 262111 5
private def cb10662 := cv b10662 [33554387,28306626,113226692,73596355,33550145]
private def b10667 := child b10662 442291 2
private def cb10667 := cv b10667 [33554387,73596355,33550145]
private def b10679 := child b10667 524221 1
private def cb10679 := cv b10679 [33554387,268433349,73596355]
private def b10680 := child b10679 524287 19
private def cb10680 := cv b10680 [1039916999,268433349,73596355,905811909,67108673,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10680 : Safe b10680 := vs b10680 (jn (vg cb10680 0 4 31 20018370524146731151290) (vg cb10680 4 2 86 101430836301893664856675570090801205761844811722880092932143786733730035))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10679 : Safe b10679 := vs b10679 (jn (sg hb10680) (vg cb10679 1 2 2 2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10667 : Safe b10667 := vs b10667 (jn (vg cb10667 0 2 11 1362767) (sg hb10679))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10662 : Safe b10662 := vs b10662 (jn (vg cb10662 0 1 4 143) (jn (sg hb10667) (vg cb10662 2 3 19 21333232060)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10660 : Safe b10660 := vs b10660 (jn (vg cb10660 0 1 1 1) (jn (sg hb10662) (vg cb10660 2 3 6 94)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10658 : Safe b10658 := vs b10658 (jn (vg cb10658 0 1 1 0) (jn (sg hb10660) (vg cb10658 2 2 6 147)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10657 : Safe b10657 := vs b10657 (jn (sg hb10658) (vg cb10657 1 4 7 1182))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10647 : Safe b10647 := vs b10647 (jn (vg cb10647 0 2 9 299987) (jn (sg hb10657) (vg cb10647 3 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb69 : Safe b69 := vs b69 (jn (vg cb69 0 1 36 275355094130766843509055) (jn (sg hb106) (jn (vg cb69 2 1 1 0) (jn (sg hb3593) (jn (vg cb69 4 2 6 2662) (jn (sg hb3773) (jn (sg hb4275) (jn (vg cb69 8 1 96 54200859390174022793611892719572711653753215241854483900411) (jn (vg cb69 9 2 20 575197765274015) (jn (sg hb4726) (jn (sg hb5183) (jn (sg hb10647) (vg cb69 14 2 2 0)))))))))))))
private def b10844 := child b68 6737 1
private def cb10844 := cv b10844 [8388561,33554387,50331602,12484553,49938379,8124357,6898628]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb10844 : Safe b10844 := vs b10844 (jn (vg cb10844 0 5 63 916192934373886221119097112493664247) (jn (vg cb10844 5 1 94 1905899317294704078626969637437608035955498903529219504213714485062651) (vg cb10844 6 1 33 394953126658222488895)))
private def b11039 := child b68 7933 1
private def cb11039 := cv b11039 [8388561,3121095,12484553,4718541,18874319,9199559,1724867,2587330,2358849,7076673,4061635,12185027]
private def b11060 := child b11039 48767 7
private def cb11060 := cv b11060 [8388561,33554387,9199559,4061635,12185027,48740293,18726465]
private def b11061 := child b11060 131071 17
private def cb11061 := cv b11061 [33554387,50331602,9199559,64987079,12185027,48740293,18726465]
private def b11070 := child b11061 143743 7
private def cb11070 := cv b11070 [33554387,50331602,100646856,150970311,64987079,48740293,199749574,299624389,268433349,73596355]
private def b11071 := child b11070 524287 19
private def cb11071 := cv b11071 [50331602,100646856,150970311,64987079,48740293,199749574,299624389,268433349,73596355,441578436,67108673,201326145]
private def b11117 := child b11071 1015423 7
private def cb11117 := cv b11117 [1610350540,199749574,299624389,268433349,441578436,1073739717,201326145,519896515]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb11117 : Safe b11117 := vs b11117 (jn (vg cb11117 0 4 94 24175886048874407935996680355511313385328620242743754669008817713855214) (vg cb11117 4 4 15 2999174927))
private def b11263 := child b11071 1149943 3
private def cb11263 := cv b11263 [1610350540,150970311,199749574,299624389,268433349,1073739717,201326145,588770755,441578049]
private def b11270 := child b11263 3121087 6
private def cb11270 := cv b11270 [1610350540,4294934473,1073739717,588770755,441578049,4793989571]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb11270 : Safe b11270 := vs b11270 (jn (vg cb11270 0 4 80 7537827217650746232311703489941927510998636734347081483) (vg cb11270 4 2 19 760451669929335))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb11263 : Safe b11263 := vs b11263 (jn (vg cb11263 0 2 6 52894) (jn (sg hb11270) (vg cb11263 3 6 77 264807343101508003038752563437677497213502588936014227)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb11071 : Safe b11071 := vs b11071 (jn (vg cb11071 0 3 45 162531759572259305065832018546451) (jn (sg hb11117) (jn (vg cb11071 4 4 36 3407804072383708896948619639) (jn (sg hb11263) (vg cb11071 9 3 37 3859132369089074275161471873662)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb11070 : Safe b11070 := vs b11070 (jn (sg hb11071) (jn (vg cb11070 1 3 36 2214023162744151702999) (jn (vg cb11070 4 1 90 120836319878667022797294945613633776766733826242557496001403) (vg cb11070 5 5 28 173450450429491))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb11061 : Safe b11061 := vs b11061 (jn (vg cb11061 0 2 8 27) (jn (sg hb11070) (vg cb11061 3 4 10 279766)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb11060 : Safe b11060 := vs b11060 (jn (sg hb11061) (vg cb11060 1 6 48 4761970777286902888728394521214))
private def b11809 := child b11039 36857 1
private def cb11809 := cv b11809 [8388561,33554387,50331602,12484553,49938379,9199559,73021891,64987079,12185027,48740293,37741508,28306114]
private def b11810 := child b11809 131071 17
private def cb11810 := cv b11810 [33554387,50331602,49938379,73021891,110395337,64987079,48740293,37741508,28306114,268433349]
private def b11811 := child b11810 524287 19
private def cb11811 := cv b11811 [50331602,49938379,73021891,110395337,438131652,64987079,48740293,37741508,452898758,268433349,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb11811 : Safe b11811 := vs b11811 (jn (vg cb11811 0 5 28 1011986200707249107) (jn (vg cb11811 5 2 94 450152347152559773300774501386907862778437363989101944003762646179135) (jn (vg cb11811 7 3 84 14523856078888377519669206385020791548020582252931116903479584701887) (vg cb11811 10 2 19 11904188919))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb11810 : Safe b11810 := vs b11810 (jn (sg hb11811) (jn (vg cb11810 1 6 20 5912954078159) (jn (vg cb11810 7 1 83 1148379080909598752663107274022150652097116044779702270286650121599) (vg cb11810 8 2 28 160297449696053885359))))
private def b12227 := child b11809 143743 7
private def cb12227 := cv b12227 [33554387,50331602,49938379,64987079,48740293,37741508,28306114,73596355]
private def b12228 := child b12227 524287 19
private def cb12228 := cv b12228 [50331602,49938379,64987079,48740293,37741508,73596355,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb12228 : Safe b12228 := vs b12228 (jn (vg cb12228 0 3 95 811179146432728826658514325773382118111903398458327701606818078998998374895) (vg cb12228 3 5 41 1424347472263061268714696330693227))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb12227 : Safe b12227 := vs b12227 (jn (sg hb12228) (jn (vg cb12227 1 5 76 396011680073401169730389654110613303610962133286842368800313921745726699) (vg cb12227 6 2 23 235118641248624261668207)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb11809 : Safe b11809 := vs b11809 (jn (sg hb11810) (jn (vg cb11809 1 4 59 30088792012746223569098971986322702092697919) (jn (sg hb12227) (vg cb11809 6 6 26 13896618786876181833660))))
private def b12498 := child b11039 63463 3
private def cb12498 := cv b12498 [8388561,33554387,12484553,4718541,18874319,9199559,7076673,24369729]
private def b12499 := child b12498 131071 17
private def cb12499 := cv b12499 [33554387,50331602,12484553,49938379,18874319,9199559,73021891,56613828,24369729,73109313]
private def b12521 := child b12499 143743 7
private def cb12521 := cv b12521 [33554387,50331602,12484553,49938379,18874319,100646856,56613828,24369729,73109313,73596355]
private def b12595 := child b12521 195071 9
private def cb12595 := cv b12595 [33554387,50331602,100646856,150970311,24369729,268433349,73596355]
private def b12596 := child b12595 524287 19
private def cb12596 := cv b12596 [100646856,150970311,268433349,73596355,441578436,799010758,67108673,1073739717,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb12596 : Safe b12596 := vs b12596 (jn (vg cb12596 0 3 40 38835553463249622963496161635647) (jn (vg cb12596 3 2 96 1624031944393320554005063876402936121778429058849081450382651196498783583) (vg cb12596 5 4 19 1210153252070)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb12595 : Safe b12595 := vs b12595 (jn (sg hb12596) (vg cb12595 1 6 36 92541101064483000088975))
private def b12823 := child b12521 380777 1
private def cb12823 := cv b12823 [33554387,50331602,49938379,100646856,150970311,73596355,97478850]
private def b12824 := child b12823 524287 19
private def cb12824 := cv b12824 [50331602,49938379,100646856,199721154,150970311,268433349,73596355,97478850,67108673,201326145]
private def b12825 := child b12824 786431 18
private def cb12825 := cv b12825 [100646856,199721154,268433349,73596355,97478850,67108673]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb12825 : Safe b12825 := vs b12825 (jn (vg cb12825 0 5 46 3036979622745555866670067532226417) (vg cb12825 5 1 66 8226513635601503876975383483039903477727544157559))
private def b13024 := child b12824 1048573 1
private def cb13024 := cv b13024 [100646856,199721154,150970311,268433349,73596355,441578436,97478850,402651969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb13024 : Safe b13024 := vs b13024 (jn (vg cb13024 0 6 93 36858187733962494345796570295350707450970737932031658030649941282256911) (vg cb13024 6 2 16 336055615))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb12824 : Safe b12824 := vs b12824 (jn (sg hb12825) (jn (vg cb12824 1 7 86 24092379317117499026221441363878428268608132332972618551) (jn (sg hb13024) (vg cb12824 9 1 1 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb12823 : Safe b12823 := vs b12823 (jn (sg hb12824) (vg cb12823 1 6 10 17555))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb12521 : Safe b12521 := vs b12521 (jn (vg cb12521 0 2 73 2616647623471364956983744393445282020093343) (jn (sg hb12595) (jn (vg cb12521 3 4 35 152779121119375899433933) (jn (sg hb12823) (vg cb12521 8 2 2 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb12499 : Safe b12499 := vs b12499 (jn (vg cb12499 0 5 21 23893323803) (jn (sg hb12521) (vg cb12499 6 4 14 3532)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb12498 : Safe b12498 := vs b12498 (jn (sg hb12499) (vg cb12498 1 7 96 155004031340224951025028974794340190062239221814627144730066615415924254))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb11039 : Safe b11039 := vs b11039 (jn (vg cb11039 0 1 20 3063125008855) (jn (sg hb11060) (jn (vg cb11039 2 5 56 3481252525162546431698378141669178893024817886) (jn (vg cb11039 7 1 57 11622066063195334311789551805035069202031) (jn (sg hb11809) (jn (vg cb11039 9 1 8 1202667) (jn (sg hb12498) (vg cb11039 11 1 1 0))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb68 : Safe b68 := vs b68 (jn (sg hb69) (jn (vg cb68 1 3 3 4) (jn (sg hb10844) (jn (vg cb68 5 2 4 75) (jn (sg hb11039) (vg cb68 8 3 23 637501099628375))))))
private def b13293 := child b15 6857 1
private def cb13293 := cv b13293 [524237,507713,1755330]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb13293 : Safe b13293 := vs b13293 (jn (vg cb13293 0 1 76 13408410252231991935977841716125904961990898967951403380371) (vg cb13293 1 2 44 211879254001618080006289283471964563))
private def b13415 := child b15 6737 1
private def cb13415 := cv b13415 [524237,3121095,4718541,1170372,507713,1523265,1724610]
private def b13416 := child b13415 8191 13
private def cb13416 := cv b13416 [8388561,3121095,12484553,4718541,1170372,8124357,1523265,9139906,1724610,6898628,16775109,12581315]
private def b13423 := child b13416 48767 7
private def cb13423 := cv b13423 [8388561,8124357,6898628,16775109,12581315,18726465]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb13423 : Safe b13423 := vs b13423 (jn (vg cb13423 0 2 18 20243987) (vg cb13423 2 4 84 66360361430291975723020912636438869753786905735298372154103))
private def b13566 := child b13416 23801 1
private def cb13566 := cv b13566 [8388561,33554387,50331602,12484553,49938379,6898628,16775109,12581315,6092994,18279106,36558275]
private def b13567 := child b13566 131071 17
private def cb13567 := cv b13567 [33554387,50331602,12484553,49938379,16775109,67100615,12581315,18279106,36558275]
private def b13617 := child b13567 262111 5
private def cb13617 := cv b13617 [33554387,50331602,49938379,165568455,36558275,268433349,33550145]
private def b13618 := child b13617 524287 19
private def cb13618 := cv b13618 [50331602,49938379,165568455,328549953,584933319,268433349,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb13618 : Safe b13618 := vs b13618 (jn (vg cb13618 0 6 27 418254337984257630791891) (vg cb13618 6 2 80 269762242996413587079660648091443189312050638891957715626892279374327135))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb13617 : Safe b13617 := vs b13617 (jn (sg hb13618) (vg cb13617 1 6 21 48684862936647))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb13567 : Safe b13567 := vs b13567 (jn (vg cb13567 0 4 49 744099824146783885405398688682458431) (jn (sg hb13617) (vg cb13567 5 4 49 1720938479195168791882297037797491300797)))
private def b13917 := child b13566 95203 2
private def cb13917 := cv b13917 [33554387,50331602,49938379,165568455,16775109,67100615,48743875,146231747]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb13917 : Safe b13917 := vs b13917 (jn (vg cb13917 0 4 91 81212879826258136753473070658669597748772770476621037143580840830617998517205536845215) (vg cb13917 4 4 27 12735524219360673632627))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb13566 : Safe b13566 := vs b13566 (jn (sg hb13567) (jn (vg cb13566 1 5 96 38878464366374076856429512118432233175226620258815016417714508373763738992359950802725692) (jn (vg cb13566 6 2 25 702886114488943227) (jn (sg hb13917) (vg cb13566 9 2 2 1)))))
private def b14039 := child b13416 26947 2
private def cb14039 := cv b14039 [8388561,33554387,50331602,12484553,49938379,4718541,18874319,8124357,9139906,16775109,12581315,37744067]
private def b14040 := child b14039 131071 17
private def cb14040 := cv b14040 [33554387,50331602,12484553,49938379,18874319,9139906,16775109,67100615,12581315,37744067,62085826]
private def b14052 := child b14040 195071 9
private def cb14052 := cv b14052 [33554387,50331602,129990601,16775109,67100615,12581315]
private def b14094 := child b14052 262111 5
private def cb14094 := cv b14094 [33554387,50331602,129990601,165562309,268433349,33550145]
private def b14095 := child b14094 524287 19
private def cb14095 := cv b14095 [129990601,882999241,165562309,268433349,799010758,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb14095 : Safe b14095 := vs b14095 (jn (vg cb14095 0 5 84 50215065168388657588037859458977907628547351115723734751300008255) (vg cb14095 5 2 67 6515259026997379679591327082697376233878015180118335))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb14094 : Safe b14094 := vs b14094 (jn (sg hb14095) (vg cb14094 1 5 41 55710091350480812129501425520))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb14052 : Safe b14052 := vs b14052 (jn (vg cb14052 0 3 41 1107345209940829575803) (jn (sg hb14094) (vg cb14052 4 2 5 94)))
private def b14315 := child b14040 262111 5
private def cb14315 := cv b14315 [33554387,50331602,49938379,18874319,129990601,62085826,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb14315 : Safe b14315 := vs b14315 (jn (vg cb14315 0 3 33 3178979423941320031) (jn (vg cb14315 3 3 69 482967401510664682224349626776266496617444236505583) (vg cb14315 6 1 83 11004086457280912526869228936018334268926625427451)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb14040 : Safe b14040 := vs b14040 (jn (vg cb14040 0 2 11 507) (jn (sg hb14052) (jn (vg cb14040 3 3 22 8200044280536662) (jn (sg hb14315) (vg cb14040 7 4 25 98869401574)))))
private def b14571 := child b14039 126943 5
private def cb14571 := cv b14571 [8388561,33554387,50331602,12484553,49938379,18874319,16775109,67100615,12581315,37744067,62085826]
private def b14572 := child b14571 131071 17
private def cb14572 := cv b14572 [33554387,50331602,49938379,18874319,16775109,67100615,37744067,165562309,62085826,268433349]
private def b14573 := child b14572 524287 19
private def cb14573 := cv b14573 [50331602,49938379,299630540,67100615,37744067,165562309,62085826,268433349,67108673,201326145]
private def b14641 := child b14573 1048447 7
private def cb14641 := cv b14641 [299630540,882999241,165562309,268433349,67108673,201326145,134201153,402603585]
private def b14682 := child b14641 1048573 1
private def cb14682 := cv b14682 [3196059601,1207959509,299630540,882999241,1752201667,1314151233,1986748359,3942453825,1039916999,3119751111,1169906628,2339813317,268433349,4294934473,2130690113,402603585,402651969,1207956033]
private def b14754 := child b14682 4194271 5
private def cb14754 := cv b14754 [3196059601,1207959509,1752201667,5297995722,10595991499,1314151233,10513210308,21026420677,1986748359,3942453825,16638672843,3119751111,2339813317,9662487492,1207956033,2147466691]
private def b14760 := child b14754 18874367 21
private def cb14760 := cv b14760 [137438953439,272730423257,448563642315,266218766287,528277864393,549688180685,272696870853,137438560203]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb14760 : Safe b14760 := vs b14760 (jn (vg cb14760 0 7 36 6390856749283701091598642495) (vg cb14760 7 1 88 2589020025602264185838629941691689264510323480995579938831595030303616993461913648479))
private def b15004 := child b14754 33554167 3
private def cb15004 := cv b15004 [3196059601,51136954325,38352715731,5297995722,10595991499,10513210308,21026420677,3942453825,16638672843,3119751111,25766633415,9662487492,12884800065,51539200451]
private def b15005 := child b15004 49938431 17
private def cb15005 := cv b15005 [137438953439,16638672843,25766633415,137438560203,68718933957,51539200451]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb15005 : Safe b15005 := vs b15005 (jn (vg cb15005 0 2 92 342192002554028189210562564741918119661789153170231401915387257516876368664566) (vg cb15005 2 4 24 1248338673730562800947))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb15004 : Safe b15004 := vs b15004 (jn (sg hb15005) (jn (vg cb15004 1 8 68 1848930093196193838920603954384468344541000556) (vg cb15004 9 5 84 29266767096833012541579836823957728579844062798074216834463)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb14754 : Safe b14754 := vs b14754 (jn (vg cb14754 0 1 5 19) (jn (sg hb14760) (jn (vg cb14754 2 12 60 550606585822414549596490650398104005183675763) (jn (vg cb14754 14 1 59 3746186641340738090174108973402053449082681670426230111) (sg hb15004)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb14682 : Safe b14682 := vs b14682 (jn (vg cb14682 0 12 71 3013783093839641188387709887406405992206295118849996) (jn (sg hb14754) (vg cb14682 13 5 96 152136571906889822712765990559394219849620359329599482031510067727492604)))
private def b15379 := child b14641 2096893 1
private def cb15379 := cv b15379 [1207959509,299630540,882999241,165562309,1314151233,1039916999,1169906628,268433349,1073739717,201326145,805206849]
private def b15383 := child b15379 2586911 5
private def cb15383 := cv b15383 [1039916999,268433349,2130690113,1073739717,201326145,805206849,662249154]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb15383 : Safe b15383 := vs b15383 (jn (vg cb15383 0 3 96 1226929368968182077771771321031043893539023504120488166864930591551227791) (vg cb15383 3 4 47 1373686921163820224470300685071))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb15379 : Safe b15379 := vs b15379 (jn (vg cb15379 0 3 3 0) (jn (sg hb15383) (jn (vg cb15379 4 5 31 5022571420405496) (vg cb15379 9 2 87 246040851027676515582881560337827330323435703362620360896265567))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb14641 : Safe b14641 := vs b14641 (jn (vg cb14641 0 4 40 1435967342952743565890412) (jn (sg hb14682) (jn (vg cb14641 5 1 9 35219) (jn (sg hb15379) (vg cb14641 7 1 1 1)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb14573 : Safe b14573 := vs b14573 (jn (vg cb14573 0 3 67 3391621033462692519001217415956874459299092863) (jn (sg hb14641) (vg cb14573 4 6 77 21499864053204042542417508916503075474752551783059156535)))
private def b15770 := child b14572 262111 5
private def cb15770 := cv b15770 [3196059601,1207959509,299630540,882999241,1752201667,1314151233,1986748359,1039916999,3119751111,1169906628,2339813317,268433349,2130690113,301951809,2415614916]
private def b15823 := child b15770 4194271 5
private def cb15823 := cv b15823 [3196059601,1207959509,1752201667,5297995722,10595991499,1314151233,10513210308,21026420677,1986748359,3942453825,16638672843,3119751111,2339813317,6441639879,2415614916,4831229893,2147466691]
private def b15919 := child b15823 33554167 3
private def cb15919 := cv b15919 [3196059601,38352715731,5297995722,10595991499,10513210308,21026420677,3942453825,16638672843,3119751111,6441639879,4831229893,12884800065]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb15919 : Safe b15919 := vs b15919 (jn (vg cb15919 0 7 93 2075610390505082092429755538421150160025903382419454541785020896356181203) (vg cb15919 7 5 62 115937237258044982269737134905774460565257239))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb15823 : Safe b15823 := vs b15823 (jn (vg cb15823 0 16 95 6281104216994792810514447995322195871359308386503921107458924184617283091) (sg hb15919))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb15770 : Safe b15770 := vs b15770 (jn (vg cb15770 0 11 52 46663222620569125787807719466444) (jn (sg hb15823) (vg cb15770 12 3 27 46312628191455689198)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb14572 : Safe b14572 := vs b14572 (jn (sg hb14573) (jn (vg cb14572 1 3 47 466626595855647667373768860399) (jn (sg hb15770) (vg cb14572 5 5 14 22613779))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb14571 : Safe b14571 := vs b14571 (jn (sg hb14572) (jn (vg cb14571 1 5 44 416405216577146561309405211) (vg cb14571 6 5 70 15830371420400317327785897168472530938661125883)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb14039 : Safe b14039 := vs b14039 (jn (sg hb14040) (jn (vg cb14039 1 6 45 205833502030215406248251825740) (jn (sg hb14571) (vg cb14039 8 4 17 6317517515))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb13416 : Safe b13416 := vs b13416 (jn (vg cb13416 0 1 6 23) (jn (sg hb13423) (jn (vg cb13416 2 4 40 47687150726454922592607910) (jn (sg hb13566) (jn (vg cb13416 7 1 1 0) (jn (sg hb14039) (vg cb13416 9 3 25 710741744959)))))))
private def b16275 := child b13415 7933 1
private def cb16275 := cv b16275 [8388561,3121095,12484553,4718541,1724610,6898628,4061635,12185027]
private def b16318 := child b16275 26947 2
private def cb16318 := cv b16318 [8388561,33554387,50331602,12484553,49938379,4718541,18874319,12185027,48740293]
private def b16319 := child b16318 131071 17
private def cb16319 := cv b16319 [33554387,50331602,12484553,49938379,18874319,64987079,12185027,48740293,62085826]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb16319 : Safe b16319 := vs b16319 (jn (vg cb16319 0 4 87 894012373491630697503801100905726081449912804944943289939381599) (vg cb16319 4 5 64 1623457329417986733005528055288272007507938852331))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb16318 : Safe b16318 := vs b16318 (jn (sg hb16319) (vg cb16318 1 8 33 725017811027603122204748))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb16275 : Safe b16275 := vs b16275 (jn (vg cb16275 0 4 42 19859394184073412549912806382) (jn (sg hb16318) (vg cb16275 5 3 38 95008686028873430139379)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb13415 : Safe b13415 := vs b13415 (jn (sg hb13416) (jn (vg cb13415 1 3 3 4) (jn (sg hb16275) (vg cb13415 5 2 8 90827))))
private def b16552 := child b15 7933 1
private def cb16552 := cv b16552 [524237,3121095,4718541,1170372,1769418,1755587,1724867,2587330,4061635]
private def b16553 := child b16552 8191 13
private def cb16553 := cv b16553 [8388561,3121095,12484553,4718541,1170372,1769418,1755587,9199559,1724867,2587330,7762114,4061635,12185027,1048385,12581315]
private def b16593 := child b16553 18287 4
private def cb16593 := cv b16593 [8388561,33554387,9199559,4061635,12185027,16775109,12581315,7022145,28088771]
private def b16594 := child b16593 131071 17
private def cb16594 := cv b16594 [33554387,50331602,9199559,12185027,48740293,16775109,12581315,28088771]
private def b16597 := child b16594 143743 7
private def cb16597 := cv b16597 [33554387,50331602,64987079,12185027,48740293,16775109,67100615,12581315,28088771,73596355]
private def b16656 := child b16597 262111 5
private def cb16656 := cv b16656 [33554387,50331602,64987079,48740293,28088771,73596355,33550145]
private def b16763 := child b16656 524221 1
private def cb16763 := cv b16763 [33554387,50331602,64987079,48740293,224710598,73596355]
private def b16764 := child b16763 524287 19
private def cb16764 := cv b16764 [50331602,64987079,48740293,299614152,224710598,268433349,73596355,441578436,67108673,201326145]
private def b16772 := child b16764 1015423 7
private def cb16772 := cv b16772 [299614152,224710598,268433349,73596355,441578436,67108673,201326145,519896515]
private def b16786 := child b16772 1149943 3
private def cb16786 := cv b16786 [299614152,224710598,268433349,1073739717,201326145,519896515,588770755,441578049]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb16786 : Safe b16786 := vs b16786 (jn (vg cb16786 0 5 71 4056478053510230936084415289439399368867566502820563) (vg cb16786 5 3 61 99399038070865424831571901639780340503))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb16772 : Safe b16772 := vs b16772 (jn (vg cb16772 0 3 13 2352655) (jn (sg hb16786) (vg cb16772 4 4 24 1252531523052583550)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb16764 : Safe b16764 := vs b16764 (jn (vg cb16764 0 1 7 1427) (jn (sg hb16772) (jn (vg cb16764 2 6 36 306797450797030285727411) (vg cb16764 8 2 96 4031635506241536830042462549881818822027939064798897037671378925744017636188539))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb16763 : Safe b16763 := vs b16763 (jn (sg hb16764) (vg cb16763 1 5 20 32490691123))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb16656 : Safe b16656 := vs b16656 (jn (vg cb16656 0 4 84 31444992819782396424101060650044943756578079818636639) (jn (vg cb16656 4 2 22 4885992155692659) (sg hb16763)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb16597 : Safe b16597 := vs b16597 (jn (vg cb16597 0 5 58 237888793994594090073418229051419773376985019) (jn (sg hb16656) (vg cb16597 6 4 78 496718852063470278246556706055975202335185829206220510)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb16594 : Safe b16594 := vs b16594 (jn (vg cb16594 0 2 2 0) (jn (sg hb16597) (vg cb16594 3 5 23 2205358872751)))
private def b17213 := child b16593 63463 3
private def cb17213 := cv b17213 [8388561,33554387,50331602,9199559,16775109,67100615,12581315,28088771,24369729]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb17213 : Safe b17213 := vs b17213 (jn (vg cb17213 0 4 58 7777607391094589140471178852834499409370445175) (vg cb17213 4 5 71 106483712072433373998866465583301736904818403071775289211))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb16593 : Safe b16593 := vs b16593 (jn (sg hb16594) (jn (vg cb16593 1 2 17 180884955774) (jn (sg hb17213) (vg cb16593 4 5 92 465663250715238670498498116435411297662324751547352459043154005275709))))
private def b17435 := child b16553 27647 10
private def cb17435 := cv b17435 [8388561,9199559,4061635,16775109,7077570]
private def b17438 := child b17435 63463 3
private def cb17438 := cv b17438 [8388561,9199559,16775109,7077570]
private def b17454 := child b17438 110587 2
private def cb17454 := cv b17454 [8388561,33554387,9199559,16775109,14155073]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb17454 : Safe b17454 := vs b17454 (jn (vg cb17454 0 2 85 72942084367916287828870178994921341181646518399464356167236027) (vg cb17454 2 3 36 3002507996054302614632501974967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb17438 : Safe b17438 := vs b17438 (jn (vg cb17438 0 3 15 10827984079) (sg hb17454))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb17435 : Safe b17435 := vs b17435 (jn (vg cb17435 0 2 2 5) (jn (sg hb17438) (vg cb17435 3 2 21 23240927147238)))
private def b17612 := child b16553 26951 3
private def cb17612 := cv b17612 [8388561,3121095,12484553,4718541,18874319,4061635,12185027,16775109,12581315]
private def b17623 := child b17612 48767 7
private def cb17623 := cv b17623 [8388561,33554387,4061635,12185027,16775109,12581315,41396675,18726465]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb17623 : Safe b17623 := vs b17623 (jn (vg cb17623 0 2 68 802915836819785724457405867528783436978650527) (jn (vg cb17623 2 2 95 944901994366935007844343768923946782124142720307687553066937600124976511) (vg cb17623 4 4 10 27)))
private def b17804 := child b17612 63463 3
private def cb17804 := cv b17804 [8388561,33554387,12484553,4718541,18874319,16775109,12581315,37744067,24369729]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb17804 : Safe b17804 := vs b17804 (jn (vg cb17804 0 3 94 2083681962363183074631172533622423906976824735961444767) (vg cb17804 3 6 39 2270142436585581874494963))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb17612 : Safe b17612 := vs b17612 (jn (vg cb17612 0 1 10 280983) (jn (sg hb17623) (jn (vg cb17612 2 3 7 4822) (jn (sg hb17804) (vg cb17612 6 3 3 0)))))
private def b18003 := child b16553 16381 1
private def cb18003 := cv b18003 [8388561,33554387,50331602,12484553,49938379,4718541,18874319,28311502,56180680,9199559,7762114,4061635,12185027,48740293,25161155,56612673]
private def b18004 := child b18003 131071 17
private def cb18004 := cv b18004 [33554387,50331602,12484553,49938379,18874319,28311502,56180680,9199559,73021891,110395337,64987079,12185027,48740293,25161155,56612673]
private def b18081 := child b18004 195071 9
private def cb18081 := cv b18081 [33554387,50331602,18874319,110395337,64987079,48740293,146220997,25161155]
private def b18082 := child b18081 524287 19
private def cb18082 := cv b18082 [50331602,110395337,64987079,48740293,146220997,268433349,67108673,201326145]
private def b18083 := child b18082 786431 18
private def cb18083 := cv b18083 [110395337,64987079,268433349,67108673,201326145]
private def b18085 := child b18083 1015423 7
private def cb18085 := cv b18085 [110395337,268433349,799010758,67108673,1073739717,201326145,603978946,519896515]
private def b18116 := child b18085 1048573 1
private def cb18116 := cv b18116 [1766326221,2147090379,4294934473,799010758,2397032390,603978946,1207957955,519896515,402651969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb18116 : Safe b18116 := vs b18116 (jn (vg cb18116 0 8 79 1041112939035908672139446559673555656489353832832212778503101013022) (vg cb18116 8 1 20 43515252413903))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb18085 : Safe b18085 := vs b18085 (jn (vg cb18085 0 3 30 343082888163123955) (jn (sg hb18116) (vg cb18085 4 4 7 30)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb18083 : Safe b18083 := vs b18083 (jn (vg cb18083 0 1 1 0) (jn (sg hb18085) (vg cb18083 2 3 12 2478)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb18082 : Safe b18082 := vs b18082 (jn (sg hb18083) (vg cb18082 1 7 63 60198206225916049936927545591135115))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb18081 : Safe b18081 := vs b18081 (jn (sg hb18082) (vg cb18081 1 7 66 102133988946359739368351351773944390427632773874383))
private def b18441 := child b18004 143743 7
private def cb18441 := cv b18441 [33554387,50331602,49938379,18874319,299630540,28311502,56180680,64987079,48740293,146220997,25161155,56612673,268433349,73596355]
private def b18442 := child b18441 524287 19
private def cb18442 := cv b18442 [50331602,49938379,299630540,56180680,449445835,64987079,48740293,146220997,798868545,56612673,268433349,73596355,441578436,67108673,201326145]
private def b18443 := child b18442 786431 18
private def cb18443 := cv b18443 [3196059601,1207959509,299630540,2339536841,2147090379,4260632517,798868545,3195474371,4830953417,268433349,4294934473,2130690113,441578436,1073739717,2415914435,4831828932,603978946,1207957955,3623873987]
private def b18491 := child b18443 4194271 5
private def cb18491 := cv b18491 [3196059601,8253366215,12477530061,2339536841,2147090379,4260632517,3195474371,4830953417,14020117186,2415914435,4831828932,19327328199,3623873987,14495496133,2147466691]
private def b18622 := child b18491 33554167 3
private def cb18622 := cv b18622 [3196059601,51136954325,38352715731,8253366215,12477530061,4260632517,3195474371,4830953417,66534642115,37386979269,56522047435,14020117186,51539509193,51136856770,4831828932,19327328199,3623873987,14495496133,12884800065,51539200451]
private def b18692 := child b18622 66572383 5
private def cb18692 := cv b18692 [137438953439,12477530061,56522047435,84783071178,145960091969,51539509193,206158036939,19327328199,154618625994,14495496133,68718933957,12884800065,51539200451,25563795009,76691385153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb18692 : Safe b18692 := vs b18692 (jn (vg cb18692 0 11 91 47887488357033438924328701704488479770257508434247254218595864118473844206) (jn (vg cb18692 11 2 34 5832798183558717068361956211) (vg cb18692 13 2 82 2190279828696958575617897540474861931624274753494423616010929893260671)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb18622 : Safe b18622 := vs b18622 (jn (vg cb18622 0 5 69 1000158915440659914711560080502172426775964892478323) (jn (sg hb18692) (jn (vg cb18622 6 9 90 162721369963669414195866608303721439509213867247829400233912927919745019) (vg cb18622 15 5 56 6726017968662356497210283015909579424095))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb18491 : Safe b18491 := vs b18491 (jn (vg cb18491 0 4 11 1541515) (jn (vg cb18491 4 1 95 3235449120734694810269087509703415816042639571146477392643340614508286901791) (jn (vg cb18491 5 9 24 1504515737802807) (sg hb18622))))
private def b19048 := child b18443 6899663 4
private def cb19048 := cv b19048 [3196059601,8253366215,2147090379,4260632517,798868545,3195474371,4294934473,2130690113,1073739717,603978946,1207957955,2649470529]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb19048 : Safe b19048 := vs b19048 (jn (vg cb19048 0 8 21 131809330268) (jn (vg cb19048 8 2 96 791592748844689419380087148180007922511540587440595203993642315463516639) (vg cb19048 10 2 9 692951)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb18443 : Safe b18443 := vs b18443 (jn (vg cb18443 0 9 47 46842415775078921007930833213486) (jn (sg hb18491) (jn (vg cb18443 10 2 2 0) (jn (sg hb19048) (vg cb18443 13 6 89 100037040783256396228332364975579699962107422377621951)))))
private def b19264 := child b18442 780287 11
private def cb19264 := cv b19264 [1207959509,2339536841,2147090379,268433349,4294934473,441578436,1073739717,2415914435,599260354]
private def b19268 := child b19264 4194271 5
private def cb19268 := cv b19268 [12477530061,2339536841,2147090379,4830953417,2415914435,4831828932,12784222152,2147466691]
private def b19325 := child b19268 33554167 3
private def cb19325 := cv b19325 [12477530061,66534642115,56522047435,84783071178,51539509193,12784222152,76705333193,68718933957,12884800065,51539200451]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb19325 : Safe b19325 := vs b19325 (jn (vg cb19325 0 5 36 1249098001803784076293417375) (jn (vg cb19325 5 3 75 460477068095892806724458793480093193995203161661038810143135) (vg cb19325 8 2 24 23832105754703452479)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb19268 : Safe b19268 := vs b19268 (jn (vg cb19268 0 7 56 571113531410104408083297750768685126505461) (sg hb19325))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb19264 : Safe b19264 := vs b19264 (jn (vg cb19264 0 3 3 0) (jn (sg hb19268) (vg cb19264 4 5 66 11919379352180781669340636911437164725005157358)))
private def b19549 := child b18442 1015423 7
private def cb19549 := cv b19549 [1207959509,299630540,449445835,2147090379,798868545,1811607494,268433349,2130690113,905962690,441578436,1987103171,1073739717,201326145,2415914435,519896515,2339534530]
private def b19583 := child b19549 4194271 5
private def cb19583 := cv b19583 [3196059601,1207959509,299630540,449445835,2147090379,798868545,3195474371,1811607494,441578436,1987103171,1073739717,2415914435,519896515,2339534530,2147466691]
private def b19669 := child b19583 6899663 4
private def cb19669 := cv b19669 [3196059601,1207959509,2147090379,4260632517,798868545,3195474371,4830953417,1073739717,2415914435,4831828932,519896515,2339534530,2147466691,2649470529]
private def b19782 := child b19669 8123383 3
private def cb19782 := cv b19782 [3196059601,1207959509,2147090379,4260632517,3195474371,4830953417,1073739717,2415914435,4831828932,2147466691,2649470529,10597882307]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb19782 : Safe b19782 := vs b19782 (jn (vg cb19782 0 2 10 31341255) (jn (vg cb19782 2 1 95 1288951902197936253128135830808773537381707912908090711738064069115) (vg cb19782 3 9 85 223996353966773173372947437948470491202640152361533073965963)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb19669 : Safe b19669 := vs b19669 (jn (vg cb19669 0 7 39 3470613334433099526758) (jn (vg cb19669 7 3 73 54265825725957132987975263431437669443203964319) (jn (sg hb19782) (vg cb19669 11 3 11 1311422))))
private def b20003 := child b19583 8123383 3
private def cb20003 := cv b20003 [3196059601,1207959509,2147090379,4260632517,798868545,3195474371,4830953417,1811607494,1987103171,1073739717,2415914435,4831828932,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb20003 : Safe b20003 := vs b20003 (jn (vg cb20003 0 9 51 932182390072457058903778748342) (vg cb20003 9 4 87 405645489792743698464152018149229293277933097816728682494399))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb19583 : Safe b19583 := vs b19583 (jn (vg cb19583 0 8 85 261714620978122807878684724812350059091236047436539001370558735655352366) (jn (sg hb19669) (jn (vg cb19583 9 3 19 4567870) (jn (sg hb20003) (vg cb19583 13 2 2 0)))))
private def b20190 := child b19549 3145721 1
private def cb20190 := cv b20190 [3196059601,1207959509,299630540,2147090379,4260632517,798868545,3195474371,4830953417,268433349,4294934473,2130690113,441578436,519896515,2339534530,2415913666]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb20190 : Safe b20190 := vs b20190 (jn (vg cb20190 0 11 85 48365606862045119660122765680909867098111973666275832020446106) (jn (vg cb20190 11 1 33 1249862498723966146943) (vg cb20190 12 3 68 203960044687500470675881544391657581971179371699615)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb19549 : Safe b19549 := vs b19549 (jn (vg cb19549 0 6 33 1182821574922692938150) (jn (sg hb19583) (jn (vg cb19549 7 5 46 452179543929525430306300) (jn (sg hb20190) (vg cb19549 13 3 22 158847329022)))))
private def b20399 := child b18442 761567 5
private def cb20399 := cv b20399 [3196059601,1207959509,299630540,2147090379,4260632517,798868545,3195474371,4830953417,268433349,4294934473,2130690113,441578436,1073739717,2415914435,4831828932,3119378374,292441665,584883394,1169766851]
private def b20491 := child b20399 6899663 4
private def cb20491 := cv b20491 [3196059601,2147090379,4260632517,798868545,3195474371,4294934473,2130690113,1073739717,3119378374,1169766851,2649470529,10597882307]
private def b20550 := child b20491 16777183 5
private def cb20550 := cv b20550 [3196059601,2147090379,4260632517,3195474371,4294934473,2130690113,25769607114,3119378374,18716270535,2649470529,10597882307,6442438209]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb20550 : Safe b20550 := vs b20550 (jn (vg cb20550 0 9 95 30218423139358112316122925343994265606991940539840671338772840621309) (vg cb20550 9 3 11 3252050155))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb20491 : Safe b20491 := vs b20491 (jn (vg cb20491 0 7 58 3250590502470207859689576603035250671130842336110) (jn (sg hb20550) (vg cb20491 8 4 36 414387700312830764787727227867)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb20399 : Safe b20399 := vs b20399 (jn (vg cb20399 0 11 91 111593808907144289298586888325084981913389152680031545090166) (jn (sg hb20491) (jn (vg cb20399 12 4 54 14538770013528302756219575065023) (jn (vg cb20399 16 2 90 428627068850421525863262373805688859817136645574687772845175905631) (vg cb20399 18 1 10 132059)))))
private def b20872 := child b18442 1149943 3
private def cb20872 := cv b20872 [1207959509,299630540,449445835,146220997,798868545,1811607494,268433349,905962690,1073739717,201326145,588770755,441578049]
private def b20882 := child b20872 2284703 5
private def cb20882 := cv b20882 [3196059601,2147090379,4260632517,798868545,3195474371,268433349,4294934473,2130690113,1073739717,588770755,441578049,2339535812,877325889]
private def b20909 := child b20882 9199543 3
private def cb20909 := cv b20909 [3196059601,2147090379,4260632517,798868545,3195474371,4294934473,2130690113,1073739717,2339535812,877325889,3532624449]
private def b20937 := child b20909 16777183 5
private def cb20937 := cv b20937 [3196059601,2147090379,4260632517,3195474371,4294934473,2130690113,2339535812,3532624449,6442438209]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb20937 : Safe b20937 := vs b20937 (jn (vg cb20937 0 6 73 99120627922865929509432946073816005527071775061600894) (vg cb20937 6 3 28 83539045474830857567))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb20909 : Safe b20909 := vs b20909 (jn (vg cb20909 0 7 27 2030942856317062950) (jn (sg hb20937) (vg cb20909 8 3 21 254238489294103)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb20882 : Safe b20882 := vs b20882 (jn (vg cb20882 0 9 26 706215558710984) (jn (sg hb20909) (vg cb20882 10 3 67 3451455840652388178519535562996609015240349602486957817151)))
private def b21129 := child b20872 4194271 5
private def cb21129 := cv b21129 [1207959509,299630540,449445835,2339536841,2147090379,798868545,1811607494,1073739717,2415914435,588770755,441578049,2649468610,2147466691]
private def b21131 := child b21129 4681727 12
private def cb21131 := cv b21131 [2147090379,1073739717,588770755,441578049,2147466691,4794088388]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb21131 : Safe b21131 := vs b21131 (jn (vg cb21131 0 3 81 542684573009322060872873744673457826549037178140043032509) (vg cb21131 3 3 28 81593185570284985626103))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb21129 : Safe b21129 := vs b21129 (jn (vg cb21129 0 1 1 1) (jn (sg hb21131) (vg cb21129 2 11 93 12671819834623829197273470901881917246354126065108912561)))
private def b21336 := child b20872 3145721 1
private def cb21336 := cv b21336 [3196059601,1207959509,299630540,2339536841,2147090379,798868545,3195474371,268433349,2130690113,588770755,441578049,2649468610,2415913666]
private def b21363 := child b21336 4194271 5
private def cb21363 := cv b21363 [3196059601,1207959509,8253366215,2339536841,2147090379,4260632517,798868545,3195474371,4830953417,588770755,2649468610,2415913666,2147466691]
private def b21446 := child b21363 9199543 3
private def cb21446 := cv b21446 [3196059601,38352715731,8253366215,12477530061,4260632517,3195474371,4830953417,12884873158,3532624449,14130497987,28260996036]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb21446 : Safe b21446 := vs b21446 (jn (vg cb21446 0 4 51 28506544452343805543969044323138570295925087) (jn (vg cb21446 4 1 79 4165644046697004940808923713936075974601140620889234973760902528319) (vg cb21446 5 6 87 3110674605324308645811271318484768754401816750461842072111740166510836031)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb21363 : Safe b21363 := vs b21363 (jn (vg cb21363 0 9 82 3639372686559880211162595678177630659975281679411802053475) (jn (sg hb21446) (vg cb21363 10 3 27 37432350487607342)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb21336 : Safe b21336 := vs b21336 (jn (vg cb21336 0 7 26 505061170046821964) (jn (sg hb21363) (vg cb21336 8 5 33 10326063955669950)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb20872 : Safe b20872 := vs b20872 (jn (vg cb20872 0 3 9 169638) (jn (sg hb20882) (jn (vg cb20872 4 2 2 0) (jn (sg hb21129) (jn (vg cb20872 7 2 2 0) (jn (sg hb21336) (vg cb20872 10 2 17 1222115711)))))))
private def b21742 := child b18442 1048573 1
private def cb21742 := cv b21742 [1207959509,299630540,449445835,146220997,2147090379,798868545,1811607494,268433349,2130690113,905962690,441578436,1987103171,402651969,1207956033]
private def b21792 := child b21742 4194271 5
private def cb21792 := cv b21792 [3196059601,1207959509,299630540,449445835,2339536841,2147090379,798868545,3195474371,1811607494,441578436,1987103171,402651969,1207956033,2147466691]
private def b21856 := child b21792 6291437 1
private def cb21856 := cv b21856 [3196059601,1207959509,2339536841,2147090379,4260632517,798868545,3195474371,4830953417,441578436,2147466691]
private def b21885 := child b21856 6899663 4
private def cb21885 := cv b21885 [3196059601,8253366215,12477530061,2147090379,4260632517,3195474371,2147466691,2649470529,10597882307]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb21885 : Safe b21885 := vs b21885 (jn (vg cb21885 0 6 83 150194013132000542410245631378228183736287661529483377640933811210744) (vg cb21885 6 3 38 181654185258968991112506751))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb21856 : Safe b21856 := vs b21856 (jn (vg cb21856 0 8 28 32514515222442982) (jn (sg hb21885) (vg cb21856 9 1 6 23)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb21792 : Safe b21792 := vs b21792 (jn (vg cb21792 0 11 63 18044209794017073732236218157275401254) (jn (sg hb21856) (vg cb21792 12 2 6 19)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb21742 : Safe b21742 := vs b21742 (jn (vg cb21742 0 7 49 192314262456933267635780390166906794654) (jn (sg hb21792) (vg cb21742 8 6 25 116557645052)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb18442 : Safe b18442 := vs b18442 (jn (sg hb18443) (jn (sg hb19264) (jn (vg cb18442 2 3 22 23551764413502285) (jn (sg hb19549) (jn (sg hb20399) (jn (vg cb18442 7 4 25 68409238101624023) (jn (sg hb20872) (jn (vg cb18442 12 1 1 0) (jn (sg hb21742) (vg cb18442 14 1 9 2451))))))))))
private def b22053 := child b18441 786431 18
private def cb22053 := cv b22053 [299630540,64987079,146220997,268433349,73596355,441578436]
private def b22055 := child b22053 1015423 7
private def cb22055 := cv b22055 [299630540,798868545,268433349,73596355,441578436,603978946,519896515]
private def b22066 := child b22055 1149943 3
private def cb22066 := cv b22066 [3196059601,1207959509,299630540,2147090379,798868545,3195474371,268433349,2130690113,603978946,1207957955,3623873987,519896515,2339534530,588770755,441578049,2649468610]
private def b22084 := child b22066 4194271 5
private def cb22084 := cv b22084 [3196059601,1207959509,2147090379,4260632517,798868545,3195474371,4830953417,1207957955,3623873987,2339534530,2649468610,10597874628,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb22084 : Safe b22084 := vs b22084 (jn (vg cb22084 0 10 96 242140748061809007486897782864442720529139125210652430684025920346710352677514979) (vg cb22084 10 3 24 781825264938489))
private def b22220 := child b22066 8123383 3
private def cb22220 := cv b22220 [3196059601,1207959509,2147090379,4260632517,798868545,3195474371,4830953417,4294934473,2130690113,603978946,1207957955,3623873987,588770755,2649468610]
private def b22263 := child b22220 9199543 3
private def cb22263 := cv b22263 [3196059601,1207959509,2147090379,4260632517,798868545,3195474371,4830953417,4294934473,2130690113,603978946,1207957955,3623873987,3532624449]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb22263 : Safe b22263 := vs b22263 (jn (vg cb22263 0 10 95 1108535407877540462418262530366993172726783388967914867377646324992667883) (vg cb22263 10 3 57 595171108868248886124822384899425284910216575))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb22220 : Safe b22220 := vs b22220 (jn (vg cb22220 0 12 42 38976945687012382343782554) (jn (sg hb22263) (vg cb22220 13 1 1 0)))
private def b22466 := child b22066 6899657 1
private def cb22466 := cv b22466 [3196059601,2147090379,4260632517,798868545,3195474371,4294934473,2130690113,603978946,1207957955,519896515]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb22466 : Safe b22466 := vs b22466 (jn (vg cb22466 0 9 24 38975267643926) (vg cb22466 9 1 73 44267447842084853020394504744786741585163957011958166879))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb22066 : Safe b22066 := vs b22066 (jn (vg cb22066 0 6 17 30412213852) (jn (sg hb22084) (jn (vg cb22066 7 4 15 19960446) (jn (sg hb22220) (jn (vg cb22066 12 2 49 318394760164799867538157540414) (jn (sg hb22466) (vg cb22066 15 1 1 0)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb22055 : Safe b22055 := vs b22055 (jn (vg cb22055 0 3 10 1276) (jn (sg hb22066) (vg cb22055 4 3 3 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb22053 : Safe b22053 := vs b22053 (jn (vg cb22053 0 1 1 0) (jn (sg hb22055) (vg cb22053 2 4 19 1545430268)))
private def b22587 := child b18441 780287 11
private def cb22587 := cv b22587 [50331602,64987079,146220997,268433349,73596355,441578436]
private def b22628 := child b22587 1015423 7
private def cb22628 := cv b22628 [268433349,73596355,441578436,599260354,519896515]
private def b22633 := child b22628 1149943 3
private def cb22633 := cv b22633 [1207959509,2147090379,268433349,599260354,519896515,2339534530,588770755,441578049,2649468610]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb22633 : Safe b22633 := vs b22633 (jn (vg cb22633 0 7 92 288925297664507169311083983594890143218983135216915065327938461185276) (vg cb22633 7 2 55 30417463357227103055034846813133020450099))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb22628 : Safe b22628 := vs b22628 (jn (vg cb22628 0 1 4 15) (jn (sg hb22633) (vg cb22628 2 3 3 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb22587 : Safe b22587 := vs b22587 (jn (vg cb22587 0 1 40 3414962223872445351576187) (jn (sg hb22628) (vg cb22587 2 4 12 7900)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb18441 : Safe b18441 := vs b18441 (jn (sg hb18442) (jn (sg hb22053) (jn (sg hb22587) (jn (vg cb18441 3 3 74 14249804848260358224661291582863979778049188166550975) (jn (vg cb18441 6 2 51 2207671104099872220460986263902703) (jn (vg cb18441 8 2 74 713633068579527213821180085745302567762232269471039) (vg cb18441 10 4 77 15533881607195717711579008837491407723761678525356153620269675419)))))))
private def b23075 := child b18004 190391 3
private def cb23075 := cv b23075 [33554387,50331602,12484553,49938379,18874319,73021891,110395337,164299329,25161155,146220226]
private def b23076 := child b23075 524287 19
private def cb23076 := cv b23076 [50331602,49938379,299630540,73021891,110395337,164299329,268433349,146220226,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb23076 : Safe b23076 := vs b23076 (jn (vg cb23076 0 8 87 417464158351953733141372361344695932874860262445216916948110687) (vg cb23076 8 2 23 2113777730812255))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb23075 : Safe b23075 := vs b23075 (jn (sg hb23076) (jn (vg cb23075 1 7 64 10976145782949983344355032859668612155623087999517043) (vg cb23075 8 2 37 2945472294534865828670933036351)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb18004 : Safe b18004 := vs b18004 (jn (vg cb18004 0 2 76 27210025242041971354972891872661359943632055743) (jn (sg hb18081) (jn (vg cb18004 3 4 77 3897647066990145859151719382986443840122290739721745922750) (jn (sg hb18441) (jn (vg cb18004 8 3 3 0) (jn (sg hb23075) (vg cb18004 12 3 93 16326351515934492465730108380691087559717998028344682067129597)))))))
private def b23399 := child b18003 73727 13
private def cb23399 := cv b23399 [33554387,50331602,49938379,73021891,110395337,64987079,48740293,25161155]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb23399 : Safe b23399 := vs b23399 (jn (vg cb23399 0 2 96 35436055376266496146689978115002607614632591349264833285714536422058777558399) (vg cb23399 2 6 15 43270149794573))
private def b23520 := child b18003 143743 7
private def cb23520 := cv b23520 [33554387,50331602,12484553,49938379,18874319,28311502,56180680,64987079,12185027,48740293,25161155,56612673,73596355]
private def b23548 := child b23520 195071 9
private def cb23548 := cv b23548 [33554387,50331602,18874319,64987079,48740293,146220997,25161155,73596355]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb23548 : Safe b23548 := vs b23548 (jn (vg cb23548 0 2 94 2594820182754086926519428458716612150337312509730206429072703) (vg cb23548 2 6 65 20056866325777275884517256943020715985804415858710630767))
private def b23750 := child b23520 190391 3
private def cb23750 := cv b23750 [33554387,50331602,12484553,49938379,18874319,25161155,73596355,146220226]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb23750 : Safe b23750 := vs b23750 (jn (vg cb23750 0 5 80 3416942824194528251309993271639317327271012998129409659) (vg cb23750 5 3 35 1372376815526981982361481876056055))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb23520 : Safe b23520 := vs b23520 (jn (vg cb23520 0 2 27 167449576790871391) (jn (sg hb23548) (jn (vg cb23520 3 5 42 24665776413646022947721487928077048446) (jn (sg hb23750) (vg cb23520 9 4 40 1476452385262435359237334061046)))))
private def b23949 := child b18003 63463 3
private def cb23949 := cv b23949 [33554387,50331602,49938379,299630540,28311502,56180680,449445835,73021891,110395337,438131652,164299329,56612673,73109313]
private def b23950 := child b23949 524287 19
private def cb23950 := cv b23950 [3196059601,1207959509,299630540,449445835,1766326221,438131652,1752526790,164299329,985796290,2147090379,798868545,3195474371,1811607494,877312451,1073739717,201326145,2415914435]
private def b24019 := child b23950 3145721 1
private def cb24019 := cv b24019 [3196059601,1207959509,1766326221,7065305039,1752526790,3505053639,2147090379,4260632517,3195474371,4830953417,6189927106,9284890689,12884873158,2415913666]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24019 : Safe b24019 := vs b24019 (jn (vg cb24019 0 4 85 157157641885378689606928411570886537144127878820080089041719193123317967243) (vg cb24019 4 10 92 37492701867716034421711641015350828248567551976844525023492952889255357175))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb23950 : Safe b23950 := vs b23950 (jn (vg cb23950 0 15 68 578204686882027681337978131886426758554) (jn (sg hb24019) (vg cb23950 16 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb23949 : Safe b23949 := vs b23949 (jn (sg hb23950) (vg cb23949 1 12 82 93774195944020976289949077409003969155643012060221652709165243234655))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb18003 : Safe b18003 := vs b18003 (jn (sg hb18004) (jn (vg cb18003 1 4 18 53479916) (jn (sg hb23399) (jn (vg cb18003 6 3 9 2107) (jn (sg hb23520) (jn (vg cb18003 10 1 43 14939572572775183536856528801395) (jn (sg hb23949) (vg cb18003 12 4 34 26545952479268326719))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb16553 : Safe b16553 := vs b16553 (jn (vg cb16553 0 4 39 2077921344567749908572798) (jn (sg hb16593) (jn (sg hb17435) (jn (vg cb16553 6 2 15 2776231731) (jn (sg hb17612) (jn (vg cb16553 9 4 62 1654431283825232891251395918980636792763) (jn (sg hb18003) (vg cb16553 14 1 1 0))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb16552 : Safe b16552 := vs b16552 (jn (sg hb16553) (vg cb16552 1 8 10 21676))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb15 : Safe b15 := vs b15 (jn (vg cb15 0 1 52 1715509647200164837486174036325740927) (jn (sg hb68) (jn (vg cb15 2 4 12 18779994) (jn (sg hb13293) (jn (vg cb15 7 1 1 0) (jn (sg hb13415) (jn (vg cb15 9 2 2 0) (jn (sg hb16552) (vg cb15 12 1 1 0)))))))))
private def b24339 := child b2 6143 11
private def cb24339 := cv b24339 [524237,503873,761799,1170372,431169,1724867,1572546,2358849]
private def b24377 := child b24339 7873 1
private def cb24377 := cv b24377 [524237,1724867,2587330,1572546,2358849,3023169]
private def b24378 := child b24377 8191 13
private def cb24378 := cv b24378 [4718541,1724867,2587330,1572546,2358849,4030915,3023169,1048385]
private def b24394 := child b24378 16381 1
private def cb24394 := cv b24394 [8388561,4718541,9199559,1724867,2587330,1572546,2358849,7076673,4030915,3023169]
private def b24405 := child b24394 24571 2
private def cb24405 := cv b24405 [8388561,4718541,9199559,1724867,2587330,4030915,3023169]
private def b24409 := child b24405 26951 3
private def cb24409 := cv b24409 [8388561,4030915,3023169,25161155]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24409 : Safe b24409 := vs b24409 (jn (vg cb24409 0 1 4 15) (jn (vg cb24409 1 1 94 893373099290913576800562689094950702095026878441860424630074615698270203) (vg cb24409 2 2 5 47)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24405 : Safe b24405 := vs b24405 (jn (vg cb24405 0 3 3 5) (jn (sg hb24409) (vg cb24405 4 3 18 18372479772621)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24394 : Safe b24394 := vs b24394 (jn (vg cb24394 0 5 10 604824) (jn (sg hb24405) (vg cb24394 6 4 10 184979)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24378 : Safe b24378 := vs b24378 (jn (vg cb24378 0 7 15 11025778) (sg hb24394))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24377 : Safe b24377 := vs b24377 (jn (sg hb24378) (vg cb24377 1 5 5 4))
private def b24548 := child b24339 6737 1
private def cb24548 := cv b24548 [524237,503873,3121095,761799,1572546,2358849,1724610]
private def b24549 := child b24548 8191 13
private def cb24549 := cv b24549 [4063179,3121095,761799,6094794,1572546,2358849,1724610,6898628,1048385]
private def b24552 := child b24549 11903 7
private def cb24552 := cv b24552 [8388561,1572546,1724610,6898628,1048385]
private def b24554 := child b24552 24571 2
private def cb24554 := cv b24554 [8388561,33554387,6898628,16775109]
private def b24566 := child b24554 107791 4
private def cb24566 := cv b24566 [8388561,33554387,16775109,67100615,50321349]
private def b24567 := child b24566 131071 17
private def cb24567 := cv b24567 [33554387,16775109,67100615,195018696,50321349]
private def b24568 := child b24567 524287 19
private def cb24568 := cv b24568 [67100615,195018696,50321349,399426113,268433349,67108673]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24568 : Safe b24568 := vs b24568 (jn (vg cb24568 0 2 88 110159379244840811029099826005334550544326884400524239973478292791) (vg cb24568 2 4 61 106641112897422729165195185191242975264368714600183))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24567 : Safe b24567 := vs b24567 (jn (sg hb24568) (vg cb24567 1 4 30 42345720309479157907059))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24566 : Safe b24566 := vs b24566 (jn (sg hb24567) (vg cb24566 1 4 12 44543165))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24554 : Safe b24554 := vs b24554 (jn (vg cb24554 0 2 11 707539) (jn (sg hb24566) (vg cb24554 3 1 1 1)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24552 : Safe b24552 := vs b24552 (jn (vg cb24552 0 1 1 0) (jn (sg hb24554) (vg cb24552 2 3 13 42175727983)))
private def b24800 := child b24549 16381 1
private def cb24800 := cv b24800 [8388561,4063179,3121095,6094794,1572546,2358849,1724610,6898628]
private def b24808 := child b24800 24571 2
private def cb24808 := cv b24808 [8388561,4063179,16252877,3121095,12484553,6094794,1724610,6898628]
private def b24921 := child b24808 26947 2
private def cb24921 := cv b24921 [33554387,16252877,50331602,12484553,49938379,48377798,25161155,50321349]
private def b24946 := child b24921 253951 13
private def cb24946 := cv b24946 [33554387,50331602,49938379,25161155,50321349,301928390,165562309,32505665,195034306]
private def b24947 := child b24946 524287 19
private def cb24947 := cv b24947 [50331602,49938379,798868545,50321349,399426113,301928390,603856839,882999241,165562309,520091589,195034306,780137412,67108673,201326145]
private def b24996 := child b24947 1048573 1
private def cb24996 := cv b24996 [3196059601,2147090379,798868545,3195474371,399426113,301928390,603856839,882999241,1752201667,1314151233,520091589,2080366535,195034306,780137412,402651969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24996 : Safe b24996 := vs b24996 (jn (vg cb24996 0 10 81 452780364607704484685685469015417611961642349602754350106774775780) (jn (vg cb24996 10 4 90 2503375398827008246578451847838263047703572384576001826508541248273374400727487) (vg cb24996 14 1 33 2156902093597443477575579)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24947 : Safe b24947 := vs b24947 (jn (vg cb24947 0 12 48 177579277233375281034643734311047412331) (jn (sg hb24996) (vg cb24947 13 1 4 15)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24946 : Safe b24946 := vs b24946 (jn (sg hb24947) (vg cb24946 1 8 27 6073017379217035))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24921 : Safe b24921 := vs b24921 (jn (vg cb24921 0 1 24 13003830846998937967967) (jn (sg hb24946) (vg cb24921 2 6 43 115052520763245717838418413478165757357)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24808 : Safe b24808 := vs b24808 (jn (vg cb24808 0 3 39 9610890410815534626575) (jn (vg cb24808 3 3 73 112352014336376037926509276617394168554832580954538487) (jn (sg hb24921) (vg cb24808 7 1 12 4749939))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24800 : Safe b24800 := vs b24800 (jn (vg cb24800 0 4 7 1310) (jn (sg hb24808) (jn (vg cb24800 5 1 6 21199) (vg cb24800 6 2 96 1030302596862165745055435645649446788662046477648824444975601599593915891007))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24549 : Safe b24549 := vs b24549 (jn (vg cb24549 0 2 2 0) (jn (sg hb24552) (jn (vg cb24549 3 5 26 18391189271222) (sg hb24800))))
private def b25389 := child b24548 7873 1
private def cb25389 := cv b25389 [524237,1572546,2358849,1724610,4030915,3023169]
private def b25390 := child b25389 8191 13
private def cb25390 := cv b25390 [8388561,33554387,6898628,4030915,16775109,12581315]
private def b25441 := child b25390 107791 4
private def cb25441 := cv b25441 [8388561,33554387,50331602,16775109,67100615,12581315,82783426]
private def b25442 := child b25441 131071 17
private def cb25442 := cv b25442 [33554387,50331602,100646856,150970311,67100615,82783426,268433349]
private def b25443 := child b25442 524287 19
private def cb25443 := cv b25443 [1610350540,6441402318,1031929803,3095789515,883023815,4294934473,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb25443 : Safe b25443 := vs b25443 (jn (vg cb25443 0 4 47 429402634687229917033617237341963) (jn (vg cb25443 4 2 94 62400311595641347375432622483735655110896798173831938250674950883151774072706229755) (vg cb25443 6 1 14 170116855)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb25442 : Safe b25442 := vs b25442 (jn (sg hb25443) (jn (vg cb25442 1 3 14 10041341427) (jn (vg cb25442 4 1 95 17118128471027215506113692136326835972080697925784929779652644902336577970826559) (vg cb25442 5 2 5 47))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb25441 : Safe b25441 := vs b25441 (jn (sg hb25442) (vg cb25441 1 6 63 59988459105059197178608373724884552656052535))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb25390 : Safe b25390 := vs b25390 (jn (vg cb25390 0 2 50 1267726612566595784087866802807) (jn (sg hb25441) (vg cb25390 3 3 62 1869759990239656575819033174713793838453336898879)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb25389 : Safe b25389 := vs b25389 (jn (sg hb25390) (vg cb25389 1 5 15 24775155))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24548 : Safe b24548 := vs b24548 (jn (sg hb24549) (jn (sg hb25389) (vg cb24548 2 5 5 10)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb24339 : Safe b24339 := vs b24339 (jn (vg cb24339 0 1 37 10989691000892438891772255) (jn (sg hb24377) (jn (vg cb24339 2 2 2 5) (jn (sg hb24548) (vg cb24339 5 3 3 0)))))
private def b25863 := child b2 4463 4
private def cb25863 := cv b25863 [524237,393163,431169,1724867,1142466,1713729]
private def b25878 := child b25863 6143 11
private def cb25878 := cv b25878 [524237,1142466,1572546]
private def b25879 := child b25878 8191 13
private def cb25879 := cv b25879 [8388561,9199559,1142466,1572546,1048385]
private def b25882 := child b25879 17851 2
private def cb25882 := cv b25882 [8388561,33554387,9199559,16775109,36558789]
private def b25883 := child b25882 131071 17
private def cb25883 := cv b25883 [33554387,73021891,100646856,16775109,67100615,36558789]
private def b25962 := child b25883 262111 5
private def cb25962 := cv b25962 [33554387,73021891,100646856,199721154,36558789,268433349,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb25962 : Safe b25962 := vs b25962 (jn (vg cb25962 0 6 91 317846874964062468959914362846246431722926170436823312556530036736237429187876989388411) (vg cb25962 6 1 11 1765459443))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb25883 : Safe b25883 := vs b25883 (jn (vg cb25883 0 3 78 1653382916171650268651072802747309094539875698595905855339291) (jn (sg hb25962) (vg cb25883 4 2 6 550)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb25882 : Safe b25882 := vs b25882 (jn (sg hb25883) (jn (vg cb25882 1 2 94 279405009459013685946818841107760364672911298310620966467653018214367589878) (vg cb25882 3 2 18 577037875)))
private def b26183 := child b25879 24571 2
private def cb26183 := cv b26183 [8388561,9199559,18280390,16775109]
private def b26184 := child b26183 131071 17
private def cb26184 := cv b26184 [33554387,9199559,18280390,16775109]
private def b26186 := child b26184 143743 7
private def cb26186 := cv b26186 [33554387,18280390,16775109,67100615,50321349]
private def b26203 := child b26186 262111 5
private def cb26203 := cv b26203 [33554387,18280390,50321349,73596355,33550145]
private def b26205 := child b26203 285631 6
private def cb26205 := cv b26205 [33554387,50321349,73596355,33550145,36560705]
private def b26228 := child b26205 524221 1
private def cb26228 := cv b26228 [33554387,50321349,73596355,36560705,146243011]
private def b26229 := child b26228 524287 19
private def cb26229 := cv b26229 [50321349,268433349,73596355,36560705,146243011,67108673]
private def b26252 := child b26229 571261 1
private def cb26252 := cv b26252 [50321349,399426113,268433349,73596355,67108673,292485571]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26252 : Safe b26252 := vs b26252 (jn (vg cb26252 0 4 38 3288652215576085614414697249203) (vg cb26252 4 2 63 41738102309258338569281043718273135321448520604563))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26229 : Safe b26229 := vs b26229 (jn (vg cb26229 0 3 22 9310311937938387) (jn (sg hb26252) (vg cb26229 4 2 5 158)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26228 : Safe b26228 := vs b26228 (jn (sg hb26229) (vg cb26228 1 4 9 20313))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26205 : Safe b26205 := vs b26205 (jn (vg cb26205 0 3 22 90716049666871) (jn (sg hb26228) (vg cb26205 4 1 1 1)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26203 : Safe b26203 := vs b26203 (jn (vg cb26203 0 1 1 1) (jn (sg hb26205) (vg cb26203 2 3 6 188)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26186 : Safe b26186 := vs b26186 (jn (vg cb26186 0 2 16 1079192541) (jn (sg hb26203) (vg cb26186 3 2 2 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26184 : Safe b26184 := vs b26184 (jn (vg cb26184 0 1 1 0) (jn (sg hb26186) (vg cb26184 2 2 10 18854)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26183 : Safe b26183 := vs b26183 (jn (sg hb26184) (vg cb26183 1 3 9 20303))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb25879 : Safe b25879 := vs b25879 (jn (vg cb25879 0 2 2 0) (jn (sg hb25882) (jn (sg hb26183) (vg cb25879 4 1 82 12069599436400877821209318119583968436386397865644809655922423))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb25878 : Safe b25878 := vs b25878 (jn (sg hb25879) (vg cb25878 1 2 2 5))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb25863 : Safe b25863 := vs b25863 (jn (vg cb25863 0 1 14 1388938647) (jn (sg hb25878) (vg cb25863 2 4 83 129635519741878254078897992550539399071362077330525361877777135)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb2 : Safe b2 := vs b2 (jn (vg cb2 0 1 12 33836351) (jn (sg hb15) (jn (vg cb2 2 1 13 312047) (jn (sg hb24339) (jn (vg cb2 4 2 2 1) (jn (sg hb25863) (vg cb2 7 7 47 184174184474179962127865214522603)))))))
private def b26610 := child b0 991 5
private def cb26610 := cv b26610 [524237,393163,215746,863172,1294787,1170372,442312,1769418,971073,1942210,438849,1755587,507331,1141569]
private def b26638 := child b26610 6143 11
private def cb26638 := cv b26638 [524237,863172,3121095,1294787,1170372,507331,1141569,1572546,2358849]
private def b26639 := child b26638 8191 13
private def cb26639 := cv b26639 [863172,3452870,3121095,4718541,1294787,1170372,1141569,1572546,2358849,1048385]
private def b26640 := child b26639 13487 4
private def cb26640 := cv b26640 [8388561,3121095,1572546,2358849,1048385]
private def b26650 := child b26640 16381 1
private def cb26650 := cv b26650 [8388561,3121095,12484553,12177350,1572546,2358849]
private def b26695 := child b26650 36857 1
private def cb26695 := cv b26695 [8388561,33554387,37741508]
private def b26696 := child b26695 131071 17
private def cb26696 := cv b26696 [33554387,129892299,37741508]
private def b26697 := child b26696 524287 19
private def cb26697 := cv b26697 [129892299,220970952,37741508,268433349,67108673]
private def b26700 := child b26697 589711 4
private def cb26700 := cv b26700 [129892299,220970952,268433349,67108673,75482945]
private def b26704 := child b26700 1048573 1
private def cb26704 := cv b26704 [129892299,220970952,268433349,75482945]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26704 : Safe b26704 := vs b26704 (vg cb26704 0 4 96 822125625782970764276787119928225037131188990379786401523867201480997825202836747252542699)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26700 : Safe b26700 := vs b26700 (jn (vg cb26700 0 3 3 1) (jn (sg hb26704) (vg cb26700 4 1 63 258217191275428631379855977083733938118623901494899)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26697 : Safe b26697 := vs b26697 (jn (vg cb26697 0 2 2 0) (jn (sg hb26700) (vg cb26697 3 2 2 2)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26696 : Safe b26696 := vs b26696 (jn (sg hb26697) (vg cb26696 1 2 5 286))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26695 : Safe b26695 := vs b26695 (jn (sg hb26696) (vg cb26695 1 2 2 1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26650 : Safe b26650 := vs b26650 (jn (vg cb26650 0 5 44 42524569070139718537190633890323) (sg hb26695))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26640 : Safe b26640 := vs b26640 (jn (vg cb26640 0 4 9 17116) (sg hb26650))
private def b26890 := child b26639 16381 1
private def cb26890 := cv b26890 [8388561,3452870,6905799,3121095,4718541,1294787,1170372,1141569,1572546,2358849,7076673]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26890 : Safe b26890 := vs b26890 (jn (vg cb26890 0 9 95 78429940243659542275923430666985976857014854109544249825539655601934) (vg cb26890 9 2 6 83))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26639 : Safe b26639 := vs b26639 (jn (sg hb26640) (jn (vg cb26639 1 8 17 1097905576) (sg hb26890)))
private def b26999 := child b26638 7927 3
private def cb26999 := cv b26999 [524237,863172,3452870,3121095,4718541,1294787,1170372,1572546,2358849]
private def b27000 := child b26999 8191 13
private def cb27000 := cv b27000 [8388561,3452870,6905799,3121095,12484553,4718541,18874319,1294787,20717511,1572546,2358849,7076673,16775109,12581315]
private def b27030 := child b27000 48767 7
private def cb27030 := cv b27030 [8388561,33554387,3452870,6905799,16775109,12581315,18726465]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb27030 : Safe b27030 := vs b27030 (jn (vg cb27030 0 2 12 35735) (jn (vg cb27030 2 1 95 640041134286741455886975909789176931837842001751916136635982317784639622664937203) (vg cb27030 3 4 30 1301592079897246323)))
private def b27179 := child b27000 24571 2
private def cb27179 := cv b27179 [8388561,33554387,36543428,50331602,55246794,12484553,49938379,54815171,18874319,20717511,97406918,36527555,16775109,67100615,12581315,37744067,50321349,113223107]
private def b27180 := child b27179 131071 17
private def cb27180 := cv b27180 [50331602,55246794,49938379,54815171,219260869,662962124,299630540,128861249,97406918,855354945,386583873,67100615,50321349,399426113,301928390,603856839,113223107,268433349]
private def b27181 := child b27180 786431 18
private def cb27181 := cv b27181 [3196059601,3508174793,7016349642,855354945,3421419971,386583873,3092671428,1767683266,1597834691,399426113,603856839,4294934473,2130690113,603978946,1207957955]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb27181 : Safe b27181 := vs b27181 (jn (vg cb27181 0 10 90 277688027562048280190984661894840493471331028003601196730682073630434424) (vg cb27181 10 5 25 509837136273458579))
private def b27297 := child b27180 863231 10
private def cb27297 := cv b27297 [3196059601,386583873,3092671428,1597834691,399426113,301928390,603856839,268433349,2130690113,220987074,3535794118]
private def b27318 := child b27297 4194271 5
private def cb27318 := cv b27318 [3196059601,8247123911,3092671428,1597834691,8311047233,9661710283,19323420620,3535794118,2147466691]
private def b27339 := child b27318 33554167 3
private def cb27339 := cv b27339 [3196059601,8247123911,32988495817,3092671428,8311047233,9661710283,19323420620,3535794118,12884800065]
private def b27368 := child b27339 55246783 6
private def cb27368 := cv b27368 [51136954325,8247123911,32988495817,103066632144,8311047233,132976756677,9661710283,19323420620,76689825735,68718933957,12884800065,51539200451]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb27368 : Safe b27368 := vs b27368 (jn (vg cb27368 0 10 84 4223822351809489244281499742001039538624187437373767805596389228548212945853) (vg cb27368 10 2 14 712603052855))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb27339 : Safe b27339 := vs b27339 (jn (vg cb27339 0 7 28 507575999446830227) (jn (sg hb27368) (vg cb27339 8 1 2 7)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb27318 : Safe b27318 := vs b27318 (jn (vg cb27318 0 8 20 328941219785163) (sg hb27339))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb27297 : Safe b27297 := vs b27297 (jn (vg cb27297 0 7 20 131253594466) (jn (sg hb27318) (vg cb27297 8 3 51 181846700371942550114035043062070309822)))
private def b27629 := child b27180 1048447 7
private def cb27629 := cv b27629 [219260869,1207959509,662962124,299630540,128861249,855354945,386583873,399426113,301928390,603856839,1811570631,268433349,2130690113,134201153,402603585]
private def b27644 := child b27629 2013457 1
private def cb27644 := cv b27644 [137438953439,56572772308,84859158483,339436634069,154587365327,84841893830,169683787719,57970261964,25769607114,42429255489,25766633415,65976958921,49482719175,296896315336]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb27644 : Safe b27644 := vs b27644 (jn (vg cb27644 0 8 53 466496289360955555554341221691432657573614035) (jn (vg cb27644 8 2 56 14192008905134735718175428765311894481860860711321338656455999) (jn (vg cb27644 10 2 95 2464288318587944524378278100528122608385185314183021711969726416316577733572886469028393097035071) (vg cb27644 12 2 23 94970683228240507))))
private def b27904 := child b27629 4194271 5
private def cb27904 := cv b27904 [3196059601,3508174793,1207959509,662962124,299630540,855354945,3421419971,386583873,3092671428,399426113,301928390,603856839,1811570631,402603585,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb27904 : Safe b27904 := vs b27904 (jn (vg cb27904 0 10 79 9098099613051028439677518929004034489669364071111524996652) (jn (vg cb27904 10 3 77 84997328843512886236977614069080701194815022244579358575967) (vg cb27904 13 2 22 5707288005543327)))
private def b28084 := child b27629 2096893 1
private def cb28084 := cv b28084 [3196059601,51136954325,3508174793,7016349642,56130797517,38352715731,36495146952,8247123911,32988495817,3421419971,3092671428,18556028869,37112057798,9661710283,19323420620,10605236675,4294934473,25769607114,42429255489,34087092545]
private def b28274 := child b28084 67108351 9
private def cb28274 := cv b28274 [137438953439,56572772308,51136954325,56130797517,84859158483,38352715731,36495146952,8247123911,32988495817,82114080710,18556028869,37112057798,74224115655,9661710283,19323420620,154587365327,10605236675,84841893830,76689825735,57970261964,34087092545,34359475651,51539213506]
private def b28442 := child b28274 301928447 12
private def cb28442 := cv b28442 [137438953439,56572772308,51136954325,56130797517,36495146952,32988495817,34087092545,206132969417,204522555586,34359475651,51539213506]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb28442 : Safe b28442 := vs b28442 (jn (vg cb28442 0 6 63 489155530919865729441522822558875380319865873411166) (jn (vg cb28442 6 3 76 118783376190830885974853763529632071663998857407203617440985467) (vg cb28442 9 2 81 79211158068803233246014391681380083876903582905388538916813355965855)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb28274 : Safe b28274 := vs b28274 (jn (vg cb28274 0 10 95 470809529178341911154551518947397086975983341844893968873567774) (jn (vg cb28274 10 4 72 1361678991473616483898409561350241710317170552181840882123) (jn (sg hb28442) (jn (vg cb28274 15 6 76 918402775781700517439272006542484431070780108808953510526) (vg cb28274 21 2 56 1500281825041653076040110852594303)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb28084 : Safe b28084 := vs b28084 (jn (vg cb28084 0 9 80 15184591236275532016948893841625602371185133481902711710825364831) (jn (vg cb28084 9 5 96 29960321276924715090536903556624546534759397534442283793945847879656645741337055) (jn (vg cb28084 14 2 13 19267903) (jn (sg hb28274) (vg cb28084 17 3 3 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb27629 : Safe b27629 := vs b27629 (jn (vg cb27629 0 4 14 224097024371) (jn (sg hb27644) (jn (vg cb27629 5 6 32 106661781283594413315773) (jn (sg hb27904) (jn (vg cb27629 12 1 1 0) (jn (sg hb28084) (vg cb27629 14 1 8 5719)))))))
private def b28806 := child b27180 786271 5
private def cb28806 := cv b28806 [3196059601,3508174793,7016349642,1207959509,662962124,855354945,3421419971,386583873,3092671428,1767683266,1597834691,4294934473,2130690113,2415424452,905784129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb28806 : Safe b28806 := vs b28806 (jn (vg cb28806 0 10 96 589385570935851569771476510077421147591356298865051827280356619089321089587384) (vg cb28806 10 5 21 972280376463))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb27180 : Safe b27180 := vs b27180 (jn (sg hb27181) (jn (sg hb27297) (jn (vg cb27180 2 6 59 24210695666856940737076235295568920157755) (jn (vg cb27180 8 3 50 189145584995013147398692551195454983803) (jn (sg hb27629) (jn (sg hb28806) (vg cb27180 13 5 20 774741455132182)))))))
private def b28944 := child b27179 524287 19
private def cb28944 := cv b28944 [36543428,50331602,55246794,49938379,54815171,128861249,97406918,36527555,67100615,37744067,50321349,113223107,67108673]
private def b29171 := child b28944 786271 5
private def cb29171 := cv b29171 [50331602,55246794,54815171,128861249,97406918,67100615,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb29171 : Safe b29171 := vs b29171 (jn (vg cb29171 0 6 93 437993563146453775567490451763805749850188214815396992339295) (vg cb29171 6 2 5 15))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb28944 : Safe b28944 := vs b28944 (jn (vg cb28944 0 1 86 67599155060497048210380982074310219941260299622887374409055) (jn (vg cb28944 1 6 93 32867515786114462183038656082492694627592450437690122521919) (jn (vg cb28944 7 3 47 12207489581871422739568618297554551) (jn (sg hb29171) (vg cb28944 11 2 5 30)))))
private def b29296 := child b27179 195071 9
private def cb29296 := cv b29296 [33554387,50331602,55246794,97406918,16775109,67100615,50321349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb29296 : Safe b29296 := vs b29296 (jn (vg cb29296 0 5 93 62204718554386663647788503154689890802456824715351903129523363234004741471) (vg cb29296 5 2 29 13038351047342753116943))
private def b29490 := child b27179 262111 5
private def cb29490 := cv b29490 [33554387,36543428,50331602,55246794,49938379,54815171,18874319,20717511,128861249,97406918,36527555,50321349,113223107,33550145]
private def b29491 := child b29490 524287 19
private def cb29491 := cv b29491 [36543428,50331602,55246794,49938379,54815171,219260869,299630540,128861249,97406918,36527555,50321349,301928390,113223107,301951809,67108673,201326145]
private def b29706 := child b29491 786271 5
private def cb29706 := cv b29706 [50331602,55246794,54815171,219260869,299630540,128861249,97406918,386583873,301951809,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb29706 : Safe b29706 := vs b29706 (jn (vg cb29706 0 9 82 8329931636829844880495943180143036131476922174787030904265583081855) (vg cb29706 9 2 35 214905907642468772093635999))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb29491 : Safe b29491 := vs b29491 (jn (vg cb29491 0 1 58 1010015311368113877113572072800591154894950034815) (jn (vg cb29491 1 2 90 107518028216881334054233964485222146293302504807216319624510819807) (jn (vg cb29491 3 7 66 21258718607330717656734260442799053704526645493964095) (jn (sg hb29706) (vg cb29491 11 5 24 137665940728)))))
private def b29927 := child b29490 524221 1
private def cb29927 := cv b29927 [33554387,36543428,50331602,55246794,49938379,54815171,219260869,299630540,128861249,97406918,36527555,50321349,301928390,113223107]
private def b29928 := child b29927 524287 19
private def cb29928 := cv b29928 [50331602,55246794,49938379,54815171,219260869,662962124,299630540,128861249,97406918,855354945,386583873,50321349,399426113,301928390,603856839,113223107,603902529,67108673,201326145]
private def b30165 := child b29928 786271 5
private def cb30165 := cv b30165 [3196059601,3508174793,7016349642,1207959509,662962124,855354945,3421419971,386583873,3092671428,603902529,4831220676,1073739717,2415914435,4831828932,2415424452,905784129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb30165 : Safe b30165 := vs b30165 (jn (vg cb30165 0 14 96 147892331950813520496035780121779106587795240685852012109881486298200) (vg cb30165 14 2 10 470039))
private def b30282 := child b29928 1048573 1
private def cb30282 := cv b30282 [219260869,1207959509,662962124,299630540,128861249,855354945,386583873,399426113,301928390,603856839,1811570631,603902529,402651969,1207956033]
private def b30292 := child b30282 2013457 1
private def cb30292 := cv b30292 [137438953439,56572772308,84859158483,339436634069,154587365327,84841893830,169683787719,57970261964,137438560203,75430147266,412315680715,65976958921,49482719175,296896315336]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb30292 : Safe b30292 := vs b30292 (jn (vg cb30292 0 7 84 28141713902415394790009555292495886948657152689952868918515642161471) (jn (vg cb30292 7 4 51 37654127012081028752303151542821239) (jn (vg cb30292 11 1 96 9654266087957167626574469962730511712110728076296812926472372631189099740607) (vg cb30292 12 2 40 18587698115839444209276576660895))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb30282 : Safe b30282 := vs b30282 (jn (vg cb30282 0 4 9 101594351) (jn (sg hb30292) (vg cb30282 5 9 36 30449852603390350516960300733)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb29928 : Safe b29928 := vs b29928 (jn (vg cb29928 0 1 48 18743654730284924260858881148129731039) (jn (vg cb29928 1 1 84 297165607596781147134488466393434887623954294238253148231768308095) (jn (vg cb29928 2 6 81 4423784355756435181694224597834174878600897450402880189770679671) (jn (vg cb29928 8 3 23 1508438606911943999) (jn (sg hb30165) (jn (vg cb29928 12 5 10 120342) (jn (sg hb30282) (vg cb29928 18 1 7 27))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb29927 : Safe b29927 := vs b29927 (jn (sg hb29928) (jn (vg cb29927 1 10 69 197219242038047710873336931446160115062446851018047) (vg cb29927 11 3 38 440134936236302427152089152863)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb29490 : Safe b29490 := vs b29490 (jn (sg hb29491) (jn (vg cb29490 1 12 79 105724857780669953186835180772406261965034595570113653509694835) (sg hb29927)))
private def b30715 := child b27179 196583 3
private def cb30715 := cv b30715 [33554387,36543428,50331602,55246794,49938379,54815171,219260869,128861249,97406918,50321349,201300932]
private def b30716 := child b30715 524287 19
private def cb30716 := cv b30716 [36543428,50331602,55246794,49938379,54815171,219260869,128861249,97406918,386583873,50321349,399426113,301928390,201300932,67108673,201326145]
private def b30792 := child b30716 786271 5
private def cb30792 := cv b30792 [219260869,128861249,97406918,855354945,386583873,201300932,1207805893,1073739717,201326145]
private def b30794 := child b30792 2013457 1
private def cb30794 := cv b30794 [201300932,1207805893,1073739717,201326145,2415424452]
private def b30795 := child b30794 3145327 4
private def cb30795 := cv b30795 [137438953439,56572772308,37715109570,51539509193,206158036939,226290657731,103058112459,339367143875,65976958921,49482719175,103066075081]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb30795 : Safe b30795 := vs b30795 (jn (vg cb30795 0 8 65 3871979166309480992945399604875025933051366627719347) (vg cb30795 8 3 54 226554180793095815830683222275132677811559743))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb30794 : Safe b30794 := vs b30794 (jn (sg hb30795) (vg cb30794 1 4 28 42590206796654556447106646))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb30792 : Safe b30792 := vs b30792 (jn (vg cb30792 0 1 1 1) (jn (sg hb30794) (vg cb30792 2 7 15 831402577131)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb30716 : Safe b30716 := vs b30716 (jn (vg cb30716 0 9 75 2088448349373875015951061420900696223604200912718967957565774325435) (jn (sg hb30792) (vg cb30716 10 5 44 349410972218202125312136484341669996)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb30715 : Safe b30715 := vs b30715 (jn (sg hb30716) (vg cb30715 1 10 36 3198188117437162409318602423))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb27179 : Safe b27179 := vs b27179 (jn (sg hb27180) (jn (sg hb28944) (jn (vg cb27179 2 3 21 198800509307) (jn (sg hb29296) (jn (vg cb27179 6 6 71 974239001754724437473776658402070033776008371710281431748377564) (jn (sg hb29490) (jn (vg cb27179 13 1 1 0) (jn (sg hb30715) (vg cb27179 15 3 14 67062)))))))))
private def b31052 := child b27000 36857 1
private def cb31052 := cv b31052 [8388561,33554387,36543428,3452870,6905799,3121095,12484553,16775109,12581315,37741508,28306114]
private def b31053 := child b31052 131071 17
private def cb31053 := cv b31053 [33554387,36543428,50331602,55246794,12484553,49938379,54815171,16775109,67100615,12581315,37741508,28306114]
private def b31148 := child b31053 262111 5
private def cb31148 := cv b31148 [33554387,36543428,50331602,55246794,49938379,54815171,97406918,37741508,28306114,33550145]
private def b31206 := child b31148 524221 1
private def cb31206 := cv b31206 [33554387,36543428,50331602,55246794,49938379,54815171,97406918,37741508]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb31206 : Safe b31206 := vs b31206 (jn (vg cb31206 0 7 96 28073803032185550850860204978297440901031518858663217749375) (vg cb31206 7 1 8 319))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb31148 : Safe b31148 := vs b31148 (jn (vg cb31148 0 9 57 24620775553691848172296079390690687) (sg hb31206))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb31053 : Safe b31053 := vs b31053 (jn (vg cb31053 0 7 94 3865558546903506290319201383578853230713503143214777209701817727) (jn (sg hb31148) (vg cb31053 8 4 14 622054622)))
private def b31367 := child b31052 107903 7
private def cb31367 := cv b31367 [8388561,33554387,16775109,37741508,27623106]
private def b31368 := child b31367 131071 17
private def cb31368 := cv b31368 [33554387,128861249,16775109,67100615,37741508,27623106,110492612]
private def b31369 := child b31368 524287 19
private def cb31369 := cv b31369 [128861249,67100615,37741508,110492612,268433349,67108673]
private def b31403 := child b31369 589711 4
private def cb31403 := cv b31403 [128861249,67100615,110492612,268433349,67108673,75482945]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb31403 : Safe b31403 := vs b31403 (jn (vg cb31403 0 2 94 305938109413599884559664074516967377092279878970717189090794296154093) (jn (vg cb31403 2 3 37 3309900944526940616555075887) (vg cb31403 5 1 81 9221311908691853556429473440421073410905866325901846492603891)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb31369 : Safe b31369 := vs b31369 (jn (vg cb31369 0 2 33 5493194999672505436812142) (jn (sg hb31403) (vg cb31369 3 3 6 316)))
private def b31751 := child b31368 431611 2
private def cb31751 := cv b31751 [33554387,128861249,67100615,37741508,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb31751 : Safe b31751 := vs b31751 (jn (vg cb31751 0 3 88 4085026736744057460787222286874609067567904548463352932320443605662131) (vg cb31751 3 2 26 11616578649054580996019))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb31368 : Safe b31368 := vs b31368 (jn (sg hb31369) (jn (vg cb31368 1 3 75 223906072542399784595299909884903071616975471564030384858189302) (jn (vg cb31368 4 1 54 11986917701213713652587069861055226357454291) (jn (sg hb31751) (vg cb31368 6 1 1 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb31367 : Safe b31367 := vs b31367 (jn (sg hb31368) (vg cb31367 1 4 70 70440244708171085800823413363584573574354143343176141))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb31052 : Safe b31052 := vs b31052 (jn (sg hb31053) (jn (vg cb31052 1 3 42 141927406780126013495516213332746824156) (jn (sg hb31367) (vg cb31052 5 6 30 17711748997991758182771))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb27000 : Safe b27000 := vs b27000 (jn (vg cb27000 0 3 29 1333471543413783) (jn (sg hb27030) (jn (vg cb27000 4 5 11 2571350) (jn (sg hb27179) (jn (sg hb31052) (vg cb27000 11 3 5 43))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26999 : Safe b26999 := vs b26999 (jn (sg hb27000) (vg cb26999 1 8 19 1296193427))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26638 : Safe b26638 := vs b26638 (jn (sg hb26639) (jn (vg cb26638 1 4 7 79) (jn (sg hb26999) (vg cb26638 6 3 3 0))))
private def b31994 := child b26610 3371 2
private def cb31994 := cv b31994 [524237,393163,3121095,4718541,1170372,507331,1141569]
private def b31995 := child b31994 8191 13
private def cb31995 := cv b31995 [8388561,3121095,12484553,4718541,18874319,12177350,10355652,16775109,12581315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb31995 : Safe b31995 := vs b31995 (jn (vg cb31995 0 1 17 148810314047) (jn (vg cb31995 1 4 96 8125063518633350275891480146413491727949913926598115683758555144781119) (vg cb31995 5 4 4 2)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb31994 : Safe b31994 := vs b31994 (jn (sg hb31995) (jn (vg cb31994 1 4 84 45333830192480091371377342975931575360279846906350554498592419055721919) (vg cb31994 5 2 32 89968949649716896507)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb26610 : Safe b26610 := vs b26610 (jn (vg cb26610 0 1 27 18601469071347103) (jn (sg hb26638) (jn (sg hb31994) (vg cb26610 3 11 85 17269331609788354966815030583304623614866956973768500944216))))
private def b32337 := child b0 761 1
private def cb32337 := cv b32337 [524237,4063179,2229954,863172,3452870,761799,4718541,1294787,2337732,876609]
private def b32338 := child b32337 8191 13
private def cb32338 := cv b32338 [8388561,4063179,16252877,2229954,3452870,6905799,6094794,13380035,4718541,18874319,20717511,10035009,27371585,2337732,18702279,7013316,16775109,12581315]
private def b32407 := child b32338 63487 11
private def cb32407 := cv b32407 [8388561,33554387,50331602,6905799,55246794,4718541,18874319,20717511,27371585,18702279,37404616,7013316,16775109,12581315,37744067]
private def b32408 := child b32407 131071 17
private def cb32408 := cv b32408 [33554387,50331602,55246794,18874319,20717511,27371585,18702279,37404616,16775109,67100615,12581315,37744067]
private def b32506 := child b32408 262111 5
private def cb32506 := cv b32506 [33554387,50331602,55246794,18874319,20717511,27371585,18702279,37404616,112213960,33550145]
private def b32569 := child b32506 427681 1
private def cb32569 := cv b32569 [33554387,50331602,33550145,218972611]
private def b32646 := child b32569 524221 1
private def cb32646 := cv b32646 [33554387,50331602,268433349,218972611]
private def b32647 := child b32646 524287 19
private def cb32647 := cv b32647 [1207959509,780128198,268433349,218972611,656917955,1313835972,603902529,1073739717,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb32647 : Safe b32647 := vs b32647 (jn (vg cb32647 0 3 14 34186492) (jn (vg cb32647 3 5 89 9720291903061001113826007674222270923766405786227609897701030207) (vg cb32647 8 1 26 341244752367898331)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb32646 : Safe b32646 := vs b32646 (jn (sg hb32647) (vg cb32646 1 3 18 144335347))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb32569 : Safe b32569 := vs b32569 (jn (vg cb32569 0 2 76 4115809694045808106419342848343629295858720279832571) (jn (sg hb32646) (vg cb32569 3 1 1 0)))
private def b32857 := child b32506 524221 1
private def cb32857 := cv b32857 [33554387,50331602,55246794,37404616,112213960,224427977]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb32857 : Safe b32857 := vs b32857 (jn (vg cb32857 0 1 96 46621184407166128382959171765996341808103091796525157811262768956304767) (vg cb32857 1 5 12 2868619))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb32506 : Safe b32506 := vs b32506 (jn (vg cb32506 0 5 62 333682411200313192736017002871737562360522984799) (jn (sg hb32569) (jn (vg cb32506 6 3 61 16280149527722039711194902713360069854530093035383) (sg hb32857))))
private def b32967 := child b32408 196583 3
private def cb32967 := cv b32967 [33554387,50331602,55246794,27371585,18702279,37404616]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb32967 : Safe b32967 := vs b32967 (jn (vg cb32967 0 3 30 11875477251549474209087) (jn (vg cb32967 3 1 91 149594980671177212911555908279824016483099006840243949405121217872022448119) (vg cb32967 4 2 31 10727788933241839574184570223)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb32408 : Safe b32408 := vs b32408 (jn (vg cb32408 0 7 96 255783671040165436568002130032733812212187893674766493210601138081902574911) (jn (vg cb32408 7 1 1 1) (jn (sg hb32506) (jn (vg cb32408 9 1 1 0) (jn (sg hb32967) (vg cb32408 11 1 1 0))))))
private def b33123 := child b32407 107903 7
private def cb33123 := cv b33123 [8388561,33554387,50331602,18702279,37404616,16775109,67100615,12581315,27623106,41434689]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb33123 : Safe b33123 := vs b33123 (jn (vg cb33123 0 5 47 108782232931098675240807869141158361331) (vg cb33123 5 5 93 15914963740542777667543220634750927428120445011263693377830075231734548456170454379871))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb32407 : Safe b32407 := vs b32407 (jn (sg hb32408) (jn (vg cb32407 1 2 2 0) (jn (sg hb33123) (vg cb32407 4 11 95 4518926674511430528823590495053072241944965253785489127919303694471355110))))
private def b33360 := child b32338 34843 2
private def cb33360 := cv b33360 [33554387,50331602,18874319,18702279,37404616,112213960,16775109,67100615,12581315,37744067,17839555]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb33360 : Safe b33360 := vs b33360 (jn (vg cb33360 0 4 96 286715242828006350834329442903820976361913573729296511908210102178873914146143) (vg cb33360 4 7 55 81193062779242859336372046169590131657155384235))
private def b33512 := child b32338 53951 6
private def cb33512 := cv b33512 [8388561,33554387,16252877,50331602,6094794,18702279,37404616,36235715,16775109,12581315]
private def b33513 := child b33512 131071 17
private def cb33513 := cv b33513 [33554387,16252877,50331602,18702279,37404616,36235715,16775109,67100615,12581315,82868675]
private def b33544 := child b33513 253951 13
private def cb33544 := cv b33544 [33554387,50331602,18702279,37404616,16775109,67100615,82868675,32505665,195034306]
private def b33545 := child b33544 524287 19
private def cb33545 := cv b33545 [50331602,37404616,67100615,82868675,268433349,520091589,195034306,67108673,201326145]
private def b33574 := child b33545 1048447 7
private def cb33574 := cv b33574 [82868675,268433349,520091589,195034306,780137412,67108673,201326145,134201153,402603585]
private def b33612 := child b33574 1048573 1
private def cb33612 := cv b33612 [3535732682,1325899719,4294934473,520091589,2080366535,780137412,6241099719]
private def b33616 := child b33612 8126431 5
private def cb33616 := cv b33616 [3535732682,4294934473,25769607114,25766633415,4160732611,16642930629]
private def b33640 := child b33616 65011447 3
private def cb33640 := cv b33640 [42428792780,4294934473,25769607114,25766633415,49928791234]
private def b33642 := child b33640 67108351 9
private def cb33642 := cv b33642 [137438953439,204279381974,612838146006,42428792780,549688180685,204254250690,306381376065,137438560203,412315680715,133143443397,49928791234,51539213506]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb33642 : Safe b33642 := vs b33642 (jn (vg cb33642 0 9 66 214192069165788911724915032686994305982728060223) (jn (vg cb33642 9 1 82 9155275465758422563053456966977244324370637335490786251730137029868927) (vg cb33642 10 2 77 1859154584167653394555453774906686230993227286175202886078143255163)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb33640 : Safe b33640 := vs b33640 (jn (vg cb33640 0 1 1 0) (jn (sg hb33642) (vg cb33640 2 3 3 5)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb33616 : Safe b33616 := vs b33616 (jn (vg cb33616 0 4 23 164056815984307) (jn (sg hb33640) (vg cb33616 5 1 1 1)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb33612 : Safe b33612 := vs b33612 (jn (vg cb33612 0 3 3 5) (jn (sg hb33616) (vg cb33612 4 3 8 89771)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb33574 : Safe b33574 := vs b33574 (jn (vg cb33574 0 5 37 2883865014611450983283965730423) (jn (sg hb33612) (vg cb33574 6 3 89 143379000114134603985667215079748169368151139263300269395673484103344973035)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb33545 : Safe b33545 := vs b33545 (jn (vg cb33545 0 2 28 10968801282069686011375) (jn (sg hb33574) (vg cb33545 3 6 34 21228156055517048604650858795)))
private def b34018 := child b33544 262111 5
private def cb34018 := cv b34018 [3535732682,1325899719,4294934473,520091589,2080366535,780137412,6241099719,6441639879]
private def b34022 := child b34018 8126431 5
private def cb34022 := cv b34022 [3535732682,4294934473,25769607114,6441639879,4160732611,16642930629]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb34022 : Safe b34022 := vs b34022 (jn (vg cb34022 0 4 62 116790905960006159838835541040641628265097871398180787) (vg cb34022 4 2 38 37946309125491974591627612119))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb34018 : Safe b34018 := vs b34018 (jn (vg cb34018 0 3 3 2) (jn (sg hb34022) (vg cb34018 4 4 9 87599)))
private def b34138 := child b33544 507901 1
private def cb34138 := cv b34138 [33554387,50331602,37404616,67100615,82868675,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb34138 : Safe b34138 := vs b34138 (jn (vg cb34138 0 2 87 2489121795131883450624818238834094284504422584921788866281770381991646863144546880069705083) (vg cb34138 2 4 39 6666758991874934599575733712231))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb33544 : Safe b33544 := vs b33544 (jn (sg hb33545) (jn (vg cb33544 1 3 15 92928315883) (jn (sg hb34018) (jn (vg cb33544 5 2 6 2611) (jn (sg hb34138) (vg cb33544 8 1 1 0))))))
private def b34293 := child b33513 262111 5
private def cb34293 := cv b34293 [33554387,50331602,195035087,18702279,37404616,36235715,82868675,33550145]
private def b34351 := child b34293 524221 1
private def cb34351 := cv b34351 [33554387,50331602,195035087,37404616,36235715,289886150,82868675,268433349]
private def b34352 := child b34351 524287 19
private def cb34352 := cv b34352 [1560281042,3120562131,1546059722,289886150,3535732682,1325899719,268433349,520089665,1073739717,2080370753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb34352 : Safe b34352 := vs b34352 (jn (vg cb34352 0 6 8 19124) (jn (vg cb34352 6 1 90 1145072914005767779387181190468824784980701121147739714989057515635579351) (vg cb34352 7 3 29 834451518879301306478419)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb34351 : Safe b34351 := vs b34351 (jn (sg hb34352) (vg cb34351 1 7 15 46348546155))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb34293 : Safe b34293 := vs b34293 (jn (vg cb34293 0 7 57 28509772417159267930540456240318059748113823) (sg hb34351))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb33513 : Safe b33513 := vs b33513 (jn (vg cb33513 0 1 30 812405978693041339771) (jn (sg hb33544) (jn (vg cb33513 2 4 27 49982233223024231004077) (jn (sg hb34293) (vg cb33513 7 3 19 74309728701)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb33512 : Safe b33512 := vs b33512 (jn (sg hb33513) (jn (vg cb33512 1 7 90 18036385218926228677250771342874253070703274230351310503904198119908873469) (vg cb33512 8 2 25 2834642418026457915)))
private def b34629 := child b32338 107903 7
private def cb34629 := cv b34629 [8388561,33554387,16252877,18702279,16775109,12581315,27623106]
private def b34630 := child b34629 131071 17
private def cb34630 := cv b34630 [33554387,16252877,50331602,18702279,37404616,36235715,16775109,12581315,27623106,41434689]
private def b34632 := child b34630 253951 13
private def cb34632 := cv b34632 [33554387,50331602,18702279,37404616,16775109,67100615,27623106,41434689,32505665]
private def b34646 := child b34632 262111 5
private def cb34646 := cv b34646 [33554387,50331602,18702279,37404616,27623106,41434689,32505665,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb34646 : Safe b34646 := vs b34646 (jn (vg cb34646 0 4 57 392017650969346011043233168822663821953269994679) (jn (vg cb34646 4 2 71 61660772601786813363276315368793587297443002559030990583) (vg cb34646 6 2 66 241537488511324556625307889810220985836613164443015035)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb34632 : Safe b34632 := vs b34632 (jn (vg cb34632 0 4 13 716536217) (jn (sg hb34646) (vg cb34632 5 4 32 5399501860594298094)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb34630 : Safe b34630 := vs b34630 (jn (vg cb34630 0 1 1 1) (jn (sg hb34632) (vg cb34630 2 8 67 1888487514024208763486369262803729460738154867682)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb34629 : Safe b34629 := vs b34629 (jn (sg hb34630) (vg cb34629 1 6 21 23133913322110))
private def b34961 := child b32338 95231 10
private def cb34961 := cv b34961 [8388561,33554387,6905799,27371585,18702279,37404616,16775109,12581315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb34961 : Safe b34961 := vs b34961 (jn (vg cb34961 0 2 40 211710051244068618985537315167) (vg cb34961 2 6 67 1977166526256679866873930534567498577145718926112299007731))
private def b35070 := child b32338 73727 13
private def cb35070 := cv b35070 [8388561,33554387,16252877,27371585,16775109]
private def b35071 := child b35070 131071 17
private def cb35071 := cv b35071 [33554387,16252877,27371585,16775109,67100615]
private def b35073 := child b35071 253951 13
private def cb35073 := cv b35073 [33554387,27371585,16775109,67100615,32505665]
private def b35115 := child b35073 262111 5
private def cb35115 := cv b35115 [33554387,27371585,32505665,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35115 : Safe b35115 := vs b35115 (jn (vg cb35115 0 3 95 141303743428705465133016549358704406251473438923803744792933651905441302016459) (vg cb35115 3 1 42 149075490545831694800004352468459))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35073 : Safe b35073 := vs b35073 (jn (vg cb35073 0 2 41 844342199946154924040180090520034987) (jn (sg hb35115) (vg cb35073 3 2 9 5405398)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35071 : Safe b35071 := vs b35071 (jn (vg cb35071 0 1 1 1) (jn (sg hb35073) (vg cb35071 2 3 18 2760388877050813)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35070 : Safe b35070 := vs b35070 (jn (sg hb35071) (vg cb35070 1 4 15 11246331558))
private def b35299 := child b32338 36527 4
private def cb35299 := cv b35299 [33554387,16252877,50331602,55246794,13380035,16775109,67100615,12581315,56105411]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35299 : Safe b35299 := vs b35299 (jn (vg cb35299 0 4 93 38366416374586036091723283128945535966252453758475573192541985929716971258966949183) (vg cb35299 4 5 44 110104455321030586582501988167613671659))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb32338 : Safe b32338 := vs b32338 (jn (vg cb32338 0 1 68 114734022013197595740388884527123838463179295) (jn (sg hb32407) (jn (vg cb32338 2 1 1 1) (jn (sg hb33360) (jn (sg hb33512) (jn (sg hb34629) (jn (sg hb34961) (jn (vg cb32338 7 1 1 0) (jn (sg hb35070) (jn (vg cb32338 9 4 4 0) (jn (sg hb35299) (vg cb32338 14 4 21 384131217755927518))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb32337 : Safe b32337 := vs b32337 (jn (sg hb32338) (vg cb32337 1 9 20 360048806220))
private def b35478 := child b0 1523 2
private def cb35478 := cv b35478 [524237,253895,393163,215746,863172,761799,285636,389826,584769]
private def b35480 := child b35478 3967 7
private def cb35480 := cv b35480 [524237,393163,863172,1294787,389826,584769,507713,1523265]
private def b35490 := child b35480 6143 11
private def cb35490 := cv b35490 [524237,863172,584769,507713,1523265,1572546]
private def b35509 := child b35490 7933 1
private def cb35509 := cv b35509 [524237,863172,584769,2339267,1572546,2358849]
private def b35510 := child b35509 8191 13
private def cb35510 := cv b35510 [863172,3452870,584769,2339267,1572546,2358849,4061635,1048385]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35510 : Safe b35510 := vs b35510 (jn (vg cb35510 0 7 96 940260735213973929241229223182657287666237619187990971190068070181843) (vg cb35510 7 1 61 16068366513197351033401691707417652220401656127))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35509 : Safe b35509 := vs b35509 (jn (sg hb35510) (vg cb35509 1 5 5 5))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35490 : Safe b35490 := vs b35490 (jn (vg cb35490 0 3 18 346574431583) (jn (sg hb35509) (vg cb35490 4 2 2 0)))
private def b35677 := child b35480 6091 2
private def cb35677 := cv b35677 [524237,393163,863172,1294787,507713,1523265]
private def b35693 := child b35677 6143 11
private def cb35693 := cv b35693 [524237,863172,3452870,507713,1523265,1572546,2358849]
private def b35694 := child b35693 8191 13
private def cb35694 := cv b35694 [8388561,863172,3452870,6905799,8124357,1523265,4677826,1572546,2358849,1048385]
private def b35704 := child b35694 23801 1
private def cb35704 := cv b35704 [8388561,12474309,1572546,6092994]
private def b35707 := child b35704 24571 2
private def cb35707 := cv b35707 [8388561,12474309,16775109,6092994]
private def b35717 := child b35707 95203 2
private def cb35717 := cv b35717 [8388561,33554387,12474309,16775109]
private def b35718 := child b35717 131071 17
private def cb35718 := cv b35718 [33554387,12474309,16775109,67100615,50321349,48743875]
private def b35720 := child b35718 194911 5
private def cb35720 := cv b35720 [33554387,16775109,67100615,50321349,48743875]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35720 : Safe b35720 := vs b35720 (jn (vg cb35720 0 1 93 562120492947515564973463369855943534347273139390017508397529660935584278996286566803959) (vg cb35720 1 4 23 49965914280204790263))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35718 : Safe b35718 := vs b35718 (jn (vg cb35718 0 1 1 1) (jn (sg hb35720) (vg cb35718 2 4 43 418714623033250677476153554419)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35717 : Safe b35717 := vs b35717 (jn (sg hb35718) (vg cb35717 1 3 17 146764870502))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35707 : Safe b35707 := vs b35707 (jn (vg cb35707 0 3 9 693199) (sg hb35717))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35704 : Safe b35704 := vs b35704 (jn (vg cb35704 0 2 2 0) (jn (sg hb35707) (vg cb35704 3 1 1 0)))
private def b35908 := child b35694 16381 1
private def cb35908 := cv b35908 [8388561,3452870,6905799,8124357,1523265,12474309,4677826,18711492,1572546,2358849]
private def b35950 := child b35908 24571 2
private def cb35950 := cv b35950 [8388561,33554387,50331602,6905799,55246794,8124357,12474309,18711492,25161155,50321349]
private def b35951 := child b35950 131071 17
private def cb35951 := cv b35951 [33554387,50331602,55246794,129990601,438162114,50321349,301928390,268433349]
private def b35952 := child b35951 524287 19
private def cb35952 := cv b35952 [129990601,1559887819,798359499,438162114,1197539274,301928390,603856839,268433349,1073739717,201326145]
private def b35953 := child b35952 2031103 9
private def cb35953 := cv b35953 [798359499,1197539274,2147090379,603856839,9661710283,4294934473,1073739717,1039924675]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35953 : Safe b35953 := vs b35953 (jn (vg cb35953 0 4 96 2497865128077934648990090854732274460916856064405424617451317747411005431) (jn (vg cb35953 4 3 52 1768139382545516068176690301093295589582810) (vg cb35953 7 1 54 9568075954099186756885132557580526402939)))
private def b36178 := child b35952 4194271 5
private def cb36178 := cv b36178 [1559887819,798359499,438162114,1197539274,2147090379,301928390,603856839,1073739717,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb36178 : Safe b36178 := vs b36178 (jn (vg cb36178 0 6 88 2032205101790419335308200940337245952906541077128746255079902486682078082850406) (vg cb36178 6 3 18 3078068286963))
private def b36286 := child b35952 3145721 1
private def cb36286 := cv b36286 [798359499,438162114,2147090379,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb36286 : Safe b36286 := vs b36286 (jn (vg cb36286 0 3 5 139) (vg cb36286 3 1 96 1361325617909311621520417159395471780385471907349596751793374200060533270202288183900467699))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35952 : Safe b35952 := vs b35952 (jn (sg hb35953) (jn (vg cb35952 1 6 22 25998215423518) (jn (sg hb36178) (jn (vg cb35952 8 1 1 0) (sg hb36286)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35951 : Safe b35951 := vs b35951 (jn (sg hb35952) (jn (vg cb35951 1 4 23 2102285922931) (vg cb35951 5 3 81 289638337360878189687682604987957266017785411004259796653478198903)))
private def b36514 := child b35950 126943 5
private def cb36514 := cv b36514 [33554387,50331602,55246794,438162114,50321349,301928390]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb36514 : Safe b36514 := vs b36514 (jn (vg cb36514 0 2 96 42054706008674080957372238730072406839060434721044611962021852348349841270993800575) (vg cb36514 2 4 6 89))
private def b36617 := child b35950 194911 5
private def cb36617 := cv b36617 [33554387,50331602,55246794,129990601,25161155,50321349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb36617 : Safe b36617 := vs b36617 (jn (vg cb36617 0 5 95 142051313620239573773941586459013365050182287981210743574939462619421928762687) (vg cb36617 5 1 4 175))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35950 : Safe b35950 := vs b35950 (jn (sg hb35951) (jn (vg cb35950 1 4 22 10883008967447) (jn (sg hb36514) (jn (sg hb36617) (vg cb35950 7 3 11 11209199)))))
private def b36728 := child b35908 36857 1
private def cb36728 := cv b36728 [8388561,33554387,8124357,12474309,37741508]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb36728 : Safe b36728 := vs b36728 (jn (vg cb36728 0 2 7 2767) (vg cb36728 2 3 94 1004393117061081293206997970143443587163032018137630502775455066037950398967283))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35908 : Safe b35908 := vs b35908 (jn (vg cb35908 0 8 41 171270139254259769691416229135) (jn (sg hb35950) (sg hb36728)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35694 : Safe b35694 := vs b35694 (jn (vg cb35694 0 5 9 4454) (jn (sg hb35704) (jn (vg cb35694 6 3 10 2380414) (sg hb35908))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35693 : Safe b35693 := vs b35693 (jn (sg hb35694) (vg cb35693 1 6 34 3212150658572750323837433))
private def b36866 := child b35677 7933 1
private def cb36866 := cv b36866 [524237,863172,1294787]
private def b36867 := child b36866 8191 13
private def cb36867 := cv b36867 [863172,3452870,4718541,1294787,4677826,4061635,1048385]
private def b36868 := child b36867 13487 4
private def cb36868 := cv b36868 [8388561,4677826,4061635,1048385]
private def b36876 := child b36868 16381 1
private def cb36876 := cv b36876 [8388561,33554387,50331602,12474309,18711492,64987079,12185027,48740293,25161155]
private def b36877 := child b36876 131071 17
private def cb36877 := cv b36877 [33554387,50331602,12474309,18711492,64987079,12185027,48740293,25161155]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb36877 : Safe b36877 := vs b36877 (jn (vg cb36877 0 5 74 308096660517859876163252119998256050162817290083282491919679) (vg cb36877 5 3 62 510963381775311616617806483129941600124711864486251471))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb36876 : Safe b36876 := vs b36876 (jn (sg hb36877) (vg cb36876 1 8 25 624688310405215161))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb36868 : Safe b36868 := vs b36868 (jn (vg cb36868 0 3 7 2458) (sg hb36876))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb36867 : Safe b36867 := vs b36867 (jn (sg hb36868) (vg cb36867 1 6 42 45468467365619225479020846985))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb36866 : Safe b36866 := vs b36866 (jn (sg hb36867) (vg cb36866 1 2 2 5))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35677 : Safe b35677 := vs b35677 (jn (vg cb35677 0 1 15 22257251703) (jn (sg hb35693) (jn (vg cb35677 2 2 2 1) (jn (sg hb36866) (vg cb35677 5 1 1 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35480 : Safe b35480 := vs b35480 (jn (vg cb35480 0 1 9 601911) (jn (sg hb35490) (jn (vg cb35480 2 2 2 0) (jn (sg hb35677) (vg cb35480 5 3 26 40699903796362189)))))
private def b37120 := child b35478 3371 2
private def cb37120 := cv b37120 [524237,253895,393163,761799,389826,584769]
private def b37125 := child b37120 3967 7
private def cb37125 := cv b37125 [524237,393163,389826,584769,2339267,507713,1523265]
private def b37175 := child b37125 7933 1
private def cb37175 := cv b37175 [524237,584769,2339267,4061635]
private def b37176 := child b37175 8191 13
private def cb37176 := cv b37176 [8388561,33554387,50331602,10355652,4061635,12185027,48740293,16775109,12581315]
private def b37177 := child b37176 131071 17
private def cb37177 := cv b37177 [33554387,50331602,10355652,64987079,12185027,48740293,16775109,67100615,12581315]
private def b37254 := child b37177 262111 5
private def cb37254 := cv b37254 [33554387,50331602,149716937,64987079,48740293,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb37254 : Safe b37254 := vs b37254 (jn (vg cb37254 0 5 73 245411804386988270345036404075356392014855487) (vg cb37254 5 1 37 79986173998545643030395))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb37177 : Safe b37177 := vs b37177 (jn (vg cb37177 0 6 76 1986216666655461389753884225096546811754625021572180379) (jn (sg hb37254) (vg cb37177 7 2 56 101857893827257560429604216408376305695966)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb37176 : Safe b37176 := vs b37176 (jn (sg hb37177) (vg cb37176 1 8 43 23689093073848600814730444))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb37175 : Safe b37175 := vs b37175 (jn (sg hb37176) (vg cb37175 1 3 17 887651785935))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb37125 : Safe b37125 := vs b37125 (jn (vg cb37125 0 5 49 99461746664180807854245498830311800435) (jn (sg hb37175) (vg cb37125 6 1 1 0)))
private def b37488 := child b37120 6091 2
private def cb37488 := cv b37488 [524237,393163,761799]
private def b37494 := child b37488 6143 11
private def cb37494 := cv b37494 [524237,1572546]
private def b37495 := child b37494 8191 13
private def cb37495 := cv b37495 [8388561,4063179,12474309,1572546,1048385]
private def b37499 := child b37495 24571 2
private def cb37499 := cv b37499 [8388561,33554387,4063179,16252877,12474309,16775109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb37499 : Safe b37499 := vs b37499 (jn (vg cb37499 0 2 78 1838874911817727373210464805972582715091880741831763061355910615) (vg cb37499 2 4 75 1118334709165562776156898383391229788173120044949893627157737856635))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb37495 : Safe b37495 := vs b37495 (jn (vg cb37495 0 3 3 2) (jn (sg hb37499) (vg cb37495 4 1 38 588858486951173968060077559)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb37494 : Safe b37494 := vs b37494 (jn (sg hb37495) (vg cb37494 1 1 1 1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb37488 : Safe b37488 := vs b37488 (jn (vg cb37488 0 1 5 1451) (jn (sg hb37494) (vg cb37488 2 1 1 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb37120 : Safe b37120 := vs b37120 (jn (vg cb37120 0 1 4 79) (jn (sg hb37125) (jn (vg cb37120 2 2 6 2411) (jn (sg hb37488) (vg cb37120 5 1 1 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb35478 : Safe b35478 := vs b35478 (jn (vg cb35478 0 1 1 1) (jn (sg hb35480) (jn (vg cb35478 2 1 10 534259) (jn (sg hb37120) (vg cb35478 4 5 24 2897881425780)))))
private def b37718 := child b0 743 3
private def cb37718 := cv b37718 [524237,863172,3452870,6905799,3121095,4718541,1294787,1170372,760772,4564933]
private def b37719 := child b37718 8191 13
private def cb37719 := cv b37719 [33554387,36543428,50331602,55246794,49938379,54815171,219260869,299630540,292159435,320690627,438239178,240517953,108703809,67100615,37744067]
private def b37720 := child b37719 524287 19
private def cb37720 := cv b37720 [219260869,1207959509,662962124,299630540,292159435,320690627,2319015879,438239178,240517953,1767683266,1597834691,2336990529,1073739717,201326145,2415914435]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb37720 : Safe b37720 := vs b37720 (vg cb37720 0 15 96 97848304657239855307906524803891249023716042265950483877569081738296428165378656175)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb37719 : Safe b37719 := vs b37719 (jn (sg hb37720) (vg cb37719 1 14 86 158863576287493518983714585138499859907174663512676118383589829071))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb37718 : Safe b37718 := vs b37718 (jn (sg hb37719) (jn (vg cb37718 1 7 12 657591) (vg cb37718 8 2 91 7548152093518572537522528555806857049091561316662300441055220227455)))
private def b38006 := child b0 1487 4
private def cb38006 := cv b38006 [524237,393163,215746,863172,97474]
private def b38023 := child b38006 1523 2
private def cb38023 := cv b38023 [524237,863172,3452870,584769,2339267]
private def b38024 := child b38023 8191 13
private def cb38024 := cv b38024 [8388561,33554387,3452870,6905799,16775109,12581315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38024 : Safe b38024 := vs b38024 (jn (vg cb38024 0 3 63 238055058193677454894436780001130488051140219) (vg cb38024 3 3 56 14835009624926964796416534556211934469340983564919))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38023 : Safe b38023 := vs b38023 (jn (sg hb38024) (vg cb38023 1 4 7 42841))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38006 : Safe b38006 := vs b38006 (jn (vg cb38006 0 4 16 38303159827) (sg hb38023))
private def b38151 := child b0 1151 7
private def cb38151 := cv b38151 [524237,253895,503873,393163,215746,863172,761799,294594]
private def b38156 := child b38151 3967 7
private def cb38156 := cv b38156 [524237,393163,863172,294594,507713,1523265]
private def b38166 := child b38156 6143 11
private def cb38166 := cv b38166 [524237,507713,1572546]
private def b38167 := child b38166 8191 13
private def cb38167 := cv b38167 [8388561,8124357,1572546,1048385]
private def b38170 := child b38167 24571 2
private def cb38170 := cv b38170 [8388561,33554387,36543428,37421250,8124357,16775109]
private def b38198 := child b38170 126943 5
private def cb38198 := cv b38198 [8388561,33554387,36543428,37421250,16775109,50321349]
private def b38199 := child b38198 131071 17
private def cb38199 := cv b38199 [33554387,36543428,75431882,37421250,16775109,67100615,50321349]
private def b38277 := child b38199 262111 5
private def cb38277 := cv b38277 [33554387,36543428,75431882,37421250,50321349,268433349,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38277 : Safe b38277 := vs b38277 (jn (vg cb38277 0 4 93 569492546637484180896378615333295840952377541495629098051609016374768653745471) (vg cb38277 4 3 93 850887017916103628342324142066775200319089359058358655934945192153124986188980459))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38199 : Safe b38199 := vs b38199 (jn (vg cb38199 0 4 77 890968332601974977365105552587717042714882399808358083323) (jn (sg hb38277) (vg cb38199 5 2 2 2)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38198 : Safe b38198 := vs b38198 (jn (sg hb38199) (vg cb38198 1 5 21 163430872))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38170 : Safe b38170 := vs b38170 (jn (vg cb38170 0 4 27 39656635163) (jn (sg hb38198) (vg cb38170 5 1 1 1)))
private def b38488 := child b38167 16381 1
private def cb38488 := cv b38488 [33554387,36543428,75431882,37421250,129990601,100646856,199721154]
private def b38489 := child b38488 524287 19
private def cb38489 := cv b38489 [75431882,129990601,1031800773,100646856,199721154,67108673,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38489 : Safe b38489 := vs b38489 (jn (vg cb38489 0 5 49 2409570762930000956469289136360933994235) (vg cb38489 5 2 54 7633270706179863554203575490893944699362827181471))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38488 : Safe b38488 := vs b38488 (jn (sg hb38489) (vg cb38488 1 6 34 25524367116872088253684292943204719))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38167 : Safe b38167 := vs b38167 (jn (vg cb38167 0 2 2 0) (jn (sg hb38170) (sg hb38488)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38166 : Safe b38166 := vs b38166 (jn (sg hb38167) (vg cb38166 1 2 41 721046602346968823085830185409999))
private def b38669 := child b38156 4603 2
private def cb38669 := cv b38669 [524237,863172,3452870,3121095,507713,1523265,1767489]
private def b38670 := child b38669 8191 13
private def cb38670 := cv b38670 [8388561,33554387,36543428,50331602,6905799,55246794,12484553,49938379,54815171,8124357,28280773,16775109,67100615,12581315]
private def b38671 := child b38670 131071 17
private def cb38671 := cv b38671 [33554387,36543428,50331602,55246794,49938379,54815171,219260869,129990601,193462593,452493257,67100615,268433349]
private def b38672 := child b38671 524287 19
private def cb38672 := cv b38672 [3196059601,3508174793,7016349642,33277607889,6848882629,5297942470,42052418754,3619946444,7239892941,3973456836,28733325256,4294934473,25769607114,37715109570]
private def b38724 := child b38672 67108351 9
private def cb38724 := cv b38724 [56572772308,51136954325,7016349642,56130797517,33277607889,6848882629,54363006273,42052418754,7239892941,28733325256,103066632144,37715109570,51539509193,51136856770,34359475651,51539213506]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38724 : Safe b38724 := vs b38724 (jn (vg cb38724 0 8 85 56933395794365069792062816645680752761182472525088855402031369938652) (vg cb38724 8 8 68 58664396062586366001075498842419679683027468461423829345599))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38672 : Safe b38672 := vs b38672 (jn (vg cb38672 0 11 51 6991423684397473939206973794326847) (jn (sg hb38724) (vg cb38672 12 2 2 0)))
private def b38948 := child b38671 1048447 7
private def cb38948 := cv b38948 [219260869,129990601,1031800773,193462593,452493257,268433349,134201153,402603585]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38948 : Safe b38948 := vs b38948 (jn (vg cb38948 0 6 93 3228330089795420473153183174182481290663858353564703180124125605405555454) (vg cb38948 6 2 54 7238562371206884780477210254464586550213123487))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38671 : Safe b38671 := vs b38671 (jn (sg hb38672) (jn (vg cb38671 1 9 68 42611715631952016220614537358923062633717876568388535) (jn (sg hb38948) (vg cb38671 11 1 1 0))))
private def b39228 := child b38670 262111 5
private def cb39228 := cv b39228 [33554387,36543428,50331602,55246794,49938379,54815171,129990601,28280773,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb39228 : Safe b39228 := vs b39228 (jn (vg cb39228 0 8 72 2815191877657502043751087428382808866880810693665611167) (vg cb39228 8 1 89 1170142357365326556204582170929012921660875608957741699615830769023))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38670 : Safe b38670 := vs b38670 (jn (sg hb38671) (jn (vg cb38670 1 8 74 133053195995637385409002031199414710842879277907365215) (jn (vg cb38670 9 2 57 1799721237415776438370227358041012707034602815) (jn (sg hb39228) (vg cb38670 12 2 20 23026738370936030)))))
private def b39413 := child b38669 7933 1
private def cb39413 := cv b39413 [33554387,36543428,50331602,55246794,12484553,49938379,54815171,28280773,64987079,12185027,48740293]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb39413 : Safe b39413 := vs b39413 (jn (vg cb39413 0 7 66 5537430357375992389720377202562321108289257227846204779935) (vg cb39413 7 4 35 11374771954384279566754493616340463))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38669 : Safe b38669 := vs b38669 (jn (sg hb38670) (jn (vg cb38669 1 3 3 1) (jn (sg hb39413) (vg cb38669 5 2 2 5))))
private def b39517 := child b38156 7933 1
private def cb39517 := cv b39517 [524237,863172,3452870,3121095]
private def b39518 := child b39517 8191 13
private def cb39518 := cv b39518 [8388561,863172,3452870,6905799,3121095,4061635,1048385]
private def b39520 := child b39518 13487 4
private def cb39520 := cv b39520 [8388561,33554387,4061635,16775109]
private def b39526 := child b39520 63463 3
private def cb39526 := cv b39526 [8388561,33554387,75431882,37421250,16775109,67100615]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb39526 : Safe b39526 := vs b39526 (jn (vg cb39526 0 3 96 126587365697683020633479480866799927714404153278779455843789292338865864475922171) (vg cb39526 3 3 21 305195439117286))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb39520 : Safe b39520 := vs b39520 (jn (vg cb39520 0 2 5 143) (jn (sg hb39526) (vg cb39520 3 1 1 1)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb39518 : Safe b39518 := vs b39518 (jn (vg cb39518 0 1 1 0) (jn (sg hb39520) (vg cb39518 2 5 96 8696654629680179872957440164926573128330928328726959722599350801920361)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb39517 : Safe b39517 := vs b39517 (jn (sg hb39518) (vg cb39517 1 3 3 1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38156 : Safe b38156 := vs b38156 (jn (vg cb38156 0 1 9 293431) (jn (sg hb38166) (jn (vg cb38156 2 1 1 1) (jn (sg hb38669) (jn (sg hb39517) (vg cb38156 5 1 1 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb38151 : Safe b38151 := vs b38151 (jn (vg cb38151 0 1 4 687) (jn (sg hb38156) (jn (vg cb38151 2 5 31 426668979098303323411819) (vg cb38151 7 1 95 2229269956020198787346842842793350964657506674877870358128696846777663))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hb0 : Safe b0 := vs b0 (jn (vg cb0 0 1 1 0) (jn (sg hb2) (jn (sg hb26610) (jn (vg cb0 3 4 23 82106735676375) (jn (sg hb32337) (jn (sg hb35478) (jn (sg hb37718) (jn (sg hb38006) (jn (sg hb38151) (vg cb0 12 5 32 1542418791977687052437981))))))))))
theorem with281_initial_absent : ¬ Counterexample b0 := hb0
end FleetCertificate.ForestChunks

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  apply FleetInitialSupport.solution_of_root_exclusions
  · change ¬ FleetCertificate.Counterexample FleetCertificate.no383Initial
    exact FleetCertificate.ForestChunks.no383_initial_absent
  · change ¬ FleetCertificate.Counterexample FleetCertificate.with281Initial
    exact FleetCertificate.ForestChunks.with281_initial_absent
