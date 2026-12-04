import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-!
# The force383 reduction

After the forced primes are removed, a counterexample satisfies one of two
residual balances. A forest of prime successors bounds each Euler product.
Composite terminal costs use two prime factors. Pure terminal costs use a finite
Mersenne list and a convergent tail. A cached additive estimate or a rounded
product closes each leaf. Each branch checks the complete ordered list of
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

theorem odd_component_dvd {a d k D n : ℕ}
    (odd : Odd d) (form : n = 2 ^ a * d) (budget : n ∣ 2 ^ k * D) : d ∣ D := by
  have dn : d ∣ n := by rw [form]; exact dvd_mul_left d (2 ^ a)
  have total : d ∣ 2 ^ k * D := dn.trans budget
  exact ((Nat.coprime_two_right.mpr odd).pow_right k).dvd_of_dvd_mul_left total

end FleetDivisorEnumeration

end

section

namespace FleetSuccessorCertificates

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
    simp [zero] at positive
  have cz : c ≠ 0 := by
    intro zero
    simp [zero] at positive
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


theorem charge_one_le (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    1 ≤ charge composite r := refinedCharge_one_le composite r hr

theorem charge_nonneg (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    0 ≤ charge composite r := refinedCharge_nonneg composite r hr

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
    field_simp [den]; ring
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
    simp only [List.all_cons, head, tail]; rfl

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

def collectValidChildren {α β : Type*} (active valid : α → Bool) (child : α → β) :
    List α → Option (List β)
  | [] => some []
  | x :: xs =>
      if active x then
        if valid x then (collectValidChildren active valid child xs).map
          (fun rest => child x :: rest)
        else none
      else collectValidChildren active valid child xs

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
      simp [collectValidChildren, List.all_cons, ha, hv, ih]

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

def forceChildNat {α : Type*} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceChildNat_eq {α : Type*} (n : ℕ) (k : ℕ → α) :
    forceChildNat n k = k n := by
  cases n <;> rfl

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
  | cons d ds ih => simp [List.replicate_succ]

private theorem truncated_filter_empty (xs : List ℕ) (k : ℕ)
    (outside : ∀ d ∈ xs, k < d) : xs.filter (fun d => decide (d ≤ k)) = [] := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have hd := outside d List.mem_cons_self
    have rest := ih (fun q hq => outside q (List.mem_cons_of_mem d hq))
    simp [Nat.not_le_of_gt hd, rest]

theorem truncatedDivisors_eq (L : ℕ) (ps : List ℕ) :
    truncatedDivisors L ps = (divisorList ps).filter (fun d => decide (d ≤ L)) := by
  induction ps with
  | nil => by_cases fit : 1 ≤ L <;> simp [truncatedDivisors, divisorList, fit]
  | cons p ps ih =>
    rw [truncatedDivisors, forceChildTokens_eq, ih, divisorList, List.filter_append]
    by_cases zero : p = 0
    · subst p
      simp only [truncated_map_zero, truncated_divisor_count, if_true]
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

def rawChoicesTruncated (s : State) : List Choice :=
  let U := cutoff s
  forceChildNat U (fun upper =>
    (truncatedDivisors ((upper + 1) / 2) s.tokens).eraseDups.flatMap
      (fun d => choiceRange d s.lower upper exponentLimit 1))

theorem rawChoicesTruncated_eq (s : State) : rawChoicesTruncated s = rawChoices s := by
  rw [← rawChoicesBounded_eq]
  have fit : boundedDivisorFit (cutoff s) = fun d => decide (d ≤ (cutoff s + 1) / 2) :=
    funext (boundedDivisorFit_iff (cutoff s))
  simp only [rawChoicesTruncated, forceChildNat_eq, truncatedDivisors_eq,
    rawChoicesBounded, fit]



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
    simp only [mul_comm, mul_left_comm]

def choiceActiveAt (composite : ℕ → Bool) (N U F : ℕ) (c : Choice) : Bool :=
  decide (0 < F ∧ F ≤ c.value ∧ N ≤ c.value ∧ c.value ≤ U) && !(composite c.value)

theorem choiceActiveAt_eq (composite : ℕ → Bool) (s : State) (c : Choice) :
    choiceActiveAt composite s.lower (cutoff s)
      (abundanceFloor (2 ^ s.exponent) (9 * s.budget)) c = choiceActive composite s c := by
  cases hc : composite c.value <;>
    simp [choiceActiveAt, choiceActive, hc, choice_abundance_lower_iff, and_assoc,
      and_comm]



end FleetCertificate

end

section

namespace FleetCertificate

def childrenCombinedFast (bad : ℕ → Bool) (s : State) : Option (List State) :=
  forceChildNat (cutoff s) (fun U =>
    if decide (s.needDen < s.needNum ∧ U + 1 < 2 ^ exponentLimit ∧ U < huge ∧ 3 < s.lower) then
      forceChildNat (abundanceFloor (2 ^ s.exponent) (9 * s.budget)) (fun F =>
        collectValidChildren (choiceActiveAt bad s.lower U F) (choiceValid s)
          (fun c => c.child s) ((truncatedDivisors ((U + 1) / 2) s.tokens).eraseDups.flatMap
            (fun d => choiceRange d s.lower U exponentLimit 1)))
    else none)

theorem childrenCombinedFast_eq (bad : ℕ → Bool) (s : State) :
    childrenCombinedFast bad s = children bad s := by
  have pred : choiceActiveAt bad s.lower (cutoff s)
      (abundanceFloor (2 ^ s.exponent) (9 * s.budget)) = choiceActive bad s :=
    funext (choiceActiveAt_eq bad s)
  have raw := rawChoicesTruncated_eq s
  simp only [rawChoicesTruncated, forceChildNat_eq] at raw
  rw [← childrenFused_eq]
  simp only [childrenCombinedFast, forceChildNat_eq, pred, raw, childrenFused, stepGate]; rfl

end FleetCertificate

end

section

namespace FleetCertificate



end FleetCertificate

end

section

open scoped BigOperators Classical

namespace FleetCertificate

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
    field_simp [den.ne']; ring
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
  field_simp [hs.ne']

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
private def B := eagerChildrenWith (childrenCombinedFast isComposite)
private def L0 := SharedPrice.hotHybridPureLeaf
private def L1 := SharedPrice.hotPureLeaf
private theorem B_sound (s : State) (cs : List State)
    (accepted : B s = some cs) (bad : Counterexample s) : ∃ t ∈ cs, Counterexample t := by
  have eq : B s = children isComposite s :=
    (eagerChildrenWith_eq (childrenCombinedFast isComposite) s).trans (childrenCombinedFast_eq isComposite s)
  exact children_sound isComposite (@W20ShortFactorDispatch.isComposite_sound)
    s cs (eq.symm.trans accepted) bad
private theorem sm : smallPureCheck isComposite = true := by decide +kernel
private theorem block (ops : List ℕ) (xs : List State)
    (h : checkPlan L0 L1 B ops xs = true) : Every xs :=
  checkPlan_sound Counterexample L0 L1 B
    (SharedPrice.hotHybridPureLeaf_sound sm)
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


/-- The low six bits record the dyadic exponent. The remaining bits record the
    candidate prime. A split accepts this proposed vector only when the actual
    child function returns precisely these states in this order. -/
private def cv (s : State) (entries : List ℕ) : List State :=
  entries.map (fun x => child s (x/64) (x%64))

private def sliceG (xs : List State) (offset count : ℕ) : List State :=
  (xs.drop offset).take count


/-- The proposition checked for each recorded group of at most 96 opcodes. -/
private abbrev fg (xs : List State) (o c n d : ℕ) : Prop :=
  checkPlan L0 L1 B (decodeOpcodes n d) (sliceG xs o c) = true

private theorem ck {P Q : Prop} [Decidable P] (body : P → Q)
    (yes : P := by decide +kernel) : Q := body yes

private theorem cg {xs : List State} {o c n d : ℕ}
    (accepted : fg xs o c n d) : Every (sliceG xs o c) :=
  block _ _ accepted

private def u0 : State := no383Initial
private def v0 := cv u0 [48068,63429,48705,97474,36034,47555,95172,73671,35649,27588,55237,214210,41411,165829]
private def u1 := child u0 751 4
private def v1 := cv u1 [63429,253895,48705,97474,95172,73671,285636,55237,214210,165829]
private def u2 := child u1 761 1
private def v2 := cv u2 [63429,253895,393163,95172,73671,285636,55237,214210,384451]
private def u3 := child u2 991 5
private def v3 := cv u3 [524237,393163,73671,442312,384451,576706,507331]
private def u4 := child u3 1151 7
private def v4 := cv u4 [524237,393163,384451,576706,507331,294594]
private def u5 := child u4 6007 3
private def v5 := cv u5 [524237,393163,2337732,507331]
private def u6 := child u5 6143 11
private def v6 := cv u6 [524237,507331,1572546]
private def u7 := child u6 8191 13
private def v7 := cv u7 [8388561,1572546,16775109]
private def u8 := child u7 24571 2
private def v8 := cv u8 [8388561,33554387,75431882,112116545,16775109,67100615,50321349]
private def u9 := child u8 131071 17
private def v9 := cv u9 [129892299,75431882,112116545,292004034,67100615,268433349]
private def u10 := child u9 1048447 7
private def v10 := cv u10 [1793865669,292004034,3149397965,1170259650,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e10 : Safe u10 := ck fun p1 : B u10 = some v10 ∧ fg v10 0 4 13 3767591834 => ck fun p2 : fg v10 4 1 88 0x1c1cb1602890324d3c587147072c245072438e1278024049e981248b440e28a2961c1d5 => split u10 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e9 : Safe u9 := ck fun p1 : B u9 = some v9 ∧ fg v9 0 4 24 0x1c16484851c6890589 ∧ fg v9 5 1 1 0 => split u9 (jn (cg p1.2.1) (jn (sg e10) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e8 : Safe u8 := ck fun p1 : B u8 = some v8 ∧ fg v8 1 6 85 0x71c6800a58d0484849e8801c68281c6849e02491e08a20183c11 => split u8 (jn (sg e9) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e7 : Safe u7 := ck fun p1 : B u7 = some v7 ∧ fg v7 0 1 1 0 ∧ fg v7 2 1 1 0 => split u7 (jn (cg p1.2.1) (jn (sg e8) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e6 : Safe u6 := ck fun p1 : B u6 = some v6 ∧ fg v6 1 2 21 0x90904961a689 => split u6 (jn (sg e7) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e5 : Safe u5 := ck fun p1 : B u5 = some v5 ∧ fg v5 0 1 4 905 ∧ fg v5 2 2 22 80938642 => split u5 (jn (cg p1.2.1) (jn (sg e6) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e4 : Safe u4 := ck fun p1 : B u4 = some v4 ∧ fg v4 0 2 16 19886913193739 => ck fun p2 : fg v4 3 3 84 0x163849200e28e072449a7859a0088134cd024382c09353038596 => split u4 (jn (cg p1.2) (jn (sg e5) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e3 : Safe u3 := ck fun p1 : B u3 = some v3 ∧ fg v3 0 2 2 6 ∧ fg v3 3 4 8 794 => split u3 (jn (cg p1.2.1) (jn (sg e4) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e2 : Safe u2 := ck fun p1 : B u2 = some v2 ∧ fg v2 1 5 29 0xc0c0161e0c44982c => ck fun p2 : fg v2 6 3 88 0x60912392241c000e492480f0483c0f161cb0482c79a01a0d3434b1668d => split u2 (jn (sg e3) (jn (cg p1.2) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e1 : Safe u1 := ck fun p1 : B u1 = some v1 ∧ fg v1 0 2 61 0x300680d00c9062c583c4c02c1e2a22068f => ck fun p2 : fg v1 3 7 35 0xc44d00680678f0e0b => split u1 (jn (cg p1.2) (jn (sg e2) (cg p2))) p1.1
private def u11 := child u0 563 2
private def v11 := cv u11 [63429,253895,48705,97474,47555,95172,73671,285636,55237,214210,144066]
private def u12 := child u11 991 5
private def v12 := cv u12 [393163,97474,73671,442312,438849,144066]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e12 : Safe u12 := ck fun p1 : B u12 = some v12 ∧ fg v12 0 2 15 103554590 => ck fun p2 : fg v12 2 4 90 0x1e06063861960d032490b0c312481848b24b018924924340e12048383892c3c19a48669113 => split u12 (jn (cg p1.2) (cg p2)) p1.1
private def u13 := child u11 761 1
private def v13 := cv u13 [63429,253895,393163,95172,73671,285636,144066]
private def u14 := child u13 991 5
private def v14 := cv u14 [524237,393163,73671,144066,576452,648513,876609,507331]
private def u15 := child u14 2251 2
private def v15 := cv u15 [524237,393163,876609,507331,1141569,1728706]
private def u16 := child u15 6143 11
private def v16 := cv u16 [524237,2337732,507331,1728706,1572546,2358849]
private def u17 := child u16 7927 3
private def v17 := cv u17 [524237,2337732,4609989,1728706,1572546,2358849]
private def u18 := child u17 8191 13
private def v18 := cv u18 [8388561,2337732,4609989,1728706,1572546,2358849,1048385,12581315]
private def u19 := child u18 24571 2
private def v19 := cv u19 [8388561,33554387,2337732,18702279,4609989,16775109,12581315]
private def u20 := child u19 72031 5
private def v20 := cv u20 [8388561,33554387,50331602,18702279,37404616,16775109,12581315,50321349,9219905]
private def u21 := child u20 131071 17
private def v21 := cv u21 [33554387,50331602,18702279,37404616,97406918,16775109,67100615,12581315,50321349,9219905]
private def u22 := child u21 262111 5
private def v22 := cv u22 [33554387,50331602,18702279,37404616,97406918,50321349,268433349,33550145]
private def u23 := child u22 524287 19
private def v23 := cv u23 [50331602,37404616,97406918,50321349,301928390,268433349,67108673,201326145]
private def u24 := child u23 786271 5
private def v24 := cv u24 [97406918,268433349,67108673,1073739717,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e24 : Safe u24 := ck fun p1 : B u24 = some v24 ∧ fg v24 0 4 95 0x701a071c484868f0668b024340392483871cb03925839a05878e5438240e243848b2cd => ck fun p2 : fg v24 4 1 2 7 => split u24 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e23 : Safe u23 := ck fun p1 : B u23 = some v23 ∧ fg v23 0 3 11 37864587 ∧ fg v23 4 4 18 1476578108 => split u23 (jn (cg p1.2.1) (jn (sg e24) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e22 : Safe u22 := ck fun p1 : B u22 = some v22 ∧ fg v22 1 7 77 0x141c1c4925920e1c122c24240e04c0e3898a3848f0487124d302c0e => split u22 (jn (sg e23) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e21 : Safe u21 := ck fun p1 : B u21 = some v21 ∧ fg v21 0 5 77 0x92c1238916696070480487878048b2cf00d1a00b2c593 => ck fun p2 : fg v21 6 3 21 0xb030712092469a => ck fun p3 : fg v21 9 1 89 0x1c2402412587070e24192243890f03c16012681e68712049e78d0a0c7014b2cb2d1 => split u21 (jn (cg p1.2) (jn (sg e22) (jn (cg p2) (cg p3)))) p1.1
private def u25 := child u20 144061 1
private def v25 := cv u25 [33554387,50331602,18702279,37404616,97406918,16775109,67100615,12581315,50321349]
private def u26 := child u25 262111 5
private def v26 := cv u26 [33554387,50331602,18702279,37404616,97406918,50321349,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e26 : Safe u26 := ck fun p1 : B u26 = some v26 ∧ fg v26 0 6 34 0x2c0e01a01472c1873c1c51d5 => ck fun p2 : fg v26 6 1 69 0x52c2800696016048f341c07068092269e2c038b4d3 => split u26 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e25 : Safe u25 := ck fun p1 : B u25 = some v25 ∧ fg v25 0 5 43 0x29248b2c1c1202c3c3c0b1611 ∧ fg v25 6 3 13 2809080128918 => split u25 (jn (cg p1.2.1) (jn (sg e26) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e20 : Safe u20 := ck fun p1 : B u20 = some v20 ∧ fg v20 1 7 31 388075003854096 => split u20 (jn (sg e21) (jn (cg p1.2) (sg e25))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e19 : Safe u19 := ck fun p1 : B u19 = some v19 ∧ fg v19 0 4 21 2764180571155 ∧ fg v19 5 2 2 3 => split u19 (jn (cg p1.2.1) (jn (sg e20) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e18 : Safe u18 := ck fun p1 : B u18 = some v18 ∧ fg v18 0 4 18 7088425750 ∧ fg v18 5 3 75 0x13140e481c9091a58707091451c916583241490d457006341a58b => split u18 (jn (cg p1.2.1) (jn (sg e19) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e17 : Safe u17 := ck fun p1 : B u17 = some v17 ∧ fg v17 1 5 8 88 => split u17 (jn (sg e18) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e16 : Safe u16 := ck fun p1 : B u16 = some v16 ∧ fg v16 0 2 20 209655961105 ∧ fg v16 3 3 3 0 => split u16 (jn (cg p1.2.1) (jn (sg e17) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e15 : Safe u15 := ck fun p1 : B u15 = some v15 ∧ fg v15 0 1 9 11279 ∧ fg v15 2 4 16 27313818 => split u15 (jn (cg p1.2.1) (jn (sg e16) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e14 : Safe u14 := ck fun p1 : B u14 = some v14 ∧ fg v14 0 3 20 0x1c030796480cb2c3 ∧ fg v14 4 4 12 105064 => split u14 (jn (cg p1.2.1) (jn (sg e15) (cg p1.2.2))) p1.1
private def u27 := child u13 1151 7
private def v27 := cv u27 [524237,253895,144066,576452,294594]
private def u28 := child u27 2251 2
private def v28 := cv u28 [524237,253895,294594]
private def u29 := child u28 3967 7
private def v29 := cv u29 [524237,294594,507713]
private def u30 := child u29 4603 2
private def v30 := cv u30 [524237,4609989,507713]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e30 : Safe u30 := ck fun p1 : B u30 = some v30 ∧ fg v30 0 2 88 0x1471c492162c1c7048e241224f03870e3892c39601c0705249161c49659658242cb1a78d => ck fun p2 : fg v30 2 1 31 0x39249207249002491659258b => split u30 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e29 : Safe u29 := ck fun p1 : B u29 = some v29 ∧ fg v29 0 1 1 0 ∧ fg v29 2 1 8 180935 => split u29 (jn (cg p1.2.1) (jn (sg e30) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e28 : Safe u28 := ck fun p1 : B u28 = some v28 ∧ fg v28 0 1 1 0 ∧ fg v28 2 1 2 199 => split u28 (jn (cg p1.2.1) (jn (sg e29) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e27 : Safe u27 := ck fun p1 : B u27 = some v27 ∧ fg v27 0 2 11 26351130 ∧ fg v27 3 2 2 0 => split u27 (jn (cg p1.2.1) (jn (sg e28) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e13 : Safe u13 := ck fun p1 : B u13 = some v13 ∧ fg v13 1 3 9 9268 ∧ fg v13 5 2 6 794 => split u13 (jn (sg e14) (jn (cg p1.2.1) (jn (sg e27) (cg p1.2.2)))) p1.1
private def u31 := child u11 743 3
private def v31 := cv u31 [393163,48705,97474,73671,144066,190146,285249]
private def u32 := child u31 761 1
private def v32 := cv u32 [524237,393163,144066,576452,190146,760772,285249]
private def u33 := child u32 6143 11
private def v33 := cv u33 [524237,576452,760772,1572546]
private def u34 := child u33 8191 13
private def v34 := cv u34 [576452,760772,1572546,1048385]
private def u35 := child u34 9007 4
private def v35 := cv u35 [760772,1572546,1048385,1152833]
private def u36 := child u35 11887 4
private def v36 := cv u36 [1572546,1048385,1152833,1521473]
private def u37 := child u36 18013 1
private def v37 := cv u37 [8388561,1572546,1521473,9222595]
private def u38 := child u37 24571 2
private def v38 := cv u38 [8388561,33554387,16775109,67100615,24344517,9222595,50321349]
private def u39 := child u38 131071 17
private def v39 := cv u39 [33554387,16775109,67100615,24344517,50321349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e39 : Safe u39 := ck fun p1 : B u39 = some v39 ∧ fg v39 0 1 95 0x38124807072cd0383838a1cd34063839678242c902d300d02490b16261634b07122cd => ck fun p2 : fg v39 1 4 66 0x592584858381c90069e582cb3c1451c90a3961218e243c2c9 => split u39 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e38 : Safe u38 := ck fun p1 : B u38 = some v38 ∧ fg v38 1 6 68 0x7122490c240b2cd071c387121c92c0712492196780183892cb0b1a => split u38 (jn (sg e39) (cg p1.2)) p1.1
private def u40 := child u37 23773 1
private def v40 := cv u40 [8388561,33554387,16775109,67100615,9222595]
private def u41 := child u40 131071 17
private def v41 := cv u41 [33554387,100646856,67100615,194748359,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e41 : Safe u41 := ck fun p1 : B u41 = some v41 => ck fun p2 : fg v41 0 5 96 0x334091201e2cb01848580b12122cd0312781258091278d00b160088d3c24f => split u41 (cg p2) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e40 : Safe u40 := ck fun p1 : B u40 = some v40 ∧ fg v40 1 4 53 0x4920724181c72c1a091a051c4961668d3c1216 => split u40 (jn (sg e41) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e37 : Safe u37 := ck fun p1 : B u37 = some v37 ∧ fg v37 0 1 1 0 ∧ fg v37 3 1 1 0 => split u37 (jn (cg p1.2.1) (jn (sg e38) (jn (sg e40) (cg p1.2.2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e36 : Safe u36 := ck fun p1 : B u36 = some v36 ∧ fg v36 0 2 22 0x240122449658b16 ∧ fg v36 3 1 1 3 => split u36 (jn (cg p1.2.1) (jn (sg e37) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e35 : Safe u35 := ck fun p1 : B u35 = some v35 ∧ fg v35 1 3 5 786 => split u35 (jn (sg e36) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e34 : Safe u34 := ck fun p1 : B u34 = some v34 ∧ fg v34 1 3 3 3 => split u34 (jn (sg e35) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e33 : Safe u33 := ck fun p1 : B u33 = some v33 ∧ fg v33 1 3 3 3 => split u33 (jn (sg e34) (cg p1.2)) p1.1
private def u42 := child u32 2251 2
private def v42 := cv u42 [524237,760772,4564933,2337732,4609989,1728706]
private def u43 := child u42 8191 13
private def v43 := cv u43 [8388561,33554387,12173256,4564933,18702279,37404616,4609989,16775109,12581315]
private def u44 := child u43 131071 17
private def v44 := cv u44 [33554387,50331602,12173256,18702279,37404616,16775109,67100615,12581315]
private def u45 := child u44 190207 8
private def v45 := cv u45 [33554387,50331602,18702279,37404616,16775109,67100615,12581315,73039425]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e45 : Safe u45 := ck fun p1 : B u45 = some v45 => ck fun p2 : fg v45 0 7 96 0x5858e00247039200e49659e1c003925960496a9e0192032cb01600b4d306011 => ck fun p3 : fg v45 7 1 1 0 => split u45 (jn (cg p2) (cg p3)) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e44 : Safe u44 := ck fun p1 : B u44 = some v44 ∧ fg v44 0 2 2 0 ∧ fg v44 3 5 21 56574348604 => split u44 (jn (cg p1.2.1) (jn (sg e45) (cg p1.2.2))) p1.1
private def u46 := child u43 72031 5
private def v46 := cv u46 [8388561,33554387,50331602,12173256,18702279,37404616,16775109,67100615,12581315,9219905]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e46 : Safe u46 := ck fun p1 : B u46 = some v46 ∧ fg v46 0 3 72 0x34243838059a0c38638a58880d220006588910384962cf0d => ck fun p2 : fg v46 3 3 63 0x12492090648a123812487038706484872c14d1a1c0b3c1c9451 => ck fun p3 : fg v46 6 4 64 0xa1c39a0f0a0e883890b240502c24d0d2c280b0a3838944f => split u46 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e43 : Safe u43 := ck fun p1 : B u43 = some v43 ∧ fg v43 1 5 31 0xa247120e383966807822 ∧ fg v43 7 2 6 13 => split u43 (jn (sg e44) (jn (cg p1.2.1) (jn (sg e46) (cg p1.2.2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e42 : Safe u42 := ck fun p1 : B u42 = some v42 ∧ fg v42 1 5 72 0x38071a0389147129a200079e7819200c245925890b2c48f => split u42 (jn (sg e43) (cg p1.2)) p1.1
private def u47 := child u32 2971 2
private def v47 := cv u47 [524237,393163,576452,2337732,1521091]
private def u48 := child u47 8191 13
private def v48 := cv u48 [576452,2337732,1521091,6084549,1048385]
private def u49 := child u48 9007 4
private def v49 := cv u49 [8388561,33554387,18702279,37404616,6084549,24338375,9126852,16775109,12581315]
private def u50 := child u49 131071 17
private def v50 := cv u50 [33554387,50331602,18702279,37404616,24338375,9126852,73015239,16775109,67100615,12581315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e50 : Safe u50 := ck fun p1 : B u50 = some v50 ∧ fg v50 0 7 92 0x1c091a58b09002cb1618120b2c3922c9024091a58d0d34d0069a048b00f => ck fun p2 : fg v50 7 3 88 0x90b244801604cd000e245872c504859e780580e25134092438b048353 => split u50 (jn (cg p1.2) (cg p2)) p1.1
private def u51 := child u49 95071 5
private def v51 := cv u51 [8388561,33554387,50331602,18702279,37404616,16775109,67100615,12581315,48676291,73014466]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e51 : Safe u51 := ck fun p1 : B u51 = some v51 ∧ fg v51 0 3 87 0x48058f0092cb34032c5911416160d068e247048e02920a583cb092c5834d => ck fun p2 : fg v51 3 2 20 0xc1c4890e5962cb => ck fun p3 : fg v51 5 2 84 0x241cb071224700596242c38d440b071c05816070b16093c09122491474d3 => ck fun p4 : fg v51 7 3 19 0xc3807122cb2cb => split u51 (jn (cg p1.2) (jn (cg p2) (jn (cg p3) (cg p4)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e49 : Safe u49 := ck fun p1 : B u49 = some v49 ∧ fg v49 1 3 3 0 ∧ fg v49 5 4 16 6992184082 => split u49 (jn (sg e50) (jn (cg p1.2.1) (jn (sg e51) (cg p1.2.2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e48 : Safe u48 := ck fun p1 : B u48 = some v48 ∧ fg v48 1 4 45 0x38e3838e07070e79e004cf0f02431a => split u48 (jn (sg e49) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e47 : Safe u47 := ck fun p1 : B u47 = some v47 ∧ fg v47 1 4 56 0x16002cd044d01c49619e1a122c01c92458d => split u47 (jn (sg e48) (cg p1.2)) p1.1
private def u52 := child u32 4457 1
private def v52 := cv u52 [524237,576452,1140930]
private def u53 := child u52 8191 13
private def v53 := cv u53 [576452,1140930,1048385]
private def u54 := child u53 9007 4
private def v54 := cv u54 [1140930,1048385,1152833]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e54 : Safe u54 := ck fun p1 : B u54 = some v54 ∧ fg v54 0 1 66 0x62c060e0048b2c1c30d0062c34f34122cd34032490b1e789 => ck fun p2 : fg v54 1 2 35 0x907242c3431a2c2cb019258b => split u54 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e53 : Safe u53 := ck fun p1 : B u53 = some v53 ∧ fg v53 1 2 2 0 => split u53 (jn (sg e54) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e52 : Safe u52 := ck fun p1 : B u52 = some v52 ∧ fg v52 1 2 2 0 => split u52 (jn (sg e53) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e32 : Safe u32 := ck fun p1 : B u32 = some v32 ∧ fg v32 0 1 18 0x306060e2458d34b ∧ fg v32 3 1 1 3 ∧ fg v32 5 1 1 0 => split u32 (jn (cg p1.2.1) (jn (sg e33) (jn (sg e42) (jn (cg p1.2.2.1) (jn (sg e47) (jn (cg p1.2.2.2) (sg e52))))))) p1.1
private def u55 := child u31 1523 2
private def v55 := cv u55 [524237,393163,144066,576452,190146,285249,389826,584769]
private def u56 := child u55 2251 2
private def v56 := cv u56 [524237,393163,190146,760772,285249,389826,584769]
private def u57 := child u56 2971 2
private def v57 := cv u57 [524237,393163,389826,584769,1521091]
private def u58 := child u57 6091 2
private def v58 := cv u58 [524237,393163,1728706,1521091]
private def u59 := child u58 6143 11
private def v59 := cv u59 [524237,4609989,1521091,1572546]
private def u60 := child u59 8191 13
private def v60 := cv u60 [8388561,33554387,4609989,6084549,24338375,12474309,16775109]
private def u61 := child u60 131071 17
private def v61 := cv u61 [33554387,24338375,12474309,100646856,16775109,67100615]
private def u62 := child u61 194911 5
private def v62 := cv u62 [33554387,24338375,100646856,67100615,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e62 : Safe u62 := ck fun p1 : B u62 = some v62 => ck fun p2 : fg v62 0 5 96 0x1c724031234000d249343cd0d00483891a091e048d00c1920e780649a227878d => split u62 (cg p2) p1
private def u63 := child u61 262111 5
private def v63 := cv u63 [33554387,24338375,100646856,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e63 : Safe u63 := ck fun p1 : B u63 = some v63 ∧ fg v63 0 3 61 0x1239601c292580b01c1259a880e48882c581224d343 => ck fun p2 : fg v63 3 1 36 0x34091214680924916443cb => split u63 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e61 : Safe u61 := ck fun p1 : B u61 = some v61 ∧ fg v61 0 2 13 12797590 ∧ fg v61 3 1 1 0 ∧ fg v61 5 1 1 0 => split u61 (jn (cg p1.2.1) (jn (sg e62) (jn (cg p1.2.2.1) (jn (sg e63) (cg p1.2.2.2))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e60 : Safe u60 := ck fun p1 : B u60 = some v60 ∧ fg v60 1 6 95 0x18052490b1a1a0c0b12090512240485960e38d0580c92c2cd1a0c58d440e2c492012696 => split u60 (jn (sg e61) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e59 : Safe u59 := ck fun p1 : B u59 = some v59 ∧ fg v59 1 3 25 0x301c5834d160d16 => split u59 (jn (sg e60) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e58 : Safe u58 := ck fun p1 : B u58 = some v58 ∧ fg v58 0 1 51 0x180d069e3404961603c88780d0f ∧ fg v58 2 2 2 0 => split u58 (jn (cg p1.2.1) (jn (sg e59) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e57 : Safe u57 := ck fun p1 : B u57 = some v57 ∧ fg v57 0 2 35 0x2470d0c5868d0634b0580cf ∧ fg v57 3 2 2 0 => split u57 (jn (cg p1.2.1) (jn (sg e58) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e56 : Safe u56 := ck fun p1 : B u56 = some v56 ∧ fg v56 0 2 2 0 ∧ fg v56 3 4 10 106456454 => split u56 (jn (cg p1.2.1) (jn (sg e57) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e55 : Safe u55 := ck fun p1 : B u55 = some v55 ∧ fg v55 0 2 2 0 ∧ fg v55 3 5 15 26356766 => split u55 (jn (cg p1.2.1) (jn (sg e56) (cg p1.2.2))) p1.1
private def u64 := child u31 1151 7
private def v64 := cv u64 [524237,144066,576452,190146,294594]
private def u65 := child u64 2251 2
private def v65 := cv u65 [524237,190146,760772,294594]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e65 : Safe u65 := ck fun p1 : B u65 = some v65 ∧ fg v65 0 3 92 0x386062870924924121c012596592683891c3921678b01859602cb0059668b0c68242c696 => ck fun p2 : fg v65 3 1 13 1213772361 => split u65 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e64 : Safe u64 := ck fun p1 : B u64 = some v64 ∧ fg v64 0 1 1 0 ∧ fg v64 2 3 19 6908746765846 => split u64 (jn (cg p1.2.1) (jn (sg e65) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e31 : Safe u31 := ck fun p1 : B u31 = some v31 ∧ fg v31 0 1 1 0 ∧ fg v31 4 3 11 1181965 => split u31 (jn (cg p1.2.1) (jn (sg e32) (jn (sg e55) (jn (sg e64) (cg p1.2.2))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e11 : Safe u11 := ck fun p1 : B u11 = some v11 ∧ fg v11 1 1 1 0 ∧ fg v11 3 1 4 11 ∧ fg v11 5 6 23 0xcb016030cd1e0c9 => split u11 (jn (sg e12) (jn (cg p1.2.1) (jn (sg e13) (jn (cg p1.2.2.1) (jn (sg e31) (cg p1.2.2.2)))))) p1.1
private def u66 := child u0 743 3
private def v66 := cv u66 [48068,48705,97474,73671,55237,190146]
private def u67 := child u66 751 4
private def v67 := cv u67 [393163,48705,97474,73671,55237,190146,285249,384451]
private def u68 := child u67 1151 7
private def v68 := cv u68 [524237,393163,97474,190146,285249,384451,576706,294594]
private def u69 := child u68 1523 2
private def v69 := cv u69 [524237,190146,760772,384451,294594,389826]
private def u70 := child u69 2971 2
private def v70 := cv u70 [524237,384451,294594,389826,1521091]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e70 : Safe u70 := ck fun p1 : B u70 = some v70 ∧ fg v70 0 2 91 0x6005892c18340709062491a1e59a0604858901a1668d340c34f1e686792196 => ck fun p2 : fg v70 2 3 19 0x3240c909062c2cd => split u70 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e69 : Safe u69 := ck fun p1 : B u69 = some v69 ∧ fg v69 0 1 1 0 ∧ fg v69 2 4 33 0x62cd0624914586924858686 => split u69 (jn (cg p1.2.1) (jn (sg e70) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e68 : Safe u68 := ck fun p1 : B u68 = some v68 ∧ fg v68 0 2 2 0 ∧ fg v68 3 5 16 103155139343 => split u68 (jn (cg p1.2.1) (jn (sg e69) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e67 : Safe u67 := ck fun p1 : B u67 = some v67 ∧ fg v67 0 2 91 0x648d02c3400090120f1a3402468f3c0d340601a2681a7860b240cb2a => ck fun p2 : fg v67 2 1 13 200977 ∧ fg v67 4 4 4 195 => split u67 (jn (cg p1.2) (jn (cg p2.1) (jn (sg e68) (cg p2.2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e66 : Safe u66 := ck fun p1 : B u66 = some v66 ∧ fg v66 1 5 12 13680843 => split u66 (jn (sg e67) (cg p1.2)) p1.1
private def u71 := child u0 557 1
private def v71 := cv u71 [48068,48705,97474,36034,73671]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e71 : Safe u71 := ck fun p1 : B u71 = some v71 ∧ fg v71 0 3 31 0x1c180c4406482cb01678f => ck fun p2 : fg v71 3 2 80 0x90244861a3891a12071c48b03891c392120b120580c934068d1a48d3490f => split u71 (jn (cg p1.2) (cg p2)) p1.1
private def u72 := child u0 431 4
private def v72 := cv u72 [48068,63429,253895,48705,97474,36034,47555,95172,110274,330946]
private def u73 := child u72 751 4
private def v73 := cv u73 [524237,63429,253895,503873,393163,48705,97474,95172,110274,330946,384451,576706]
private def u74 := child u73 991 5
private def v74 := cv u74 [524237,393163,1765318,330946,661955,384451,576706,507331]
private def u75 := child u74 6143 11
private def v75 := cv u75 [524237,1765318,507331,1572546]
private def u76 := child u75 8191 13
private def v76 := cv u76 [8388561,1765318,12208193,1572546,1048385]
private def u77 := child u76 24571 2
private def v77 := cv u77 [8388561,1765318,14012610,12208193,16775109]
private def u78 := child u77 27583 6
private def v78 := cv u78 [33554387,129892299,95262785,67100615,50321349,225959879]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e78 : Safe u78 := ck fun p1 : B u78 = some v78 ∧ fg v78 0 4 80 0x1606160b0691051c381c492682c28a0b2c51451c189092cd048b00b2c12695 => ck fun p2 : fg v78 4 2 43 0x38e48e2921c51c160705921cb243963c3848f => split u78 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e77 : Safe u77 := ck fun p1 : B u77 = some v77 ∧ fg v77 0 1 5 13 ∧ fg v77 2 3 3 0 => split u77 (jn (cg p1.2.1) (jn (sg e78) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e76 : Safe u76 := ck fun p1 : B u76 = some v76 ∧ fg v76 0 3 7 410 ∧ fg v76 4 1 21 11995771853 => split u76 (jn (cg p1.2.1) (jn (sg e77) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e75 : Safe u75 := ck fun p1 : B u75 = some v75 ∧ fg v75 1 3 12 1444630 => split u75 (jn (sg e76) (cg p1.2)) p1.1
private def u79 := child u74 6007 3
private def v79 := cv u79 [524237,393163,3121095,1765318,661955,507331]
private def u80 := child u79 8191 13
private def v80 := cv u80 [8388561,3121095,12484553,1765318,12177350,9226691,1048385,12581315]
private def u81 := child u80 16381 1
private def v81 := cv u81 [8388561,33554387,50331602,12484553,49938379,14012610,21018945,12177350,48709576,9226691,36906949,25161155]
private def u82 := child u81 131071 17
private def v82 := cv u82 [33554387,50331602,12484553,49938379,14012610,21018945,129892299,12177350,48709576,9226691,36906949,73813958,25161155]
private def u83 := child u82 218947 2
private def v83 := cv u83 [33554387,50331602,129892299,48709576,36906949,73813958,25161155,268433349]
private def u84 := child u83 524287 19
private def v84 := cv u84 [50331602,129892299,48709576,73813958,268433349,448403397,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e84 : Safe u84 := ck fun p1 : B u84 = some v84 ∧ fg v84 0 6 71 0xe018a3838e1c91c1c91268f1a0b00d241201a59e1c2448589071cd => ck fun p2 : fg v84 6 2 59 0xc0580649249a0e39a0d03405960059e07341cf0f => split u84 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e83 : Safe u83 := ck fun p1 : B u83 = some v83 ∧ fg v83 1 7 20 0xe0512586960 => split u83 (jn (sg e84) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e82 : Safe u82 := ck fun p1 : B u82 = some v82 ∧ fg v82 0 4 87 0x3c0680c683c51c2c0c2cd0e240616583891d11134b02412160c90242d5 => ck fun p2 : fg v82 5 8 85 0x485920068687090480e029a6858712583893c69a000783c3c69209 => split u82 (jn (cg p1.2) (jn (sg e83) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e81 : Safe u81 := ck fun p1 : B u81 = some v81 ∧ fg v81 1 11 44 0x181259a16582c9048003d10 => split u81 (jn (sg e82) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e80 : Safe u80 := ck fun p1 : B u80 = some v80 ∧ fg v80 0 6 62 0xb0091c065925834f0d0634d0c2c0c2c26a8 ∧ fg v80 7 1 1 0 => split u80 (jn (cg p1.2.1) (jn (sg e81) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e79 : Safe u79 := ck fun p1 : B u79 = some v79 ∧ fg v79 1 5 36 0x489242c912581a786809 => split u79 (jn (sg e80) (cg p1.2)) p1.1
private def u85 := child u74 7927 3
private def v85 := cv u85 [524237,3121095,1765318,661955,576706]
private def u86 := child u85 8191 13
private def v86 := cv u86 [8388561,3121095,1765318,661955,576706,1048385]
private def u87 := child u86 16381 1
private def v87 := cv u87 [8388561,3121095,12484553,1765318,14012610,12208193]
private def u88 := child u87 27583 6
private def v88 := cv u88 [8388561,33554387,50331602,12484553,49938379,12208193,18456519,25161155,14122435]
private def u89 := child u88 131071 17
private def v89 := cv u89 [33554387,50331602,12484553,49938379,12208193,18456519,73249474,25161155,14122435]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e89 : Safe u89 := ck fun p1 : B u89 = some v89 ∧ fg v89 0 4 68 0x90b145240586818092459a0242c9240592687a258900f => ck fun p2 : fg v89 4 4 45 0xe06480049668385824f34380583cf => ck fun p3 : fg v89 8 1 52 0x160d24002478a2c3890d2c01a00b4d5 => split u89 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e88 : Safe u88 := ck fun p1 : B u88 = some v88 ∧ fg v88 1 8 23 64430366928 => split u88 (jn (sg e89) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e87 : Safe u87 := ck fun p1 : B u87 = some v87 ∧ fg v87 0 3 8 15 ∧ fg v87 4 2 2 0 => split u87 (jn (cg p1.2.1) (jn (sg e88) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e86 : Safe u86 := ck fun p1 : B u86 = some v86 ∧ fg v86 0 4 85 0x18002c2c696034b0090e4960392001258d048d2c1259a68668679e03c => ck fun p2 : fg v86 4 1 54 0x240b0b1414582c34d03921c3870e1c4962c28916351 => split u86 (jn (cg p1.2) (jn (cg p2) (sg e87))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e85 : Safe u85 := ck fun p1 : B u85 = some v85 ∧ fg v85 1 4 4 0 => split u85 (jn (sg e86) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e74 : Safe u74 := ck fun p1 : B u74 = some v74 ∧ fg v74 0 1 15 0x7120c9122430f ∧ fg v74 2 3 22 81162791063061910 ∧ fg v74 6 1 1 0 => split u74 (jn (cg p1.2.1) (jn (sg e75) (jn (cg p1.2.2.1) (jn (sg e79) (jn (cg p1.2.2.2) (sg e85)))))) p1.1
private def u90 := child u73 1523 2
private def v90 := cv u90 [524237,253895,110274,384451,389826]
private def u91 := child u90 3967 7
private def v91 := cv u91 [524237,384451,389826,507713]
private def u92 := child u91 6007 3
private def v92 := cv u92 [524237,1765318,389826,507713]
private def u93 := child u92 6091 2
private def v93 := cv u93 [524237,1765318,507713]
private def u94 := child u93 8191 13
private def v94 := cv u94 [8388561,33554387,8124357,12474309,16775109,67100615]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e94 : Safe u94 := ck fun p1 : B u94 = some v94 ∧ fg v94 0 3 94 0x90122c2c924b03809048b1a2cb04838245890e04852c1209163469a0163449a34d => ck fun p2 : fg v94 3 3 26 0x90705242c2c712582cb => split u94 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e93 : Safe u93 := ck fun p1 : B u93 = some v93 ∧ fg v93 1 2 19 7921073198843034 => split u93 (jn (sg e94) (cg p1.2)) p1.1
private def u95 := child u92 7933 1
private def v95 := cv u95 [524237,1765318,4061635]
private def u96 := child u95 8191 13
private def v96 := cv u96 [8388561,1765318,4061635,16775109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e96 : Safe u96 := ck fun p1 : B u96 = some v96 => ck fun p2 : fg v96 0 4 96 0xb0692492161a0240340f2c0d0164844d04801a059a780061a69a79a => split u96 (cg p2) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e95 : Safe u95 := ck fun p1 : B u95 = some v95 ∧ fg v95 1 2 2 0 => split u95 (jn (sg e96) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e92 : Safe u92 := ck fun p1 : B u92 = some v92 ∧ fg v92 0 2 2 3 => split u92 (jn (cg p1.2) (jn (sg e93) (sg e95))) p1.1
private def u97 := child u91 6091 2
private def v97 := cv u97 [524237,1765318,507713]
private def u98 := child u97 7933 1
private def v98 := cv u98 [524237,1765318,4061635]
private def u99 := child u98 8191 13
private def v99 := cv u99 [8388561,1765318,12474309,4061635,16775109]
private def u100 := child u99 27583 6
private def v100 := cv u100 [8388561,33554387,12474309,4061635,16775109,14122435]
private def u101 := child u100 131071 17
private def v101 := cv u101 [33554387,12474309,64987079,16775109,67100615,14122435]
private def u102 := child u101 194911 5
private def v102 := cv u102 [33554387,64987079,16775109,67100615,225959879]
private def u103 := child u102 524287 19
private def v103 := cv u103 [393740237,64987079,67100615,225959879,268433349,67108673]
private def u104 := child u103 1048447 7
private def v104 := cv u104 [393740237,225959879,268433349,67108673,1073739717,134201153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e104 : Safe u104 := ck fun p1 : B u104 = some v104 ∧ fg v104 0 5 15 954207514 => ck fun p2 : fg v104 5 1 84 0x24030e038489341a1a680342c92cd3424061c091229218382491634d1e68f => split u104 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e103 : Safe u103 := ck fun p1 : B u103 = some v103 ∧ fg v103 0 2 39 0xd0003092cd1a1e78f1e ∧ fg v103 3 3 12 726572 => split u103 (jn (cg p1.2.1) (jn (sg e104) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e102 : Safe u102 := ck fun p1 : B u102 = some v102 ∧ fg v102 1 4 14 7633830859 => split u102 (jn (sg e103) (cg p1.2)) p1.1
private def u105 := child u101 262111 5
private def v105 := cv u105 [33554387,64987079,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e105 : Safe u105 := ck fun p1 : B u105 = some v105 ∧ fg v105 0 2 15 492365 => ck fun p2 : fg v105 2 1 84 0xa3920e3920cd00e24b051c38e58307241249a0d1c480c01c4965923403162cf4444d => split u105 (jn (cg p1.2) (cg p2)) p1.1
private def u106 := child u101 220663 3
private def v106 := cv u106 [33554387,64987079,16775109,67100615]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e106 : Safe u106 := ck fun p1 : B u106 = some v106 => ck fun p2 : fg v106 0 2 96 0x1c9032c34340125800e39258d3c341c1cb003925800e4873400924b2cf3c4478f => ck fun p3 : fg v106 2 2 8 51979 => split u106 (jn (cg p2) (cg p3)) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e101 : Safe u101 := ck fun p1 : B u101 = some v101 ∧ fg v101 0 1 1 0 ∧ fg v101 2 1 1 0 ∧ fg v101 4 1 1 0 => split u101 (jn (cg p1.2.1) (jn (sg e102) (jn (cg p1.2.2.1) (jn (sg e105) (jn (cg p1.2.2.2) (sg e106)))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e100 : Safe u100 := ck fun p1 : B u100 = some v100 ∧ fg v100 1 5 66 0x30d02c1c0624924b12064871c48070649a68b2c049668192161e => split u100 (jn (sg e101) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e99 : Safe u99 := ck fun p1 : B u99 = some v99 ∧ fg v99 0 1 1 0 ∧ fg v99 2 3 3 0 => split u99 (jn (cg p1.2.1) (jn (sg e100) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e98 : Safe u98 := ck fun p1 : B u98 = some v98 ∧ fg v98 1 2 2 0 => split u98 (jn (sg e99) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e97 : Safe u97 := ck fun p1 : B u97 = some v97 ∧ fg v97 0 2 2 3 => split u97 (jn (cg p1.2) (sg e98)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e91 : Safe u91 := ck fun p1 : B u91 = some v91 ∧ fg v91 0 1 1 0 ∧ fg v91 3 1 1 3 => split u91 (jn (cg p1.2.1) (jn (sg e92) (jn (sg e97) (cg p1.2.2)))) p1.1
private def u107 := child u90 1723 2
private def v107 := cv u107 [524237,4063179]
private def u108 := child u107 8191 13
private def v108 := cv u108 [8388561,33554387,16252877,11919811,14114759,16775109]
private def u109 := child u108 131071 17
private def v109 := cv u109 [33554387,16252877,11919811,14114759,16775109,67100615]
private def u110 := child u109 253951 13
private def v110 := cv u110 [33554387,67100615,268433349,32505665]
private def u111 := child u110 524287 19
private def v111 := cv u111 [393740237,67100615,268433349,520091589,67108673]
private def u112 := child u111 1048447 7
private def v112 := cv u112 [393740237,1596981198,268433349,520091589,2080366535,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e112 : Safe u112 := ck fun p1 : B u112 = some v112 ∧ fg v112 0 2 43 0x1c9240e1259a059a06031a6888f => ck fun p2 : fg v112 2 4 70 0x2c04960a2921c28164873414924f03838e48a3851c1c92c12386161cd451 => split u112 (jn (cg p1.2) (cg p2)) p1.1
private def u113 := child u111 1048573 1
private def v113 := cv u113 [393740237,1596981198,268433349,520091589,2080366535]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e113 : Safe u113 := ck fun p1 : B u113 = some v113 => ck fun p2 : fg v113 0 5 96 0x16038e1c90b1c514b0648141c92c59e0c1c1c72428e0e496058e0b06849a7a2001922cb01678d => split u113 (cg p2) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e111 : Safe u111 := ck fun p1 : B u111 = some v111 ∧ fg v111 0 1 1 0 ∧ fg v111 2 2 2 0 => split u111 (jn (cg p1.2.1) (jn (sg e112) (jn (cg p1.2.2) (sg e113)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e110 : Safe u110 := ck fun p1 : B u110 = some v110 ∧ fg v110 1 3 18 89932397161483 => split u110 (jn (sg e111) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e109 : Safe u109 := ck fun p1 : B u109 = some v109 ∧ fg v109 0 1 11 117622155 ∧ fg v109 2 4 83 0x68180e091659614482c49e079a0340f001a58162c1679a0912249 => split u109 (jn (cg p1.2.1) (jn (sg e110) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e108 : Safe u108 := ck fun p1 : B u108 = some v108 ∧ fg v108 1 5 84 0x1c7120489242490091c9122c592090e0b2c24d09341c485092c681c124891c48b1a => split u108 (jn (sg e109) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e107 : Safe u107 := ck fun p1 : B u107 = some v107 ∧ fg v107 1 1 1 0 => split u107 (jn (sg e108) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e90 : Safe u90 := ck fun p1 : B u90 = some v90 ∧ fg v90 0 1 1 0 ∧ fg v90 3 2 6 25737 => split u90 (jn (cg p1.2.1) (jn (sg e91) (jn (sg e107) (cg p1.2.2)))) p1.1
private def u114 := child u73 1723 2
private def v114 := cv u114 [524237,253895,503873,393163,761799,384451,576706,661569]
private def u115 := child u114 3967 7
private def v115 := cv u115 [524237,393163,384451,576706,661569,507713,1523265]
private def u116 := child u115 6007 3
private def v116 := cv u116 [524237,393163,661569,507713,1523265]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e116 : Safe u116 := ck fun p1 : B u116 = some v116 ∧ fg v116 0 3 45 0x65858b00916680cf03434b05818f => ck fun p2 : fg v116 3 2 82 0x3cd0489032a0091c51c916120912091c059258122c934d0c4859a3cd => split u116 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e115 : Safe u115 := ck fun p1 : B u115 = some v115 ∧ fg v115 0 2 90 0x49207245838121658034d072c50724724160e242cb3d10018f441e0cb2432c0d => ck fun p2 : fg v115 3 4 15 2959183660 => split u115 (jn (cg p1.2) (jn (sg e116) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e114 : Safe u114 := ck fun p1 : B u114 = some v114 ∧ fg v114 0 1 1 3 ∧ fg v114 2 6 21 0xc24b06482cf06 => split u114 (jn (cg p1.2.1) (jn (sg e115) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e73 : Safe u73 := ck fun p1 : B u73 = some v73 ∧ fg v73 0 1 1 0 ∧ fg v73 2 4 61 0x481c48e0e0605834492592245961890c34f0d003413 ∧ fg v73 7 1 4 651 ∧ fg v73 9 3 3 0 => split u73 (jn (cg p1.2.1) (jn (sg e74) (jn (cg p1.2.2.1) (jn (sg e90) (jn (cg p1.2.2.2.1) (jn (sg e114) (cg p1.2.2.2.2))))))) p1.1
private def u117 := child u72 563 2
private def v117 := cv u117 [524237,253895,503873,110274,144066,576452]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e117 : Safe u117 := ck fun p1 : B u117 = some v117 ∧ fg v117 0 4 35 0xe18624914380334682c5926819216 => ck fun p2 : fg v117 4 2 66 0x181890b2c01216583341c509241607240b0b2cf1e062cb2c24b => split u117 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e72 : Safe u72 := ck fun p1 : B u72 = some v72 ∧ fg v72 1 4 57 0x583122c0324489241258f0068033470e4871c58d11 ∧ fg v72 6 4 29 0x5804922c0161a68d => split u72 (jn (sg e73) (jn (cg p1.2.1) (jn (sg e117) (cg p1.2.2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e0 : Safe u0 := ck fun p1 : B u0 = some v0 ∧ fg v0 1 3 20 0x60b0247440c90cb ∧ fg v0 6 2 4 18 ∧ fg v0 10 4 8 197067 => split u0 (jn (sg e1) (jn (cg p1.2.1) (jn (sg e11) (jn (sg e66) (jn (cg p1.2.2.1) (jn (sg e71) (jn (sg e72) (cg p1.2.2.2)))))))) p1.1
theorem no383_initial_absent : ¬ Counterexample u0 := e0
private def u118 : State := with281Initial
private def v118 := cv u118 [524237,71874,63429,253895,503873,393163,215746,48705,97474,47555,95172,73671,285636,55237,442312,438849,214210]
private def u119 := child u118 1123 2
private def v119 := cv u119 [524237,253895,503873,393163,761799,1170372,285636,442312,438849,1755587,214210,1714117,431169,1724867]
private def u120 := child u119 3967 7
private def v120 := cv u120 [524237,393163,3121095,1170372,442312,1769418,438849,1755587,431169,1724867,2587330,507713,1523265]
private def u121 := child u120 6143 11
private def v121 := cv u121 [524237,3121095,4718541,1170372,431169,1724867,2587330,507713,1523265,1572546,2358849]
private def u122 := child u121 8191 13
private def v122 := cv u122 [8388561,3121095,12484553,4718541,18874319,9199559,1724867,2587330,8124357,1523265,9139906,1572546,2358849,7076673,16775109,12581315]
private def u123 := child u122 48767 7
private def v123 := cv u123 [8388561,33554387,9199559,8124357,16775109,12581315,18726465]
private def u124 := child u123 131071 17
private def v124 := cv u124 [33554387,50331602,9199559,16775109,67100615,12581315,18726465]
private def u125 := child u124 143743 7
private def v125 := cv u125 [33554387,50331602,129990601,100646856,150970311,16775109,67100615,12581315,18726465,73596355]
private def u126 := child u125 524287 19
private def v126 := cv u126 [50331602,129990601,100646856,150970311,67100615,199749574,73596355,67108673,201326145]
private def u127 := child u126 786431 18
private def v127 := cv u127 [129990601,100646856,67100615,199749574,268433349,73596355,67108673]
private def u128 := child u127 1048447 7
private def v128 := cv u128 [129990601,100646856,199749574,268433349,73596355,67108673,134201153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e128 : Safe u128 := ck fun p1 : B u128 = some v128 ∧ fg v128 0 5 36 0x70e34d3c2278f0 => ck fun p2 : fg v128 5 2 85 0x1602407249059e0052c243c3123c01a34f44000e072468e5961a691 => split u128 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e127 : Safe u127 := ck fun p1 : B u127 = some v127 ∧ fg v127 0 2 2 0 ∧ fg v127 3 4 9 120 => split u127 (jn (cg p1.2.1) (jn (sg e128) (cg p1.2.2))) p1.1
private def u129 := child u126 1048447 7
private def v129 := cv u129 [129990601,100646856,150970311,199749574,268433349,73596355,67108673,201326145,134201153]
private def u130 := child u129 1048573 1
private def v130 := cv u130 [129990601,100646856,150970311,199749574,299624389,268433349,73596355,134201153]
private def u131 := child u130 1149943 3
private def v131 := cv u131 [129990601,100646856,150970311,199749574,299624389,268433349,134201153,402603585,402651969,441578049]
private def u132 := child u131 1572607 8
private def v132 := cv u132 [129990601,199749574,299624389,268433349,134201153,402603585,402651969,588770755,441578049,603881025]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e132 : Safe u132 := ck fun p1 : B u132 = some v132 => ck fun p2 : fg v132 0 10 96 0x7a2a800000b13002c07002c7934d7000114d7 => split u132 (cg p2) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e131 : Safe u131 := ck fun p1 : B u131 = some v131 ∧ fg v131 0 1 22 1985559 ∧ fg v131 2 8 15 304 => split u131 (jn (cg p1.2.1) (jn (sg e132) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e130 : Safe u130 := ck fun p1 : B u130 = some v130 ∧ fg v130 0 6 45 0x3c001104d5004413 ∧ fg v130 7 1 6 15 => split u130 (jn (cg p1.2.1) (jn (sg e131) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e129 : Safe u129 := ck fun p1 : B u129 = some v129 ∧ fg v129 0 6 53 0x3c00098269804d50022 ∧ fg v129 7 2 2 0 => split u129 (jn (cg p1.2.1) (jn (sg e130) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e126 : Safe u126 := ck fun p1 : B u126 = some v126 ∧ fg v126 1 3 3 0 ∧ fg v126 5 4 36 0x3cf2200d22022 => split u126 (jn (sg e127) (jn (cg p1.2.1) (jn (sg e129) (cg p1.2.2)))) p1.1
private def u133 := child u125 262111 5
private def v133 := cv u133 [33554387,50331602,129990601,100646856,150970311,199749574,18726465,299624389,268433349,73596355,33550145]
private def u134 := child u133 524287 19
private def v134 := cv u134 [50331602,129990601,100646856,150970311,199749574,299624389,268433349,73596355,441578436,67108673,201326145]
private def u135 := child u134 1572607 8
private def v135 := cv u135 [129990601,199749574,299624389,268433349,441578436,1073739717,201326145,603881025]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e135 : Safe u135 := ck fun p1 : B u135 = some v135 ∧ fg v135 0 3 91 0x162470090f2228e09141c380d162c28a5824583a2062c340166870069a09455 => ck fun p2 : fg v135 3 5 10 15 => split u135 (jn (cg p1.2) (cg p2)) p1.1
private def u136 := child u134 1149943 3
private def v136 := cv u136 [129990601,1559887819,100646856,1610350540,150970311,199749574,299624389,268433349,1073739717,201326145,588770755,441578049]
private def u137 := child u136 2031103 9
private def v137 := cv u137 [1610350540,6441402318,4294934473,6441639879,1073739717,588770755,441578049,1039924675]
private def u138 := child u137 9199543 3
private def v138 := cv u138 [1610350540,6441402318,4294934473,6441639879,1073739717,1039924675,3532624449,14130497987]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e138 : Safe u138 := ck fun p1 : B u138 = some v138 ∧ fg v138 0 5 83 0x38e038a3890481470e58b00e06960b070e9ae009ae0165800791 => ck fun p2 : fg v138 5 3 48 0x701c09160a3872c0e0e069ea80455 => split u138 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e137 : Safe u137 := ck fun p1 : B u137 = some v137 ∧ fg v137 0 5 17 76969993 ∧ fg v137 6 2 42 0x16682c0088f3c0392783071cd => split u137 (jn (cg p1.2.1) (jn (sg e138) (cg p1.2.2))) p1.1
private def u139 := child u136 3121087 6
private def v139 := cv u139 [1559887819,1610350540,268433349,1073739717,201326145,588770755,441578049]
private def u140 := child u139 4194271 5
private def v140 := cv u140 [1559887819,1610350540,6441402318,6441639879,1073739717,588770755,4793989571,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e140 : Safe u140 := ck fun p1 : B u140 = some v140 ∧ fg v140 0 5 70 0x901a781203892403c122a05960f0c4a602c2c0324d => ck fun p2 : fg v140 5 3 40 0xb00e489090701601c91612897 => split u140 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e139 : Safe u139 := ck fun p1 : B u139 = some v139 ∧ fg v139 0 2 2 0 ∧ fg v139 3 4 37 0x1e3c0b220902c2cd09 => split u139 (jn (cg p1.2.1) (jn (sg e140) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e136 : Safe u136 := ck fun p1 : B u136 = some v136 ∧ fg v136 1 4 17 30937547674 => ck fun p2 : fg v136 6 6 80 0x2c048b0d1600343c160240592683848b0e0e68781960d1e26 => split u136 (jn (sg e137) (jn (cg p1.2) (jn (sg e139) (cg p2)))) p1.1
private def u141 := child u134 1048573 1
private def v141 := cv u141 [129990601,1559887819,1610350540,150970311,199749574,299624389,268433349,441578436,402651969]
private def u142 := child u141 3121087 6
private def v142 := cv u142 [1559887819,1610350540,268433349,4294934473,441578436,402651969]
private def u143 := child u142 4194271 5
private def v143 := cv u143 [1559887819,1610350540,6441402318,6441639879,4793989571,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e143 : Safe u143 := ck fun p1 : B u143 = some v143 ∧ fg v143 0 5 20 1658931678985 => ck fun p2 : fg v143 5 1 78 0x4838e292070e0e583893c68061a3c0a383921cb0900092c166844997 => split u143 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e142 : Safe u142 := ck fun p1 : B u142 = some v142 ∧ fg v142 0 2 4 18 ∧ fg v142 3 3 3 0 => split u142 (jn (cg p1.2.1) (jn (sg e143) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e141 : Safe u141 := ck fun p1 : B u141 = some v141 ∧ fg v141 0 4 49 0x3800b340b070e4824492341a78240924f ∧ fg v141 5 4 22 9818085922 => split u141 (jn (cg p1.2.1) (jn (sg e142) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e134 : Safe u134 := ck fun p1 : B u134 = some v134 ∧ fg v134 0 2 49 0x1a001e4401452cb355016241258d ∧ fg v134 3 4 11 2360470 ∧ fg v134 8 1 1 0 ∧ fg v134 10 1 1 0 => split u134 (jn (cg p1.2.1) (jn (sg e135) (jn (cg p1.2.2.1) (jn (sg e136) (jn (cg p1.2.2.2.1) (jn (sg e141) (cg p1.2.2.2.2))))))) p1.1
private def u144 := child u133 524221 1
private def v144 := cv u144 [50331602,129990601,100646856,150970311,199749574,299624389,268433349,73596355,441578436]
private def u145 := child u144 1149943 3
private def v145 := cv u145 [129990601,1559887819,100646856,1610350540,150970311,199749574,299624389,268433349,588770755,441578049]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e145 : Safe u145 := ck fun p1 : B u145 = some v145 ∧ fg v145 0 5 74 0x1c907072c072c1838e6814140916051c166a20353090068d3c1cf => ck fun p2 : fg v145 5 5 82 0x901602405926834688802c68480724487030e593048900c93510f => split u145 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e144 : Safe u144 := ck fun p1 : B u144 = some v144 ∧ fg v144 0 7 86 0x481c9006803468a0a28e1490e68092438d45101600d2c052492d109120e589 ∧ fg v144 8 1 1 0 => split u144 (jn (cg p1.2.1) (jn (sg e145) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e133 : Safe u133 := ck fun p1 : B u133 = some v133 ∧ fg v133 1 9 88 0x1a89e03d303824b001a681a00392482cd001a34d3c0f => split u133 (jn (sg e134) (jn (cg p1.2) (sg e144))) p1.1
private def u146 := child u125 292601 1
private def v146 := cv u146 [33554387,129990601,100646856,67100615,73596355]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e146 : Safe u146 := ck fun p1 : B u146 = some v146 ∧ fg v146 0 3 91 0x64848b06838d00247245960078f3404824b090b024b0780e4920c483d311 => ck fun p2 : fg v146 3 2 27 723862569163279 => split u146 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e125 : Safe u125 := ck fun p1 : B u125 = some v125 ∧ fg v125 1 4 4 0 => ck fun p2 : fg v125 6 2 92 0x180e492070724b059e0068d009120d0d03479e88033402c5824b16980f ∧ fg v125 9 1 1 0 => split u125 (jn (sg e126) (jn (cg p1.2) (jn (sg e133) (jn (cg p2.1) (jn (sg e146) (cg p2.2)))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e124 : Safe u124 := ck fun p1 : B u124 = some v124 ∧ fg v124 0 2 6 13 ∧ fg v124 3 4 42 0xf0227806960d003d1 => split u124 (jn (cg p1.2.1) (jn (sg e125) (cg p1.2.2))) p1.1
private def u147 := child u123 126943 5
private def v147 := cv u147 [8388561,33554387,50331602,9199559,16775109,67100615,12581315,18726465]
private def u148 := child u147 131071 17
private def v148 := cv u148 [33554387,50331602,110395337,100646856,150970311,16775109,67100615,12581315,18726465]
private def u149 := child u148 524287 19
private def v149 := cv u149 [50331602,110395337,100646856,150970311,67100615,199749574,268433349,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e149 : Safe u149 := ck fun p1 : B u149 = some v149 ∧ fg v149 0 4 50 0xf000b0b2c0901c91269a01a1678f => ck fun p2 : fg v149 4 5 92 0xf2200f0024780003c00d1e880682d52e00340997 => split u149 (jn (cg p1.2) (cg p2)) p1.1
private def u150 := child u148 262111 5
private def v150 := cv u150 [33554387,50331602,110395337,100646856,150970311,199749574,299624389,268433349,33550145]
private def u151 := child u150 524287 19
private def v151 := cv u151 [110395337,1766326221,100646856,1610350540,150970311,199749574,299624389,1039916999,268433349,1073739717,201326145]
private def u152 := child u151 1572607 8
private def v152 := cv u152 [137438953439,37681627091,42059781826,84119563715,266218766287,113030650689,51539509193,206158036939,154593558473,226052820545]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e152 : Safe u152 := ck fun p1 : B u152 = some v152 ∧ fg v152 0 2 93 0x58120f01c6822120f08800e3c28e4801e05b20c0b9e28e1c70093424f => ck fun p2 : fg v152 2 8 67 0x30e1228e0241603c01c5838909110488a28860049624b => split u152 (jn (cg p1.2) (cg p2)) p1.1
private def u153 := child u151 3121087 6
private def v153 := cv u153 [1766326221,1610350540,1039916999,3119751111,268433349,1073739717]
private def u154 := child u153 4194271 5
private def v154 := cv u154 [1766326221,7065305039,1610350540,6441402318,5298116290,1039916999,3119751111,6441639879,1073739717,4793989571,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e154 : Safe u154 := ck fun p1 : B u154 = some v154 ∧ fg v154 0 5 80 0x2c12059218d00580392073c9839206aa0481298038d02cd0d => ck fun p2 : fg v154 5 3 33 0x122c068002244395 => ck fun p3 : fg v154 8 3 86 0x302458034b8244871c4858162c2400093478038a48b091a2cb093c397 => split u154 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e153 : Safe u153 := ck fun p1 : B u153 = some v153 ∧ fg v153 0 4 29 294877805590 ∧ fg v153 5 1 10 1679 => split u153 (jn (cg p1.2.1) (jn (sg e154) (cg p1.2.2))) p1.1
private def u155 := child u151 4194271 5
private def v155 := cv u155 [1766326221,1610350540,299624389,1039916999,3119751111,1073739717,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e155 : Safe u155 := ck fun p1 : B u155 = some v155 => ck fun p2 : fg v155 0 7 96 0x340586812580b0241858d1668341207121c72451c52c934091609243922c3839a1e3c => split u155 (cg p2) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e151 : Safe u151 := ck fun p1 : B u151 = some v151 ∧ fg v151 0 2 11 90701 ∧ fg v151 3 2 7 1174 ∧ fg v151 6 2 6 13 ∧ fg v151 9 2 45 0xb0705891603848e2458682c6859e16 => split u151 (jn (cg p1.2.1) (jn (sg e152) (jn (cg p1.2.2.1) (jn (sg e153) (jn (cg p1.2.2.2.1) (jn (sg e155) (cg p1.2.2.2.2))))))) p1.1
private def u156 := child u150 524221 1
private def v156 := cv u156 [110395337,1766326221,100646856,1610350540,150970311,199749574,299624389,1039916999,268433349]
private def u157 := child u156 3121087 6
private def v157 := cv u157 [1766326221,1610350540,1039916999,3119751111,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e157 : Safe u157 := ck fun p1 : B u157 = some v157 ∧ fg v157 0 4 10 5676 => ck fun p2 : fg v157 4 1 96 0x1832402ca8091600b1a2910120a19258634090a38b1a1c168824094402c0b34357 => split u157 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e156 : Safe u156 := ck fun p1 : B u156 = some v156 ∧ fg v156 0 5 62 0x9061c0c149124800d025502628e0e481cf5401624d => ck fun p2 : fg v156 6 3 39 0xb032c0903871c52c9341a343c0b => split u156 (jn (cg p1.2) (jn (sg e157) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e150 : Safe u150 := ck fun p1 : B u150 = some v150 ∧ fg v150 1 7 24 320233001226955 => split u150 (jn (sg e151) (jn (cg p1.2) (sg e156))) p1.1
private def u158 := child u148 292601 1
private def v158 := cv u158 [33554387,100646856,67100615,268433349]
private def u159 := child u158 524287 19
private def v159 := cv u159 [100646856,67100615,1039916999,268433349,67108673,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e159 : Safe u159 := ck fun p1 : B u159 = some v159 => ck fun p2 : fg v159 0 6 96 0xa38a48a38b1a02c787160589340907242458682448d01c90b160d0e2c12781c1239258b => split u159 (cg p2) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e158 : Safe u158 := ck fun p1 : B u158 = some v158 ∧ fg v158 1 3 8 1174 => split u158 (jn (sg e159) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e148 : Safe u148 := ck fun p1 : B u148 = some v148 ∧ fg v148 1 4 4 0 ∧ fg v148 6 2 35 0xb0b0b072448092449a680f => split u148 (jn (sg e149) (jn (cg p1.2.1) (jn (sg e150) (jn (cg p1.2.2) (sg e158))))) p1.1
private def u160 := child u147 143743 7
private def v160 := cv u160 [33554387,50331602,100646856,16775109,67100615,12581315,18726465,73596355]
private def u161 := child u160 524287 19
private def v161 := cv u161 [50331602,100646856,150970311,67100615,199749574,73596355,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e161 : Safe u161 := ck fun p1 : B u161 = some v161 ∧ fg v161 0 3 35 0x6003403892cf0d05878f => ck fun p2 : fg v161 3 5 93 0xb341a06800110000045315540068451000f440353 => split u161 (jn (cg p1.2) (cg p2)) p1.1
private def u162 := child u160 262111 5
private def v162 := cv u162 [33554387,50331602,100646856,150970311,199749574,299624389,73596355,33550145]
private def u163 := child u162 524287 19
private def v163 := cv u163 [50331602,100646856,150970311,199749574,299624389,73596355,441578436,67108673,201326145]
private def u164 := child u163 1149943 3
private def v164 := cv u164 [1610350540,150970311,199749574,299624389,1039916999,1073739717,201326145,588770755,441578049]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e164 : Safe u164 := ck fun p1 : B u164 = some v164 ∧ fg v164 0 3 81 0x122c072434160125800d3cf4400b01c39e9807034d02d50e => ck fun p2 : fg v164 3 6 74 0x16048b1a1c7005868b244960d0481c4834242c3c032c2c58f => split u164 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e163 : Safe u163 := ck fun p1 : B u163 = some v163 ∧ fg v163 0 5 29 0x340024381c745309 ∧ fg v163 6 3 36 0xe090b0d0c0716164824f26 => split u163 (jn (cg p1.2.1) (jn (sg e164) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e162 : Safe u162 := ck fun p1 : B u162 = some v162 ∧ fg v162 1 6 28 0x69a02403892cb0b => ck fun p2 : fg v162 7 1 77 0x12240485868680924380069e59a0a1cb04a21c9838014b3c253 => split u162 (jn (sg e163) (jn (cg p1.2) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e160 : Safe u160 := ck fun p1 : B u160 = some v160 ∧ fg v160 1 2 2 0 ∧ fg v160 4 4 54 0xb0480a4859a029268d34060e241224d34093c3 => split u160 (jn (sg e161) (jn (cg p1.2.1) (jn (sg e162) (cg p1.2.2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e147 : Safe u147 := ck fun p1 : B u147 = some v147 ∧ fg v147 1 2 5 11 ∧ fg v147 4 4 26 8358309790541 => split u147 (jn (sg e148) (jn (cg p1.2.1) (jn (sg e160) (cg p1.2.2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e123 : Safe u123 := ck fun p1 : B u123 = some v123 ∧ fg v123 1 2 39 0x44d00c1a6834069e22 ∧ fg v123 4 3 7 13 => split u123 (jn (sg e124) (jn (cg p1.2.1) (jn (sg e147) (cg p1.2.2)))) p1.1
private def u165 := child u122 73727 13
private def v165 := cv u165 [8388561,33554387,9199559,8124357,16775109]
private def u166 := child u165 126943 5
private def v166 := cv u166 [8388561,33554387,9199559,16775109]
private def u167 := child u166 131071 17
private def v167 := cv u167 [33554387,9199559,73021891,16775109,67100615]
private def u168 := child u167 143743 7
private def v168 := cv u168 [33554387,100646856,16775109,67100615,73596355]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e168 : Safe u168 := ck fun p1 : B u168 = some v168 ∧ fg v168 0 2 59 0x58340068007245868783cf0781a1111 => ck fun p2 : fg v168 2 3 67 0x34048496163c02cd0060c1e1100904849e1a451 => split u168 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e167 : Safe u167 := ck fun p1 : B u167 = some v167 ∧ fg v167 0 1 1 0 ∧ fg v167 2 3 14 863258 => split u167 (jn (cg p1.2.1) (jn (sg e168) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e166 : Safe u166 := ck fun p1 : B u166 = some v166 ∧ fg v166 1 3 10 396566 => split u166 (jn (sg e167) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e165 : Safe u165 := ck fun p1 : B u165 = some v165 ∧ fg v165 0 3 18 0xc006683468b ∧ fg v165 4 1 1 0 => split u165 (jn (cg p1.2.1) (jn (sg e166) (cg p1.2.2))) p1.1
private def u169 := child u122 26951 3
private def v169 := cv u169 [33554387,50331602,12484553,49938379,129990601,193462593,100646856,150970311,16775109,67100615,12581315,41396675,82793412]
private def u170 := child u169 524287 19
private def v170 := cv u170 [50331602,49938379,129990601,193462593,100646856,199721154,150970311,67100615,41396675,82793412,331173830,67108673,201326145]
private def u171 := child u170 1048447 7
private def v171 := cv u171 [129990601,193462593,100646856,199721154,150970311,82793412,331173830,67108673,201326145,134201153,402603585]
private def u172 := child u171 1048573 1
private def v172 := cv u172 [129990601,193462593,100646856,199721154,150970311,599163586,82793412,331173830,134201153,402603585,402651969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e172 : Safe u172 := ck fun p1 : B u172 = some v172 ∧ fg v172 0 6 89 0xb00909070e1c1cc804848a245121471472ab800b058285092cb8090357 => ck fun p2 : fg v172 6 5 34 0x482c5c0b0702c2cf => split u172 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e171 : Safe u171 := ck fun p1 : B u171 = some v171 ∧ fg v171 0 7 69 0xe09048b241624d0011000909845300167813 ∧ fg v171 8 3 8 30 => split u171 (jn (cg p1.2.1) (jn (sg e172) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e170 : Safe u170 := ck fun p1 : B u170 = some v170 ∧ fg v170 0 1 78 0x72c0d340781a0480e78092c14d052c2424342208a2058e1cf => ck fun p2 : fg v170 1 6 42 0x49a0a241c24489048583434d0d => ck fun p3 : fg v170 8 5 81 0x1c70e580069e01ea81609018e34d0309243c070cb00e3d1048e1cf => split u170 (jn (cg p1.2) (jn (cg p2) (jn (sg e171) (cg p3)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e169 : Safe u169 := ck fun p1 : B u169 = some v169 => ck fun p2 : fg v169 1 11 96 0x341a06804c140b0b340e009090a38a39e880242510e06b200724481a0d => ck fun p3 : fg v169 12 1 1 0 => split u169 (jn (sg e170) (jn (cg p2) (cg p3))) p1
private def u173 := child u122 40427 2
private def v173 := cv u173 [8388561,33554387,8124357,16775109,41397188]
private def u174 := child u173 131071 17
private def v174 := cv u174 [33554387,100646856,16775109,67100615,41397188]
private def u175 := child u174 262111 5
private def v175 := cv u175 [33554387,129990601,100646856,41397188,33550145]
private def u176 := child u175 524221 1
private def v176 := cv u176 [33554387,129990601,100646856,199721154,41397188]
private def u177 := child u176 524287 19
private def v177 := cv u177 [129990601,100646856,199721154,41397188,268433349,67108673]
private def u178 := child u177 646831 4
private def v178 := cv u178 [129990601,1031800773,100646856,199721154,268433349,1073739717,1324709829]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e178 : Safe u178 := ck fun p1 : B u178 = some v178 ∧ fg v178 0 2 89 0x183c06161c51472431c5340e4829a0385243143927803512428e486380a24d3c0e38e2550612495 => ck fun p2 : fg v178 2 5 33 0x1a0121a009071a3d1 => split u178 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e177 : Safe u177 := ck fun p1 : B u177 = some v177 ∧ fg v177 0 3 5 18 ∧ fg v177 4 2 17 61660476409242 => split u177 (jn (cg p1.2.1) (jn (sg e178) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e176 : Safe u176 := ck fun p1 : B u176 = some v176 ∧ fg v176 1 4 8 104 => split u176 (jn (sg e177) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e175 : Safe u175 := ck fun p1 : B u175 = some v175 ∧ fg v175 0 4 29 393153025154577 => split u175 (jn (cg p1.2) (sg e176)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e174 : Safe u174 := ck fun p1 : B u174 = some v174 ∧ fg v174 0 2 11 6671 ∧ fg v174 3 2 2 0 => split u174 (jn (cg p1.2.1) (jn (sg e175) (cg p1.2.2))) p1.1
private def u179 := child u173 126943 5
private def v179 := cv u179 [8388561,33554387,16775109,67100615,41397188]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e179 : Safe u179 := ck fun p1 : B u179 = some v179 => ck fun p2 : fg v179 0 1 96 0xc681c7122458f058580e0069a0c5806a25848b341c024f002927804a209451 => ck fun p3 : fg v179 1 4 35 0x901c901e1a68090b0d343 => split u179 (jn (cg p2) (cg p3)) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e173 : Safe u173 := ck fun p1 : B u173 = some v173 ∧ fg v173 1 1 1 0 ∧ fg v173 3 2 2 3 => split u173 (jn (sg e174) (jn (cg p1.2.1) (jn (sg e179) (cg p1.2.2)))) p1.1
private def u180 := child u122 24571 2
private def v180 := cv u180 [50331602,49938379,299630540,73021891,110395337,438131652,164299329,129990601,193462593,570232385,67100615,50321349,399426113,301928390,603856839,113223107]
private def u181 := child u180 1048447 7
private def v181 := cv u181 [1207959509,299630540,110395337,438131652,164299329,129990601,1031800773,1559887819,193462593,570232385,399426113,301928390,603856839,113223107,134201153,402603585]
private def u182 := child u181 2031103 9
private def v182 := cv u182 [3196059601,1207959509,299630540,1766326221,438131652,1752526790,3505053639,399426113,301928390,603856839,1811570631,402603585,1039924675]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e182 : Safe u182 := ck fun p1 : B u182 = some v182 ∧ fg v182 0 11 90 0x31c7811070513071471628e0916123c090b0912880e068d0c3091c1cb09125890e => ck fun p2 : fg v182 11 2 40 0x48722090a28658166816440393 => split u182 (jn (cg p1.2) (cg p2)) p1.1
private def u183 := child u181 2096893 1
private def v183 := cv u183 [3196059601,1207959509,299630540,1766326221,438131652,1752526790,3505053639,1031800773,1559887819,570232385,399426113,301928390,603856839,1811570631,805206849,2415620673]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e183 : Safe u183 := ck fun p1 : B u183 = some v183 ∧ fg v183 0 12 86 0x7049a07028e48b0e3c2414d07091d3016090e4c0d0e0638678121219605890e => ck fun p2 : fg v183 12 4 33 0x1c2419608850c381c4925815 => split u183 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e181 : Safe u181 := ck fun p1 : B u181 = some v181 ∧ fg v181 0 5 24 0xe28a18714702492c7163c ∧ fg v181 6 8 36 0xa1c90480982c0f070e0e3c ∧ fg v181 15 1 8 19 => split u181 (jn (cg p1.2.1) (jn (sg e182) (jn (cg p1.2.2.1) (jn (sg e183) (cg p1.2.2.2))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e180 : Safe u180 := ck fun p1 : B u180 = some v180 ∧ fg v180 0 10 95 0x24044001c2489e2850581c4871244780e12220e1c50e4850488828a1e28161f => ck fun p2 : fg v180 11 5 41 0x392000f070780d0e05839f => split u180 (jn (cg p1.2) (jn (sg e181) (cg p2))) p1.1
private def u184 := child u122 36857 1
private def v184 := cv u184 [8388561,33554387,50331602,12484553,49938379,9199559,8124357,16775109,67100615,12581315,37741508,28306114]
private def u185 := child u184 131071 17
private def v185 := cv u185 [33554387,50331602,12484553,49938379,9199559,73021891,110395337,129990601,16775109,67100615,12581315,37741508,28306114]
private def u186 := child u185 524287 19
private def v186 := cv u186 [50331602,49938379,73021891,110395337,129990601,193462593,67100615,37741508,67108673,201326145]
private def u187 := child u186 589711 4
private def v187 := cv u187 [50331602,49938379,73021891,110395337,129990601,193462593,67100615,268433349,67108673,201326145,75482945]
private def u188 := child u187 786431 18
private def v188 := cv u188 [73021891,129990601,67100615,268433349,67108673,75482945]
private def u189 := child u188 1048447 7
private def v189 := cv u189 [73021891,129990601,570232385,268433349,67108673,75482945,134201153]
private def u190 := child u189 1179421 1
private def v190 := cv u190 [129990601,1031800773,570232385,268433349,1073739717,134201153,150965825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e190 : Safe u190 := ck fun p1 : B u190 = some v190 ∧ fg v190 0 5 54 0x2c0028b340b3402cb0f1200e38a49609351 => ck fun p2 : fg v190 5 2 80 0x7241c28e49600e24b34f1101616068d009038724b0123890b34f13 => split u190 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e189 : Safe u189 := ck fun p1 : B u189 = some v189 ∧ fg v189 0 4 32 0x1658902c4890048b2cf => ck fun p2 : fg v189 4 1 84 0xa1c1c9073424245961a0b01403400b3402cf01e0f11090b1e2492cf ∧ fg v189 6 1 3 9 => split u189 (jn (cg p1.2) (jn (cg p2.1) (jn (sg e190) (cg p2.2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e188 : Safe u188 := ck fun p1 : B u188 = some v188 ∧ fg v188 0 2 19 484849175819 => ck fun p2 : fg v188 3 2 92 0x38392049668784800b2c287124851cb02cf01c9072c444828e2459e781c16244859e => ck fun p3 : fg v188 5 1 16 77315285581 => split u188 (jn (cg p1.2) (jn (sg e189) (jn (cg p2) (cg p3)))) p1.1
private def u191 := child u187 780287 11
private def v191 := cv u191 [129990601,67100615,268433349,67108673,75482945]
private def u192 := child u191 1048447 7
private def v192 := cv u192 [129990601,570232385,268433349,67108673,75482945,134201153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e192 : Safe u192 := ck fun p1 : B u192 = some v192 ∧ fg v192 0 4 24 0xe240162c9340589 => ck fun p2 : fg v192 4 2 94 0x1c901249668d01c4850e2490d0d0d0d01204859668f0048900912165824d3d1 => split u192 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e191 : Safe u191 := ck fun p1 : B u191 = some v191 ∧ fg v191 0 1 1 0 ∧ fg v191 2 3 41 0xc49a032c5800b1a24122cd341a => split u191 (jn (cg p1.2.1) (jn (sg e192) (cg p1.2.2))) p1.1
private def u193 := child u187 1048447 7
private def v193 := cv u193 [73021891,110395337,129990601,193462593,268433349,67108673,201326145,75482945,134201153,402603585]
private def u194 := child u193 1140967 3
private def v194 := cv u194 [129990601,268433349,201326145,75482945,134201153,402603585]
private def u195 := child u194 1179421 1
private def v195 := cv u195 [129990601,268433349,201326145,134201153,402603585,150965825]
private def u196 := child u195 2031103 9
private def v196 := cv u196 [268433349,1073739717,201326145,134201153,402603585,150965825,1039924675]
private def u197 := child u196 2096893 1
private def v197 := cv u197 [268433349,1073739717,201326145,1752525251,2415454149,1039924675,805206849]
private def u198 := child u197 4194271 5
private def v198 := cv u198 [1073739717,1752525251,2415454149,1039924675,805206849,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e198 : Safe u198 := ck fun p1 : B u198 = some v198 ∧ fg v198 0 3 39 0x28007246802c1e4cb0e0524924d => ck fun p2 : fg v198 3 3 67 0x38e122414701e00034f006aa172450e00480f54d => split u198 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e197 : Safe u197 := ck fun p1 : B u197 = some v197 ∧ fg v197 1 6 28 0x2cb006381c91a58b09 => split u197 (jn (sg e198) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e196 : Safe u196 := ck fun p1 : B u196 = some v196 ∧ fg v196 0 3 7 13 ∧ fg v196 4 3 83 0x1224b0609161228a24382c39201a0091203550e69a0e0901a1cb1a8a6 => split u196 (jn (cg p1.2.1) (jn (sg e197) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e195 : Safe u195 := ck fun p1 : B u195 = some v195 ∧ fg v195 1 5 70 0x1a7802431450b071c2472c0e09058e0924d0f224c034f07 => split u195 (jn (sg e196) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e194 : Safe u194 := ck fun p1 : B u194 = some v194 ∧ fg v194 0 3 13 183053 ∧ fg v194 4 2 4 9 => split u194 (jn (cg p1.2.1) (jn (sg e195) (cg p1.2.2))) p1.1
private def u199 := child u193 1048573 1
private def v199 := cv u199 [73021891,110395337,438131652,129990601,193462593,570232385,268433349,75482945,134201153,402603585,402651969]
private def u200 := child u199 1179421 1
private def v200 := cv u200 [110395337,438131652,129990601,193462593,570232385,268433349,134201153,402603585,402651969,150965825]
private def u201 := child u200 2031103 9
private def v201 := cv u201 [438131652,268433349,134201153,402603585,402651969,150965825,1039924675]
private def u202 := child u201 2096893 1
private def v202 := cv u202 [3196059601,1766326221,438131652,1752526790,3505053639,268433349,4294934473,2130690113,402651969,2415454149,1039924675,805206849]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e202 : Safe u202 := ck fun p1 : B u202 = some v202 ∧ fg v202 0 11 91 0x1300d240b24583401cb0068a80a48b0e221409049a24980e242c34 => ck fun p2 : fg v202 11 1 8 5645 => split u202 (jn (cg p1.2) (cg p2)) p1.1
private def u203 := child u201 2358841 1
private def v203 := cv u203 [3196059601,1766326221,438131652,1752526790,3505053639,268433349,2130690113,402603585,402651969,1039924675,1207726531]
private def u204 := child u203 4194271 5
private def v204 := cv u204 [3196059601,1766326221,7065305039,1752526790,3505053639,1039924675,1207726531,2147466691]
private def u205 := child u204 16248823 3
private def v205 := cv u205 [3196059601,1766326221,7065305039,1752526790,3505053639,25766633415,2147466691]
private def u206 := child u205 33554167 3
private def v206 := cv u206 [137438953439,51136954325,37681627091,112161718220,25766633415,137438560203,68718933957,12884800065,51539200451]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e206 : Safe u206 := ck fun p1 : B u206 = some v206 ∧ fg v206 0 7 36 0x58160583468240d044 => ck fun p2 : fg v206 7 2 66 0x90120909059a7807049a78059a0a125807092cf02d1 => split u206 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e205 : Safe u205 := ck fun p1 : B u205 = some v205 ∧ fg v205 0 6 28 0x1c2c14051cd340516787 => split u205 (jn (cg p1.2) (sg e206)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e204 : Safe u204 := ck fun p1 : B u204 = some v204 ∧ fg v204 0 5 8 914 ∧ fg v204 6 2 37 0x6819200b17050485049e393 => split u204 (jn (cg p1.2.1) (jn (sg e205) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e203 : Safe u203 := ck fun p1 : B u203 = some v203 ∧ fg v203 0 5 5 12 ∧ fg v203 6 5 47 0x8808809848712161a1212161a => split u203 (jn (cg p1.2.1) (jn (sg e204) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e201 : Safe u201 := ck fun p1 : B u201 = some v201 ∧ fg v201 0 2 16 5778474 ∧ fg v201 3 2 2 0 ∧ fg v201 6 1 1 0 => split u201 (jn (cg p1.2.1) (jn (sg e202) (jn (cg p1.2.2.1) (jn (sg e203) (cg p1.2.2.2))))) p1.1
private def u207 := child u200 2096893 1
private def v207 := cv u207 [438131652,1031800773,1559887819,193462593,570232385,268433349,402651969,150965825,805206849]
private def u208 := child u207 2358841 1
private def v208 := cv u208 [3196059601,1766326221,438131652,1752526790,3505053639,1031800773,1559887819,193462593,570232385,268433349,2130690113,402651969,805206849,1207726531]
private def u209 := child u208 4194271 5
private def v209 := cv u209 [3196059601,1766326221,7065305039,1752526790,3505053639,1031800773,1559887819,570232385,805206849,1207726531,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e209 : Safe u209 := ck fun p1 : B u209 = some v209 ∧ fg v209 0 7 23 0x392120b07340392 => ck fun p2 : fg v209 7 1 74 0x3920e580503438293000e07007095d51448380700b663 => ck fun p3 : fg v209 8 1 64 0xb007125824d0c0e2424090b341216883441c9072c1a3c7 => ck fun p4 : fg v209 9 2 39 0x1a0121205aa12160e090b153 => split u209 (jn (cg p1.2) (jn (cg p2) (jn (cg p3) (cg p4)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e208 : Safe u208 := ck fun p1 : B u208 = some v208 ∧ fg v208 0 9 33 0x160b078607890162c0c ∧ fg v208 10 4 35 0x440cb0900596160e2459e => split u208 (jn (cg p1.2.1) (jn (sg e209) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e207 : Safe u207 := ck fun p1 : B u207 = some v207 ∧ fg v207 0 7 30 0x682c0b8091648 ∧ fg v207 8 1 1 0 => split u207 (jn (cg p1.2.1) (jn (sg e208) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e200 : Safe u200 := ck fun p1 : B u200 = some v200 ∧ fg v200 0 2 27 0xa38f0341605834f ∧ fg v200 3 3 8 60 ∧ fg v200 7 3 39 0xd034240c8048b2c54 => split u200 (jn (cg p1.2.1) (jn (sg e201) (jn (cg p1.2.2.1) (jn (sg e207) (cg p1.2.2.2))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e199 : Safe u199 := ck fun p1 : B u199 = some v199 ∧ fg v199 0 7 89 0xd1e0b1e0901248b2c0079601c714246910900900496880f3d1 => ck fun p2 : fg v199 8 3 12 6671 => split u199 (jn (cg p1.2) (jn (sg e200) (cg p2))) p1.1
private def u210 := child u193 1179421 1
private def v210 := cv u210 [110395337,438131652,129990601,193462593,570232385,268433349,201326145,134201153,402603585,150965825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e210 : Safe u210 := ck fun p1 : B u210 = some v210 ∧ fg v210 0 2 50 0xe01a344801a68090b0d0c3c069a2cd => ck fun p2 : fg v210 2 8 90 0x44058580f0644088024078d0001c92cd002a4c240d1e11 => split u210 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e193 : Safe u193 := ck fun p1 : B u193 = some v193 ∧ fg v193 1 4 12 11294 ∧ fg v193 6 1 1 0 ∧ fg v193 8 2 6 13 => split u193 (jn (sg e194) (jn (cg p1.2.1) (jn (sg e199) (jn (cg p1.2.2.1) (jn (sg e210) (cg p1.2.2.2)))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e187 : Safe u187 := ck fun p1 : B u187 = some v187 ∧ fg v187 2 4 19 77385275917 ∧ fg v187 7 1 1 0 => ck fun p2 : fg v187 8 1 96 0xf001a2c1a0e0165892d501600b2c1c090514487090e48b049e781669a09353 => ck fun p3 : fg v187 9 2 22 57186443093410 => split u187 (jn (sg e188) (jn (sg e191) (jn (cg p1.2.1) (jn (sg e193) (jn (cg p1.2.2) (jn (cg p2) (cg p3))))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e186 : Safe u186 := ck fun p1 : B u186 = some v186 ∧ fg v186 0 7 59 0x4801e5a2006aa024160b0091a0f0f ∧ fg v186 8 2 9 591 => split u186 (jn (cg p1.2.1) (jn (sg e187) (cg p1.2.2))) p1.1
private def u211 := child u185 195071 9
private def v211 := cv u211 [33554387,129990601,67100615,37741508,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e211 : Safe u211 := ck fun p1 : B u211 = some v211 ∧ fg v211 0 3 86 0xd2c2cd002458058d3c121451c90a392345871603922c2c5871609160744f => ck fun p2 : fg v211 3 2 13 303854285 => split u211 (jn (cg p1.2) (cg p2)) p1.1
private def u212 := child u185 262111 5
private def v212 := cv u212 [33554387,50331602,49938379,73021891,110395337,129990601,193462593,37741508,28306114,268433349,33550145]
private def u213 := child u212 524287 19
private def v213 := cv u213 [50331602,49938379,73021891,110395337,438131652,129990601,193462593,570232385,37741508,452898758,268433349,67108673,201326145]
private def u214 := child u213 589711 4
private def v214 := cv u214 [3196059601,1766326221,438131652,1752526790,3505053639,1031800773,1559887819,570232385,4294934473,2130690113,6441639879,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e214 : Safe u214 := ck fun p1 : B u214 = some v214 ∧ fg v214 0 7 60 0x2c16002c0b112203409066a203440342c => ck fun p2 : fg v214 7 5 77 0x5816016641c14714705831c058480524f01d10883ae058491 => split u214 (jn (cg p1.2) (cg p2)) p1.1
private def u215 := child u213 1048573 1
private def v215 := cv u215 [73021891,110395337,438131652,129990601,1031800773,193462593,570232385,452898758,268433349,402651969]
private def u216 := child u215 2031103 9
private def v216 := cv u216 [1766326221,438131652,1752526790,2415460298,452898758,268433349,2130690113,402651969,1039924675]
private def u217 := child u216 4194271 5
private def v217 := cv u217 [3196059601,1766326221,438131652,1752526790,3505053639,2415460298,452898758,3623190473,402651969,1039924675,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e217 : Safe u217 := ck fun p1 : B u217 = some v217 ∧ fg v217 0 10 87 0x784c03400e58697009162c6824b03871c1c90e0e69a0681c2434 => ck fun p2 : fg v217 10 1 11 6673 => split u217 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e216 : Safe u216 := ck fun p1 : B u216 = some v216 ∧ fg v216 0 5 8 6320 ∧ fg v216 6 3 14 3937814 => split u216 (jn (cg p1.2.1) (jn (sg e217) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e215 : Safe u215 := ck fun p1 : B u215 = some v215 ∧ fg v215 0 3 83 0x5240e1c34d0d02418d051c90e58d0d048006060f3478d02c902c1a353 => ck fun p2 : fg v215 4 6 21 1242330301842 => split u215 (jn (cg p1.2) (jn (sg e216) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e213 : Safe u213 := ck fun p1 : B u213 = some v213 ∧ fg v213 0 2 90 0x1a002c58b340162cd079a00b1e01648582490e091cf072438247340744f => ck fun p2 : fg v213 2 6 76 0x12068680b240900b000934110f01a0024d0cf2644f ∧ fg v213 9 2 5 22 ∧ fg v213 12 1 1 0 => split u213 (jn (cg p1.2) (jn (cg p2.1) (jn (sg e214) (jn (cg p2.2.1) (jn (sg e215) (cg p2.2.2)))))) p1.1
private def u218 := child u212 589711 4
private def v218 := cv u218 [50331602,49938379,73021891,110395337,438131652,129990601,193462593,268433349,75482945]
private def u219 := child u218 1179421 1
private def v219 := cv u219 [110395337,438131652,129990601,193462593,570232385,268433349,150965825]
private def u220 := child u219 2031103 9
private def v220 := cv u220 [438131652,268433349,150965825,1039924675]
private def u221 := child u220 2358841 1
private def v221 := cv u221 [3196059601,1766326221,438131652,1752526790,268433349,2130690113,1039924675,1207726531]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e221 : Safe u221 := ck fun p1 : B u221 = some v221 ∧ fg v221 0 4 4 12 => ck fun p2 : fg v221 4 2 95 0x3c1200162c6848c82851c9838249243839a0b01c241e2e0a07243a600e497 => ck fun p3 : fg v221 6 2 19 125863953 => split u221 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e220 : Safe u220 := ck fun p1 : B u220 = some v220 ∧ fg v220 0 2 7 30 ∧ fg v220 3 1 1 0 => split u220 (jn (cg p1.2.1) (jn (sg e221) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e219 : Safe u219 := ck fun p1 : B u219 = some v219 ∧ fg v219 0 2 20 0xc71a1205834d ∧ fg v219 3 4 28 0x18130091658882c => split u219 (jn (cg p1.2.1) (jn (sg e220) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e218 : Safe u218 := ck fun p1 : B u218 = some v218 ∧ fg v218 0 8 73 0x4807121c243c68a0924b0059249612028241c90b0d091a2492cd => split u218 (jn (cg p1.2) (sg e219)) p1.1
private def u222 := child u212 524221 1
private def v222 := cv u222 [50331602,49938379,73021891,110395337,438131652,129990601,193462593,570232385,37741508,452898758,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e222 : Safe u222 := ck fun p1 : B u222 = some v222 ∧ fg v222 0 8 85 0x4858124870034032c88d2c16002c59268596048d012487048e6834d => ck fun p2 : fg v222 8 3 31 0x70e34120668068919 => split u222 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e212 : Safe u212 := ck fun p1 : B u212 = some v212 ∧ fg v212 1 6 11 9227 ∧ fg v212 8 2 12 29405773 => split u212 (jn (sg e213) (jn (cg p1.2.1) (jn (sg e218) (jn (cg p1.2.2) (sg e222))))) p1.1
private def u223 := child u185 196583 3
private def v223 := cv u223 [33554387,73021891,129990601,37741508,268433349,201300932]
private def u224 := child u223 524287 19
private def v224 := cv u224 [129990601,1031800773,570232385,268433349,201300932,1073739717]
private def u225 := child u224 3145327 4
private def v225 := cv u225 [1031800773,570232385,2415460298,268433349,2130690113,1073739717]
private def u226 := child u225 4194271 5
private def v226 := cv u226 [2415460298,9661841356,1073739717,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e226 : Safe u226 := ck fun p1 : B u226 = some v226 ∧ fg v226 0 3 30 0x38b34d01c38e5816885 => ck fun p2 : fg v226 3 1 71 0x120b0049609340cb0241cb09050b34121688883920e583478b => split u226 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e225 : Safe u225 := ck fun p1 : B u225 = some v225 ∧ fg v225 0 3 10 361283 ∧ fg v225 4 2 5 22 => split u225 (jn (cg p1.2.1) (jn (sg e226) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e224 : Safe u224 := ck fun p1 : B u224 = some v224 ∧ fg v224 0 4 63 0x163c090069a05962c0b24382473c12487048e681cf ∧ fg v224 5 1 1 0 => split u224 (jn (cg p1.2.1) (jn (sg e225) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e223 : Safe u223 := ck fun p1 : B u223 = some v223 ∧ fg v223 1 5 90 0x1c58584803920e4839a0e2871cb07242c78b0a09090b07242824d0d1a058f1249a786 => split u223 (jn (sg e224) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e185 : Safe u185 := ck fun p1 : B u185 = some v185 ∧ fg v185 1 1 1 0 ∧ fg v185 3 5 86 0xe0582c130901c34580a58701c5898072cb0b1490a481c12165848baa ∧ fg v185 9 1 1 0 => ck fun p2 : fg v185 11 1 67 0x1a01100345a203120b0581818b340062cd0d3c355 => ck fun p3 : fg v185 12 1 52 0xb0242c00b2c58481659e09024b3c3cd => split u185 (jn (sg e186) (jn (cg p1.2.1) (jn (sg e211) (jn (cg p1.2.2.1) (jn (sg e212) (jn (cg p1.2.2.2) (jn (sg e223) (jn (cg p2) (cg p3))))))))) p1.1
private def u227 := child u184 143743 7
private def v227 := cv u227 [33554387,50331602,12484553,49938379,16775109,67100615,12581315,37741508,28306114,73596355]
private def u228 := child u227 524287 19
private def v228 := cv u228 [50331602,49938379,129990601,67100615,37741508,73596355,67108673]
private def u229 := child u228 589711 4
private def v229 := cv u229 [50331602,49938379,129990601,193462593,67100615,73596355,67108673,201326145,75482945]
private def u230 := child u229 786431 18
private def v230 := cv u230 [129990601,67100615,73596355,67108673,75482945]
private def u231 := child u230 1048447 7
private def v231 := cv u231 [129990601,73596355,67108673,75482945,134201153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e231 : Safe u231 := ck fun p1 : B u231 = some v231 ∧ fg v231 0 3 90 0xc9090712683890a1c9341c934120a380e24724b2c340703892cb0d00a4839635101659a => ck fun p2 : fg v231 3 2 21 0x16386051c90e58b24b => split u231 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e230 : Safe u230 := ck fun p1 : B u230 = some v230 ∧ fg v230 0 1 1 0 ∧ fg v230 2 3 45 0x48a123920a1922c051c496684962c380d12589 => split u230 (jn (cg p1.2.1) (jn (sg e231) (cg p1.2.2))) p1.1
private def u232 := child u229 1048447 7
private def v232 := cv u232 [129990601,193462593,73596355,67108673,201326145,75482945,134201153]
private def u233 := child u232 1048573 1
private def v233 := cv u233 [129990601,193462593,73596355,75482945,134201153,402603585,402651969]
private def u234 := child u233 1149943 3
private def v234 := cv u234 [129990601,193462593,75482945,134201153,402603585,402651969,588770755,441578049]
private def u235 := child u234 1179421 1
private def v235 := cv u235 [129990601,1031800773,193462593,134201153,402603585,402651969,588770755,441578049,150965825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e235 : Safe u235 := ck fun p1 : B u235 = some v235 => ck fun p2 : fg v235 0 6 96 0x3890e29209241cb06582416342848e49301a0b032c54070589050f1a090585090e353 => ck fun p3 : fg v235 6 3 20 189348383828 => split u235 (jn (cg p2) (cg p3)) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e234 : Safe u234 := ck fun p1 : B u234 = some v234 ∧ fg v234 0 2 12 975 ∧ fg v234 3 5 10 15 => split u234 (jn (cg p1.2.1) (jn (sg e235) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e233 : Safe u233 := ck fun p1 : B u233 = some v233 ∧ fg v233 0 2 8 1165 ∧ fg v233 3 4 46 0xb03401e0d00d001e1e3d3 => split u233 (jn (cg p1.2.1) (jn (sg e234) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e232 : Safe u232 := ck fun p1 : B u232 = some v232 ∧ fg v232 0 3 74 0xf002c440f0078000d01c92c982645300d44 => ck fun p2 : fg v232 4 3 25 0xb0680485879e => split u232 (jn (cg p1.2) (jn (sg e233) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e229 : Safe u229 := ck fun p1 : B u229 = some v229 ∧ fg v229 1 3 89 0x2cb162c3120032458b24b038496091c1249634062c09160092c2c69e3478f => ck fun p2 : fg v229 5 4 52 0x68090b2c0680341a786868059a0d => split u229 (jn (sg e230) (jn (cg p1.2) (jn (sg e232) (cg p2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e228 : Safe u228 := ck fun p1 : B u228 = some v228 ∧ fg v228 0 4 34 0xb0d034441860245868d ∧ fg v228 5 2 7 4630 => split u228 (jn (cg p1.2.1) (jn (sg e229) (cg p1.2.2))) p1.1
private def u236 := child u227 262111 5
private def v236 := cv u236 [33554387,50331602,49938379,129990601,193462593,37741508,28306114,73596355,33550145]
private def u237 := child u236 524287 19
private def v237 := cv u237 [50331602,49938379,129990601,193462593,37741508,73596355,441578436,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e237 : Safe u237 := ck fun p1 : B u237 = some v237 ∧ fg v237 0 7 73 0x351002cb02e1c03890e1c24d4c0b0e0b16120b068b => ck fun p2 : fg v237 7 2 77 0x121201606482472c340050d2a02c8839216029258aa602d1 => split u237 (jn (cg p1.2) (cg p2)) p1.1
private def u238 := child u236 524221 1
private def v238 := cv u238 [33554387,50331602,49938379,129990601,193462593,37741508,73596355]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e238 : Safe u238 := ck fun p1 : B u238 = some v238 ∧ fg v238 0 6 89 0x3c07127824389090b121200701c2416044a8123c02c78a383890e4d5 => ck fun p2 : fg v238 6 1 9 719 => split u238 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e236 : Safe u236 := ck fun p1 : B u236 = some v236 => ck fun p2 : fg v236 1 5 96 0x481c49a0161888048316160a1e1e0e69e09341c1248124922c192147125828724b168809 => ck fun p3 : fg v236 6 2 15 38806291149 => split u236 (jn (sg e237) (jn (cg p2) (jn (cg p3) (sg e238)))) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e227 : Safe u227 := ck fun p1 : B u227 = some v227 ∧ fg v227 1 3 56 0x1920396580e4961c1cb1a00d2c58240682c79e => ck fun p2 : fg v227 5 2 68 0x183242428e24d03890a1c9343340916160581c903859a1e049669e => ck fun p3 : fg v227 7 3 66 0x1c480480b2cb16123469a03061a34063400658b1a351 => split u227 (jn (sg e228) (jn (cg p1.2) (jn (sg e236) (jn (cg p2) (cg p3))))) p1.1
private def u239 := child u184 126943 5
private def v239 := cv u239 [33554387,50331602,12484553,49938379,9199559,73021891,110395337,16775109,67100615,12581315,37741508,28306114]
private def u240 := child u239 524287 19
private def v240 := cv u240 [50331602,49938379,73021891,110395337,67100615,37741508,67108673,201326145]
private def u241 := child u240 589711 4
private def v241 := cv u241 [50331602,49938379,73021891,110395337,67100615,67108673,201326145,75482945]
private def u242 := child u241 1048447 7
private def v242 := cv u242 [73021891,110395337,67108673,201326145,75482945,134201153,402603585]
private def u243 := child u242 1048573 1
private def v243 := cv u243 [73021891,110395337,438131652,75482945,134201153,402603585,402651969]
private def u244 := child u243 1179421 1
private def v244 := cv u244 [110395337,438131652,1039916999,134201153,402603585,402651969,150965825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e244 : Safe u244 := ck fun p1 : B u244 = some v244 => ck fun p2 : fg v244 0 6 96 0xe002432c1a342c984801a3c072e12098003006914c000b22a89 => ck fun p3 : fg v244 6 1 12 2368531 => split u244 (jn (cg p2) (cg p3)) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e243 : Safe u243 := ck fun p1 : B u243 = some v243 ∧ fg v243 0 3 26 0x3806870501a49268f ∧ fg v243 4 3 6 11 => split u243 (jn (cg p1.2.1) (jn (sg e244) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e242 : Safe u242 := ck fun p1 : B u242 = some v242 ∧ fg v242 0 2 53 0xe03c090714b0161a0e00934596883c68d ∧ fg v242 3 4 33 0x120b0241e16016164a2 => split u242 (jn (cg p1.2.1) (jn (sg e243) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e241 : Safe u241 := ck fun p1 : B u241 = some v241 ∧ fg v241 0 4 86 0x712240c912380649602492c342471259628e1472448724241c28e4960e0e4961a1c7120b3431cd => ck fun p2 : fg v241 5 3 27 0x12160481c734058924d => split u241 (jn (cg p1.2) (jn (sg e242) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e240 : Safe u240 := ck fun p1 : B u240 = some v240 ∧ fg v240 0 5 24 0x72c127802458b ∧ fg v240 6 2 4 329 => split u240 (jn (cg p1.2.1) (jn (sg e241) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e239 : Safe u239 := ck fun p1 : B u239 = some v239 ∧ fg v239 1 6 30 0x240c90f0480e2458696 => ck fun p2 : fg v239 7 2 91 0x48484a21c0d001c69e24b024070c71678e1c3a2141c01491278034160b555 => ck fun p3 : fg v239 9 3 59 0x707092458b2c302c0924d0048b16883890092c34d => split u239 (jn (sg e240) (jn (cg p1.2) (jn (cg p2) (cg p3)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e184 : Safe u184 := ck fun p1 : B u184 = some v184 ∧ fg v184 1 4 60 0x6240049668b2c060b0166858b1668d004411 => ck fun p2 : fg v184 7 5 87 0x34596011001a078012161aa8133c0b242c00130453 => split u184 (jn (sg e185) (jn (cg p1.2) (jn (sg e227) (jn (sg e239) (cg p2))))) p1.1
private def u245 := child u122 110573 1
private def v245 := cv u245 [8388561,9199559,8124357,16775109]
private def u246 := child u245 126943 5
private def v246 := cv u246 [8388561,33554387,9199559,16775109,28306626]
private def u247 := child u246 131071 17
private def v247 := cv u247 [33554387,9199559,16775109,28306626]
private def u248 := child u247 143743 7
private def v248 := cv u248 [33554387,16775109,67100615,28306626,73596355]
private def u249 := child u248 262111 5
private def v249 := cv u249 [33554387,28306626,113226692,73596355,33550145]
private def u250 := child u249 442291 2
private def v250 := cv u250 [33554387,73596355,33550145]
private def u251 := child u250 524221 1
private def v251 := cv u251 [33554387,268433349,73596355]
private def u252 := child u251 524287 19
private def v252 := cv u252 [1039916999,268433349,73596355,905811909,67108673,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e252 : Safe u252 := ck fun p1 : B u252 = some v252 ∧ fg v252 0 4 31 0x163424483922c024b3c => ck fun p2 : fg v252 4 2 86 0x1c90088048048f3c3832c0091a9838389024b1491e0496048253261cd => split u252 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e251 : Safe u251 := ck fun p1 : B u251 = some v251 ∧ fg v251 1 2 2 0 => split u251 (jn (sg e252) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e250 : Safe u250 := ck fun p1 : B u250 = some v250 ∧ fg v250 0 2 11 428299 => split u250 (jn (cg p1.2) (sg e251)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e249 : Safe u249 := ck fun p1 : B u249 = some v249 ∧ fg v249 0 1 4 779 ∧ fg v249 2 3 19 767771741484 => split u249 (jn (cg p1.2.1) (jn (sg e250) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e248 : Safe u248 := ck fun p1 : B u248 = some v248 ∧ fg v248 0 1 1 0 ∧ fg v248 2 3 6 406 => split u248 (jn (cg p1.2.1) (jn (sg e249) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e247 : Safe u247 := ck fun p1 : B u247 = some v247 ∧ fg v247 0 1 1 0 ∧ fg v247 2 2 6 781 => split u247 (jn (cg p1.2.1) (jn (sg e248) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e246 : Safe u246 := ck fun p1 : B u246 = some v246 ∧ fg v246 1 4 7 790 => split u246 (jn (sg e247) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e245 : Safe u245 := ck fun p1 : B u245 = some v245 ∧ fg v245 0 2 9 50573 ∧ fg v245 3 1 1 0 => split u245 (jn (cg p1.2.1) (jn (sg e246) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e122 : Safe u122 := ck fun p1 : B u122 = some v122 ∧ fg v122 0 1 36 0x70c18b02c0780b0d220593 ∧ fg v122 2 1 1 0 ∧ fg v122 4 2 6 26 => ck fun p2 : fg v122 8 1 96 0xc303164402c0780d00113c0c26000581e68034f11170161a4d1 => ck fun p3 : fg v122 9 2 20 154854175769 ∧ fg v122 14 2 2 0 => split u122 (jn (cg p1.2.1) (jn (sg e123) (jn (cg p1.2.2.1) (jn (sg e165) (jn (cg p1.2.2.2) (jn (sg e169) (jn (sg e173) (jn (cg p2) (jn (cg p3.1) (jn (sg e180) (jn (sg e184) (jn (sg e245) (cg p3.2))))))))))))) p1.1
private def u253 := child u121 6737 1
private def v253 := cv u253 [8388561,33554387,50331602,12484553,49938379,8124357,6898628]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e253 : Safe u253 := ck fun p1 : B u253 = some v253 ∧ fg v253 0 5 63 0x9038e6868b00242c69a34d008800d4cf => ck fun p2 : fg v253 5 1 94 0xa48341a164807806804922c048b24f054001c93c0944048724b0396551 => ck fun p3 : fg v253 6 1 33 0x4802200160d653 => split u253 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
private def u254 := child u121 7933 1
private def v254 := cv u254 [8388561,3121095,12484553,4718541,18874319,9199559,1724867,2587330,2358849,7076673,4061635,12185027]
private def u255 := child u254 48767 7
private def v255 := cv u255 [8388561,33554387,9199559,4061635,12185027,48740293,18726465]
private def u256 := child u255 131071 17
private def v256 := cv u256 [33554387,50331602,9199559,64987079,12185027,48740293,18726465]
private def u257 := child u256 143743 7
private def v257 := cv u257 [33554387,50331602,100646856,150970311,64987079,48740293,199749574,299624389,268433349,73596355]
private def u258 := child u257 524287 19
private def v258 := cv u258 [50331602,100646856,150970311,64987079,48740293,199749574,299624389,268433349,73596355,441578436,67108673,201326145]
private def u259 := child u258 1015423 7
private def v259 := cv u259 [1610350540,199749574,299624389,268433349,441578436,1073739717,201326145,519896515]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e259 : Safe u259 := ck fun p1 : B u259 = some v259 ∧ fg v259 0 4 94 0xe00f2c1c1668240592684891473c0484962c38907861e00249034d093c240e49e => ck fun p2 : fg v259 4 4 15 38957420043 => split u259 (jn (cg p1.2) (cg p2)) p1.1
private def u260 := child u258 1149943 3
private def v260 := cv u260 [1610350540,150970311,199749574,299624389,268433349,1073739717,201326145,588770755,441578049]
private def u261 := child u260 3121087 6
private def v261 := cv u261 [1610350540,4294934473,1073739717,588770755,441578049,4793989571]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e261 : Safe u261 := ck fun p1 : B u261 = some v261 ∧ fg v261 0 4 80 0x724492240e0249008a601e1848a4831ea82c0163d10059e09 => ck fun p2 : fg v261 4 2 19 5128152769401423 => split u261 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e260 : Safe u260 := ck fun p1 : B u260 = some v260 ∧ fg v260 0 2 6 167446 ∧ fg v260 3 6 77 0x24160024724d0d0480b002234f0724d07241920e0e791030d0d => split u260 (jn (cg p1.2.1) (jn (sg e261) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e258 : Safe u258 := ck fun p1 : B u258 = some v258 ∧ fg v258 0 3 45 0x781c0e0724122c1c93cf4c160d ∧ fg v258 4 4 36 0x2404960396090b24909160624f => ck fun p2 : fg v258 9 3 37 0x504920e5829628e6802459a1c726 => split u258 (jn (cg p1.2.1) (jn (sg e259) (jn (cg p1.2.2) (jn (sg e260) (cg p2))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e257 : Safe u257 := ck fun p1 : B u257 = some v257 ∧ fg v257 1 3 36 0xb004966802c34039678f => ck fun p2 : fg v257 4 1 90 0x1a0024092c019669e038249024121a1c1c00e68f34f3d35400451 => ck fun p3 : fg v257 5 5 28 0xd3c001659a0d => split u257 (jn (sg e258) (jn (cg p1.2) (jn (cg p2) (cg p3)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e256 : Safe u256 := ck fun p1 : B u256 = some v256 ∧ fg v256 0 2 8 17 ∧ fg v256 3 4 10 1682 => split u256 (jn (cg p1.2.1) (jn (sg e257) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e255 : Safe u255 := ck fun p1 : B u255 = some v255 ∧ fg v255 1 6 48 0xb05240b161c4871a9830196008a6 => split u255 (jn (sg e256) (cg p1.2)) p1.1
private def u262 := child u254 36857 1
private def v262 := cv u262 [8388561,33554387,50331602,12484553,49938379,9199559,73021891,64987079,12185027,48740293,37741508,28306114]
private def u263 := child u262 131071 17
private def v263 := cv u263 [33554387,50331602,49938379,73021891,110395337,64987079,48740293,37741508,28306114,268433349]
private def u264 := child u263 524287 19
private def v264 := cv u264 [50331602,49938379,73021891,110395337,438131652,64987079,48740293,37741508,452898758,268433349,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e264 : Safe u264 := ck fun p1 : B u264 = some v264 ∧ fg v264 0 5 28 0xe048d02459202458d => ck fun p2 : fg v264 5 2 94 0x9071cb0b1a34161200916581cd165803c01258d0981c380d0b1cd0583d3 => ck fun p3 : fg v264 7 3 84 0xb1a070b093c0580687838b2209038e245921c241c9071490e3871a2db => ck fun p4 : fg v264 10 2 19 155224769231 => split u264 (jn (cg p1.2) (jn (cg p2) (jn (cg p3) (cg p4)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e263 : Safe u263 := ck fun p1 : B u263 = some v263 ∧ fg v263 1 6 20 39621813339531 => ck fun p2 : fg v263 7 1 83 0xf161c0e2c1a1249a0e380d0e2400658634a8480724b09441c245243871d7 => ck fun p3 : fg v263 8 2 28 0x9002c1a3470649668b => split u263 (jn (sg e264) (jn (cg p1.2) (jn (cg p2) (cg p3)))) p1.1
private def u265 := child u262 143743 7
private def v265 := cv u265 [33554387,50331602,49938379,64987079,48740293,37741508,28306114,73596355]
private def u266 := child u265 524287 19
private def v266 := cv u266 [50331602,49938379,64987079,48740293,37741508,73596355,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e266 : Safe u266 := ck fun p1 : B u266 = some v266 ∧ fg v266 0 3 95 0xe24387120c9341224384890e0b122c01922c6a244382c242cb0e0b12161c016792122cb => ck fun p2 : fg v266 3 5 41 0x50e3849a340d142c24121472c58349 => split u266 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e265 : Safe u265 := ck fun p1 : B u265 = some v265 ∧ fg v265 1 5 76 0x1c481c39616484891c70e481c4851c92c2c0b3438e3870e584891c3872d10c51c091c9 => ck fun p2 : fg v265 6 2 23 0x287071c38e2c90e2448724b => split u265 (jn (sg e266) (jn (cg p1.2) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e262 : Safe u262 := ck fun p1 : B u262 = some v262 ∧ fg v262 1 4 59 0x64891c0a38a1c92c0c9341a125962cb0001aa813 ∧ fg v262 6 6 26 0x160481c38e29218e58b2c => split u262 (jn (sg e263) (jn (cg p1.2.1) (jn (sg e265) (cg p1.2.2)))) p1.1
private def u267 := child u254 63463 3
private def v267 := cv u267 [8388561,33554387,12484553,4718541,18874319,9199559,7076673,24369729]
private def u268 := child u267 131071 17
private def v268 := cv u268 [33554387,50331602,12484553,49938379,18874319,9199559,73021891,56613828,24369729,73109313]
private def u269 := child u268 143743 7
private def v269 := cv u269 [33554387,50331602,12484553,49938379,18874319,100646856,56613828,24369729,73109313,73596355]
private def u270 := child u269 195071 9
private def v270 := cv u270 [33554387,50331602,100646856,150970311,24369729,268433349,73596355]
private def u271 := child u270 524287 19
private def v271 := cv u271 [100646856,150970311,268433349,73596355,441578436,799010758,67108673,1073739717,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e271 : Safe u271 := ck fun p1 : B u271 = some v271 ∧ fg v271 0 3 40 0x2c090e0e3838702c582416487453 => ck fun p2 : fg v271 3 2 96 0x7243920912122400d3c0d011440901259e0e0714524093c06a228e01a2cd0255 => ck fun p3 : fg v271 5 4 19 5618119427738 => split u271 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e270 : Safe u270 := ck fun p1 : B u270 = some v270 ∧ fg v270 1 6 36 0x34d00e14d1a0901c2cd0b => split u270 (jn (sg e271) (cg p1.2)) p1.1
private def u272 := child u269 380777 1
private def v272 := cv u272 [33554387,50331602,49938379,100646856,150970311,73596355,97478850]
private def u273 := child u272 524287 19
private def v273 := cv u273 [50331602,49938379,100646856,199721154,150970311,268433349,73596355,97478850,67108673,201326145]
private def u274 := child u273 786431 18
private def v274 := cv u274 [100646856,199721154,268433349,73596355,97478850,67108673]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e274 : Safe u274 := ck fun p1 : B u274 = some v274 ∧ fg v274 0 5 46 0x24b006807245960e4859e0069678 => ck fun p2 : fg v274 5 1 66 0x901668602402cb04960d24059a071cf07848591024f => split u274 (jn (cg p1.2) (cg p2)) p1.1
private def u275 := child u273 1048573 1
private def v275 := cv u275 [100646856,199721154,150970311,268433349,73596355,441578436,97478850,402651969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e275 : Safe u275 := ck fun p1 : B u275 = some v275 ∧ fg v275 0 6 93 0x78124801234f003c244838a3851c700a3c51e28e4d354000d3d700b => ck fun p2 : fg v275 6 2 16 45907 => split u275 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e273 : Safe u273 := ck fun p1 : B u273 = some v273 ∧ fg v273 1 7 86 0x59e000f4402d1012120058581624f0d1a1a0049224d0d0f ∧ fg v273 9 1 1 0 => split u273 (jn (sg e274) (jn (cg p1.2.1) (jn (sg e275) (cg p1.2.2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e272 : Safe u272 := ck fun p1 : B u272 = some v272 ∧ fg v272 1 6 10 25264909 => split u272 (jn (sg e273) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e269 : Safe u269 := ck fun p1 : B u269 = some v269 ∧ fg v269 0 2 73 0x160340f034001658340d034400b3c073c078459 => ck fun p2 : fg v269 3 4 35 0x90483892cd0681a0f343 ∧ fg v269 8 2 2 0 => split u269 (jn (cg p1.2) (jn (sg e270) (jn (cg p2.1) (jn (sg e272) (cg p2.2))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e268 : Safe u268 := ck fun p1 : B u268 = some v268 ∧ fg v268 0 5 21 77316333585 ∧ fg v268 6 4 14 4404 => split u268 (jn (cg p1.2.1) (jn (sg e269) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e267 : Safe u267 := ck fun p1 : B u267 = some v267 => ck fun p2 : fg v267 1 7 96 0x123892430b340392164830b34d0580069a26012580a5829a121a680e2424d3416 => split u267 (jn (sg e268) (cg p2)) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e254 : Safe u254 := ck fun p1 : B u254 = some v254 ∧ fg v254 0 1 20 39638299739023 ∧ fg v254 2 5 56 0xe0a482209088387058a1239214396b82c02c496 => ck fun p2 : fg v254 7 1 57 0x39600343403965873c093c3c160d0f34b ∧ fg v254 9 1 8 74441 ∧ fg v254 11 1 1 0 => split u254 (jn (cg p1.2.1) (jn (sg e255) (jn (cg p1.2.2) (jn (cg p2.1) (jn (sg e262) (jn (cg p2.2.1) (jn (sg e267) (cg p2.2.2)))))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e121 : Safe u121 := ck fun p1 : B u121 = some v121 ∧ fg v121 1 3 3 12 ∧ fg v121 5 2 4 9 ∧ fg v121 8 3 23 759941959439 => split u121 (jn (sg e122) (jn (cg p1.2.1) (jn (sg e253) (jn (cg p1.2.2.1) (jn (sg e254) (cg p1.2.2.2)))))) p1.1
private def u276 := child u120 6857 1
private def v276 := cv u276 [524237,507713,1755330]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e276 : Safe u276 := ck fun p1 : B u276 = some v276 ∧ fg v276 0 1 76 0x124831258d038489242469a000485966802cb0b069a3459e0d => ck fun p2 : fg v276 1 2 44 0x51c7004809001c91634d1a6962cd0d => split u276 (jn (cg p1.2) (cg p2)) p1.1
private def u277 := child u120 6737 1
private def v277 := cv u277 [524237,3121095,4718541,1170372,507713,1523265,1724610]
private def u278 := child u277 8191 13
private def v278 := cv u278 [8388561,3121095,12484553,4718541,1170372,8124357,1523265,9139906,1724610,6898628,16775109,12581315]
private def u279 := child u278 48767 7
private def v279 := cv u279 [8388561,8124357,6898628,16775109,12581315,18726465]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e279 : Safe u279 := ck fun p1 : B u279 = some v279 ∧ fg v279 0 2 18 109917197 => ck fun p2 : fg v279 2 4 84 0xd0001e04cb003920e296686922409079e03533c0343cf => split u279 (jn (cg p1.2) (cg p2)) p1.1
private def u280 := child u278 23801 1
private def v280 := cv u280 [8388561,33554387,50331602,12484553,49938379,6898628,16775109,12581315,6092994,18279106,36558275]
private def u281 := child u280 131071 17
private def v281 := cv u281 [33554387,50331602,12484553,49938379,16775109,67100615,12581315,18279106,36558275]
private def u282 := child u281 262111 5
private def v282 := cv u282 [33554387,50331602,49938379,165568455,36558275,268433349,33550145]
private def u283 := child u282 524287 19
private def v283 := cv u283 [50331602,49938379,165568455,328549953,584933319,268433349,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e283 : Safe u283 := ck fun p1 : B u283 = some v283 ∧ fg v283 0 6 27 0x12018a38b162871c90e2c28d => ck fun p2 : fg v283 6 2 80 0x38480d0e0e4891603851c9170145070e58a072438734f018122cd0245a2255 => split u283 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e282 : Safe u282 := ck fun p1 : B u282 = some v282 ∧ fg v282 1 6 21 79225155752455 => split u282 (jn (sg e283) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e281 : Safe u281 := ck fun p1 : B u281 = some v281 ∧ fg v281 0 4 49 0x161cb0243812162cb00d0f0048b2d3 => ck fun p2 : fg v281 5 4 49 0x1c9048581c1cb340934b2403125848b0696 => split u281 (jn (cg p1.2) (jn (sg e282) (cg p2))) p1.1
private def u284 := child u280 95203 2
private def v284 := cv u284 [33554387,50331602,49938379,165568455,16775109,67100615,48743875,146231747]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e284 : Safe u284 := ck fun p1 : B u284 = some v284 ∧ fg v284 0 4 91 0xe380e1e0a28a38a48e48383923960e781c0904a60e1c50168838a8071648a3890e38a38b259 => ck fun p2 : fg v284 4 4 27 0x121a0e38a38e682c5024d => split u284 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e280 : Safe u280 := ck fun p1 : B u280 = some v280 => ck fun p2 : fg v280 1 5 96 0x7091c3920e2c483839609031c120c28e496160d24380341c7247849a072491430e4929b207122c => ck fun p3 : fg v280 6 2 25 0x1c01a6838e240351 ∧ fg v280 9 2 2 0 => split u280 (jn (sg e281) (jn (cg p2) (jn (cg p3.1) (jn (sg e284) (cg p3.2))))) p1
private def u285 := child u278 26947 2
private def v285 := cv u285 [8388561,33554387,50331602,12484553,49938379,4718541,18874319,8124357,9139906,16775109,12581315,37744067]
private def u286 := child u285 131071 17
private def v286 := cv u286 [33554387,50331602,12484553,49938379,18874319,9139906,16775109,67100615,12581315,37744067,62085826]
private def u287 := child u286 195071 9
private def v287 := cv u287 [33554387,50331602,129990601,16775109,67100615,12581315]
private def u288 := child u287 262111 5
private def v288 := cv u288 [33554387,50331602,129990601,165562309,268433349,33550145]
private def u289 := child u288 524287 19
private def v289 := cv u289 [129990601,882999241,165562309,268433349,799010758,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e289 : Safe u289 := ck fun p1 : B u289 = some v289 ∧ fg v289 0 5 84 0x5801c2439a34024584809243809164872cd0245848d440e16340a793 => ck fun p2 : fg v289 5 2 67 0x242c58b016001600a2960a1925867878f1a34880693 => split u289 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e288 : Safe u288 := ck fun p1 : B u288 = some v288 ∧ fg v288 1 5 41 0x12000724b059e0e245829a3cf0 => split u288 (jn (sg e289) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e287 : Safe u287 := ck fun p1 : B u287 = some v287 ∧ fg v287 0 3 41 0x2c02c0161e684401a351 ∧ fg v287 4 2 5 22 => split u287 (jn (cg p1.2.1) (jn (sg e288) (cg p1.2.2))) p1.1
private def u290 := child u286 262111 5
private def v290 := cv u290 [33554387,50331602,49938379,18874319,129990601,62085826,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e290 : Safe u290 := ck fun p1 : B u290 = some v290 ∧ fg v290 0 3 33 0x481600583c0683d5 => ck fun p2 : fg v290 3 3 69 0x72458d072c16003858b090122458496788a258242cb => ck fun p3 : fg v290 6 1 83 0x582c00d1e0580034d00092c59616880058d3c02d15d1 => split u290 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e286 : Safe u286 := ck fun p1 : B u286 = some v286 ∧ fg v286 0 2 11 721 ∧ fg v286 3 3 22 0x1c02c4891659612 ∧ fg v286 7 4 25 128861711002 => split u286 (jn (cg p1.2.1) (jn (sg e287) (jn (cg p1.2.2.1) (jn (sg e290) (cg p1.2.2.2))))) p1.1
private def u291 := child u285 126943 5
private def v291 := cv u291 [8388561,33554387,50331602,12484553,49938379,18874319,16775109,67100615,12581315,37744067,62085826]
private def u292 := child u291 131071 17
private def v292 := cv u292 [33554387,50331602,49938379,18874319,16775109,67100615,37744067,165562309,62085826,268433349]
private def u293 := child u292 524287 19
private def v293 := cv u293 [50331602,49938379,299630540,67100615,37744067,165562309,62085826,268433349,67108673,201326145]
private def u294 := child u293 1048447 7
private def v294 := cv u294 [299630540,882999241,165562309,268433349,67108673,201326145,134201153,402603585]
private def u295 := child u294 1048573 1
private def v295 := cv u295 [3196059601,1207959509,299630540,882999241,1752201667,1314151233,1986748359,3942453825,1039916999,3119751111,1169906628,2339813317,268433349,4294934473,2130690113,402603585,402651969,1207956033]
private def u296 := child u295 4194271 5
private def v296 := cv u296 [3196059601,1207959509,1752201667,5297995722,10595991499,1314151233,10513210308,21026420677,1986748359,3942453825,16638672843,3119751111,2339813317,9662487492,1207956033,2147466691]
private def u297 := child u296 18874367 21
private def v297 := cv u297 [137438953439,272730423257,448563642315,266218766287,528277864393,549688180685,272696870853,137438560203]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e297 : Safe u297 := ck fun p1 : B u297 = some v297 ∧ fg v297 0 7 36 0x1a030e02424091688253 => ck fun p2 : fg v297 7 1 88 0x1212048b3c120e0e48245830e14496343871c90e1470e048924b3c1c9001c92cd5d5 => split u297 (jn (cg p1.2) (cg p2)) p1.1
private def u298 := child u296 33554167 3
private def v298 := cv u298 [3196059601,51136954325,38352715731,5297995722,10595991499,10513210308,21026420677,3942453825,16638672843,3119751111,25766633415,9662487492,12884800065,51539200451]
private def u299 := child u298 49938431 17
private def v299 := cv u299 [137438953439,16638672843,25766633415,137438560203,68718933957,51539200451]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e299 : Safe u299 := ck fun p1 : B u299 = some v299 ∧ fg v299 0 2 92 0xcb007160b260a0e48325109070e009090f0e12063451e5c3871c90380b2c192aa2 => ck fun p2 : fg v299 2 4 24 0x392092c1c5241c72c30d => split u299 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e298 : Safe u298 := ck fun p1 : B u298 = some v298 ∧ fg v298 1 8 68 0x1e048d0b0059a072403c780340f1a00b1a44 => ck fun p2 : fg v298 9 5 84 0xd0f0e034003cf001344039200e59a02d1070e1a0b0b19 => split u298 (jn (sg e299) (jn (cg p1.2) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e296 : Safe u296 := ck fun p1 : B u296 = some v296 ∧ fg v296 0 1 5 13 ∧ fg v296 2 12 60 0x284807260700059216029258168910480724d => ck fun p2 : fg v296 14 1 59 0x1c3848e0e12589051c912880340048702459e094d5 => split u296 (jn (cg p1.2.1) (jn (sg e297) (jn (cg p1.2.2) (jn (cg p2) (sg e298))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e295 : Safe u295 := ck fun p1 : B u295 = some v295 ∧ fg v295 0 12 71 0x7071903800c502c78b8091212241224d06920b34 => ck fun p2 : fg v295 13 5 96 0x48120b00069a5409031a1c0b243cb848120b0049254090c48704921e5c => split u295 (jn (cg p1.2) (jn (sg e296) (cg p2))) p1.1
private def u300 := child u294 2096893 1
private def v300 := cv u300 [1207959509,299630540,882999241,165562309,1314151233,1039916999,1169906628,268433349,1073739717,201326145,805206849]
private def u301 := child u300 2586911 5
private def v301 := cv u301 [1039916999,268433349,2130690113,1073739717,201326145,805206849,662249154]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e301 : Safe u301 := ck fun p1 : B u301 = some v301 => ck fun p2 : fg v301 0 3 96 0x121c0496070516680351002254243c3812589034b0187868243858b260b0b => ck fun p3 : fg v301 3 4 47 0x1216680f003c1e4c0079a0b => split u301 (jn (cg p2) (cg p3)) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e300 : Safe u300 := ck fun p1 : B u300 = some v300 ∧ fg v300 0 3 3 0 ∧ fg v300 4 5 31 73014487272 => ck fun p2 : fg v300 9 2 87 0x681c050e39634496090b340b01c4910160b0121a0d1e6400b2d5 => split u300 (jn (cg p1.2.1) (jn (sg e301) (jn (cg p1.2.2) (cg p2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e294 : Safe u294 := ck fun p1 : B u294 = some v294 ∧ fg v294 0 4 40 0x68098048b160581a1a44 ∧ fg v294 5 1 9 3341 ∧ fg v294 7 1 1 0 => split u294 (jn (cg p1.2.1) (jn (sg e295) (jn (cg p1.2.2.1) (jn (sg e300) (cg p1.2.2.2))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e293 : Safe u293 := ck fun p1 : B u293 = some v293 ∧ fg v293 0 3 67 0x340161a34980683400a801c28e4960934697 => ck fun p2 : fg v293 4 6 77 0xe02c0980b05868d0f0125804859a5848048b03839259e0f => split u293 (jn (cg p1.2) (jn (sg e294) (cg p2))) p1.1
private def u302 := child u292 262111 5
private def v302 := cv u302 [3196059601,1207959509,299630540,882999241,1752201667,1314151233,1986748359,1039916999,3119751111,1169906628,2339813317,268433349,2130690113,301951809,2415614916]
private def u303 := child u302 4194271 5
private def v303 := cv u303 [3196059601,1207959509,1752201667,5297995722,10595991499,1314151233,10513210308,21026420677,1986748359,3942453825,16638672843,3119751111,2339813317,6441639879,2415614916,4831229893,2147466691]
private def u304 := child u303 33554167 3
private def v304 := cv u304 [3196059601,38352715731,5297995722,10595991499,10513210308,21026420677,3942453825,16638672843,3119751111,6441639879,4831229893,12884800065]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e304 : Safe u304 := ck fun p1 : B u304 = some v304 ∧ fg v304 0 7 93 0x4858240e48078f0242c900069e0a0716680c18e2923510881a4c0909068d => ck fun p2 : fg v304 7 5 62 0x68783920616480d005965424034b070980f => split u304 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e303 : Safe u303 := ck fun p1 : B u303 = some v303 ∧ fg v303 0 16 95 0x38703450701c981c00e58d04838900686089a1cd0196012090e34122513c0d => split u303 (jn (cg p1.2) (sg e304)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e302 : Safe u302 := ck fun p1 : B u302 = some v302 ∧ fg v302 0 11 52 0x66400002c98c8142c90934 ∧ fg v302 12 3 27 0x24b0167858e0e39e => split u302 (jn (cg p1.2.1) (jn (sg e303) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e292 : Safe u292 := ck fun p1 : B u292 = some v292 ∧ fg v292 1 3 47 0x58580586805960d24d002c683cb ∧ fg v292 5 5 14 9442829 => split u292 (jn (sg e293) (jn (cg p1.2.1) (jn (sg e302) (cg p1.2.2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e291 : Safe u291 := ck fun p1 : B u291 = some v291 ∧ fg v291 1 5 44 0x4838160089a070123479e011 => ck fun p2 : fg v291 6 5 70 0x48225807048090d02c5a27816387240e0386838b3d1 => split u291 (jn (sg e292) (jn (cg p1.2) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e285 : Safe u285 := ck fun p1 : B u285 = some v285 ∧ fg v285 1 6 45 0x18d06060cb1e5809162cd00b242c34 ∧ fg v285 8 4 17 1476953225 => split u285 (jn (sg e286) (jn (cg p1.2.1) (jn (sg e291) (cg p1.2.2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e278 : Safe u278 := ck fun p1 : B u278 = some v278 ∧ fg v278 0 1 6 15 ∧ fg v278 2 4 40 0x34f009165838934024b161a ∧ fg v278 7 1 1 0 ∧ fg v278 9 3 25 511181779 => split u278 (jn (cg p1.2.1) (jn (sg e279) (jn (cg p1.2.2.1) (jn (sg e280) (jn (cg p1.2.2.2.1) (jn (sg e285) (cg p1.2.2.2.2))))))) p1.1
private def u305 := child u277 7933 1
private def v305 := cv u305 [8388561,3121095,12484553,4718541,1724610,6898628,4061635,12185027]
private def u306 := child u305 26947 2
private def v306 := cv u306 [8388561,33554387,50331602,12484553,49938379,4718541,18874319,12185027,48740293]
private def u307 := child u306 131071 17
private def v307 := cv u307 [33554387,50331602,12484553,49938379,18874319,64987079,12185027,48740293,62085826]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e307 : Safe u307 := ck fun p1 : B u307 = some v307 ∧ fg v307 0 4 87 0x121214524071452478440b019a45104807078245838122c7824090d355 => ck fun p2 : fg v307 4 5 64 0x1c162402414724d0f0580a3922cb22881c02c58b2c9 => split u307 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e306 : Safe u306 := ck fun p1 : B u306 = some v306 ∧ fg v306 1 8 33 0x1a0e12243838716692034 => split u306 (jn (sg e307) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e305 : Safe u305 := ck fun p1 : B u305 = some v305 ∧ fg v305 0 4 42 0x600324381678049a7803cb059e ∧ fg v305 5 3 38 0xb11340e48900f3c02cd => split u305 (jn (cg p1.2.1) (jn (sg e306) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e277 : Safe u277 := ck fun p1 : B u277 = some v277 ∧ fg v277 1 3 3 0 ∧ fg v277 5 2 8 296073 => split u277 (jn (sg e278) (jn (cg p1.2.1) (jn (sg e305) (cg p1.2.2)))) p1.1
private def u308 := child u120 7933 1
private def v308 := cv u308 [524237,3121095,4718541,1170372,1769418,1755587,1724867,2587330,4061635]
private def u309 := child u308 8191 13
private def v309 := cv u309 [8388561,3121095,12484553,4718541,1170372,1769418,1755587,9199559,1724867,2587330,7762114,4061635,12185027,1048385,12581315]
private def u310 := child u309 18287 4
private def v310 := cv u310 [8388561,33554387,9199559,4061635,12185027,16775109,12581315,7022145,28088771]
private def u311 := child u310 131071 17
private def v311 := cv u311 [33554387,50331602,9199559,12185027,48740293,16775109,12581315,28088771]
private def u312 := child u311 143743 7
private def v312 := cv u312 [33554387,50331602,64987079,12185027,48740293,16775109,67100615,12581315,28088771,73596355]
private def u313 := child u312 262111 5
private def v313 := cv u313 [33554387,50331602,64987079,48740293,28088771,73596355,33550145]
private def u314 := child u313 524221 1
private def v314 := cv u314 [33554387,50331602,64987079,48740293,224710598,73596355]
private def u315 := child u314 524287 19
private def v315 := cv u315 [50331602,64987079,48740293,299614152,224710598,268433349,73596355,441578436,67108673,201326145]
private def u316 := child u315 1015423 7
private def v316 := cv u316 [299614152,224710598,268433349,73596355,441578436,67108673,201326145,519896515]
private def u317 := child u316 1149943 3
private def v317 := cv u317 [299614152,224710598,268433349,1073739717,201326145,519896515,588770755,441578049]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e317 : Safe u317 := ck fun p1 : B u317 = some v317 ∧ fg v317 0 5 71 0x24587039600e0e1a8839a1a1c481201a061a22781a0e48d => ck fun p2 : fg v317 5 3 61 0x3090b0e58683403c1e030069a05a218781a0f => split u317 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e316 : Safe u316 := ck fun p1 : B u316 = some v316 ∧ fg v316 0 3 13 734219 ∧ fg v316 4 4 24 0x24161204920e3a6 => split u316 (jn (cg p1.2.1) (jn (sg e317) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e315 : Safe u315 := ck fun p1 : B u315 = some v315 ∧ fg v315 0 1 7 2317 ∧ fg v315 2 6 36 0x596094400496485890d => ck fun p2 : fg v315 8 2 96 0x24120a0e245872448a03a205930d058e24163828e48658349016341c90b1a881258251 => split u315 (jn (cg p1.2.1) (jn (sg e316) (jn (cg p1.2.2) (cg p2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e314 : Safe u314 := ck fun p1 : B u314 = some v314 ∧ fg v314 1 5 20 756132774093 => split u314 (jn (sg e315) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e313 : Safe u313 := ck fun p1 : B u313 = some v313 ∧ fg v313 0 4 84 0xc01e0d0340c1a000069e03530980f088600e243430f3d5 => ck fun p2 : fg v313 4 2 22 645423064724301 => split u313 (jn (cg p1.2) (jn (cg p2) (sg e314))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e312 : Safe u312 := ck fun p1 : B u312 = some v312 ∧ fg v312 0 5 58 0x121806244858070d0e166831e1e79a018062cb0d1 => ck fun p2 : fg v312 6 4 78 0x19669a030d0000d24b1612243c0004852469e3c31e22896 => split u312 (jn (cg p1.2) (jn (sg e313) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e311 : Safe u311 := ck fun p1 : B u311 = some v311 ∧ fg v311 0 2 2 0 ∧ fg v311 3 5 23 65297482123 => split u311 (jn (cg p1.2.1) (jn (sg e312) (cg p1.2.2))) p1.1
private def u318 := child u310 63463 3
private def v318 := cv u318 [8388561,33554387,50331602,9199559,16775109,67100615,12581315,28088771,24369729]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e318 : Safe u318 := ck fun p1 : B u318 = some v318 ∧ fg v318 0 4 58 0x1268052c093c3a203438e18a1c483804962cf0e24f => ck fun p2 : fg v318 4 5 71 0x18b2cb051c4859200c1c19a0e19e781c902892cd1439200d0189451 => split u318 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e310 : Safe u310 := ck fun p1 : B u310 = some v310 ∧ fg v310 1 2 17 142807590 => ck fun p2 : fg v310 4 5 92 0xc24b0302434b343c016092449a0c0092c12680e1cb0b1e2431a696091e6816 => split u310 (jn (sg e311) (jn (cg p1.2) (jn (sg e318) (cg p2)))) p1.1
private def u319 := child u309 27647 10
private def v319 := cv u319 [8388561,9199559,4061635,16775109,7077570]
private def u320 := child u319 63463 3
private def v320 := cv u320 [8388561,9199559,16775109,7077570]
private def u321 := child u320 110587 2
private def v321 := cv u321 [8388561,33554387,9199559,16775109,14155073]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e321 : Safe u321 := ck fun p1 : B u321 = some v321 ∧ fg v321 0 2 85 0x4920481269a00b0d1a6812164824b0058b0e38091658242c1259a691 => ck fun p2 : fg v321 2 3 36 0xb12181470524b018b2cd03124858f => split u321 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e320 : Safe u320 := ck fun p1 : B u320 = some v320 ∧ fg v320 0 3 15 825476957835 => split u320 (jn (cg p1.2) (sg e321)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e319 : Safe u319 := ck fun p1 : B u319 = some v319 ∧ fg v319 0 2 2 0 ∧ fg v319 3 2 21 26402292418202 => split u319 (jn (cg p1.2.1) (jn (sg e320) (cg p1.2.2))) p1.1
private def u322 := child u309 26951 3
private def v322 := cv u322 [8388561,3121095,12484553,4718541,18874319,4061635,12185027,16775109,12581315]
private def u323 := child u322 48767 7
private def v323 := cv u323 [8388561,33554387,4061635,12185027,16775109,12581315,41396675,18726465]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e323 : Safe u323 := ck fun p1 : B u323 = some v323 ∧ fg v323 0 2 68 0x90d228848580045500e1658916004d9 => ck fun p2 : fg v323 2 2 95 0xc381269a0e480e480d00e07045500d007165800b1a0982605122cb4d7 => ck fun p3 : fg v323 4 4 10 17 => split u323 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
private def u324 := child u322 63463 3
private def v324 := cv u324 [8388561,33554387,12484553,4718541,18874319,16775109,12581315,37744067,24369729]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e324 : Safe u324 := ck fun p1 : B u324 = some v324 ∧ fg v324 0 3 94 0x63c06803c0022880022881106150007069a0c5803511319 => ck fun p2 : fg v324 3 6 39 0x580f0240e01616162cb2cd => split u324 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e322 : Safe u322 := ck fun p1 : B u322 = some v322 ∧ fg v322 0 1 10 3343 ∧ fg v322 2 3 7 1170 ∧ fg v322 6 3 3 0 => split u322 (jn (cg p1.2.1) (jn (sg e323) (jn (cg p1.2.2.1) (jn (sg e324) (cg p1.2.2.2))))) p1.1
private def u325 := child u309 16381 1
private def v325 := cv u325 [8388561,33554387,50331602,12484553,49938379,4718541,18874319,28311502,56180680,9199559,7762114,4061635,12185027,48740293,25161155,56612673]
private def u326 := child u325 131071 17
private def v326 := cv u326 [33554387,50331602,12484553,49938379,18874319,28311502,56180680,9199559,73021891,110395337,64987079,12185027,48740293,25161155,56612673]
private def u327 := child u326 195071 9
private def v327 := cv u327 [33554387,50331602,18874319,110395337,64987079,48740293,146220997,25161155]
private def u328 := child u327 524287 19
private def v328 := cv u328 [50331602,110395337,64987079,48740293,146220997,268433349,67108673,201326145]
private def u329 := child u328 786431 18
private def v329 := cv u329 [110395337,64987079,268433349,67108673,201326145]
private def u330 := child u329 1015423 7
private def v330 := cv u330 [110395337,268433349,799010758,67108673,1073739717,201326145,603978946,519896515]
private def u331 := child u330 1048573 1
private def v331 := cv u331 [1766326221,2147090379,4294934473,799010758,2397032390,603978946,1207957955,519896515,402651969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e331 : Safe u331 := ck fun p1 : B u331 = some v331 ∧ fg v331 0 8 79 0x16123848247149051c0e78880b25303920e0e4839607892438489067816 => ck fun p2 : fg v331 8 1 20 0xb07160d078b => split u331 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e330 : Safe u330 := ck fun p1 : B u330 = some v330 ∧ fg v330 0 3 30 0x681e002922c683cd ∧ fg v330 4 4 7 22 => split u330 (jn (cg p1.2.1) (jn (sg e331) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e329 : Safe u329 := ck fun p1 : B u329 = some v329 ∧ fg v329 0 1 1 0 ∧ fg v329 2 3 12 3358 => split u329 (jn (cg p1.2.1) (jn (sg e330) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e328 : Safe u328 := ck fun p1 : B u328 = some v328 ∧ fg v328 1 7 63 0x1268000f2202d1002c0068d34f02cf09 => split u328 (jn (sg e329) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e327 : Safe u327 := ck fun p1 : B u327 = some v327 ∧ fg v327 1 7 66 0x2c014724596482490160a59e8824380b0092444b048b => split u327 (jn (sg e328) (cg p1.2)) p1.1
private def u332 := child u326 143743 7
private def v332 := cv u332 [33554387,50331602,49938379,18874319,299630540,28311502,56180680,64987079,48740293,146220997,25161155,56612673,268433349,73596355]
private def u333 := child u332 524287 19
private def v333 := cv u333 [50331602,49938379,299630540,56180680,449445835,64987079,48740293,146220997,798868545,56612673,268433349,73596355,441578436,67108673,201326145]
private def u334 := child u333 786431 18
private def v334 := cv u334 [3196059601,1207959509,299630540,2339536841,2147090379,4260632517,798868545,3195474371,4830953417,268433349,4294934473,2130690113,441578436,1073739717,2415914435,4831828932,603978946,1207957955,3623873987]
private def u335 := child u334 4194271 5
private def v335 := cv u335 [3196059601,8253366215,12477530061,2339536841,2147090379,4260632517,3195474371,4830953417,14020117186,2415914435,4831828932,19327328199,3623873987,14495496133,2147466691]
private def u336 := child u335 33554167 3
private def v336 := cv u336 [3196059601,51136954325,38352715731,8253366215,12477530061,4260632517,3195474371,4830953417,66534642115,37386979269,56522047435,14020117186,51539509193,51136856770,4831828932,19327328199,3623873987,14495496133,12884800065,51539200451]
private def u337 := child u336 66572383 5
private def v337 := cv u337 [137438953439,12477530061,56522047435,84783071178,145960091969,51539509193,206158036939,19327328199,154618625994,14495496133,68718933957,12884800065,51539200451,25563795009,76691385153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e337 : Safe u337 := ck fun p1 : B u337 = some v337 ∧ fg v337 0 11 91 0x88a1c9072c120c724289070c924b0a0c72c24247120925502c0f0160d00583879e => ck fun p2 : fg v337 11 2 34 0x1114382c3872c0e4851c1644d => ck fun p3 : fg v337 13 2 82 0x1659a0e48580b038596680b01659e04870e4831cb0d038e24580b2d7 => split u337 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e336 : Safe u336 := ck fun p1 : B u336 = some v336 ∧ fg v336 0 5 69 0x90480d80d0c1e01a15038705838a39a090b038e44d => ck fun p2 : fg v336 6 9 90 0xb070b090b1e04401e00d0a3890e3870340b0e1cf0e0c0b09220e2428e4d1 => ck fun p3 : fg v336 15 5 56 0x16060b82c090b2c1c70e2c092c2c44015 => split u336 (jn (cg p1.2) (jn (sg e337) (jn (cg p2) (cg p3)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e335 : Safe u335 := ck fun p1 : B u335 = some v335 ∧ fg v335 0 4 11 1444105 => ck fun p2 : fg v335 4 1 95 0x3838680f0583409001502c1e050e1c381a14121d10e1c1c29224581c4954e1 => ck fun p3 : fg v335 5 9 24 317279304173583 => split u335 (jn (cg p1.2) (jn (cg p2) (jn (cg p3) (sg e336)))) p1.1
private def u338 := child u334 6899663 4
private def v338 := cv u338 [3196059601,8253366215,2147090379,4260632517,798868545,3195474371,4294934473,2130690113,1073739717,603978946,1207957955,2649470529]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e338 : Safe u338 := ck fun p1 : B u338 = some v338 ∧ fg v338 0 8 21 765592748092 => ck fun p2 : fg v338 8 2 96 0x384871c092c71e070b0905871c092c780147112206803468122400b3c2a1d => ck fun p3 : fg v338 10 2 9 1167 => split u338 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e334 : Safe u334 := ck fun p1 : B u334 = some v334 ∧ fg v334 0 9 47 0x58b0009062c59e1c3871cb160cd01e ∧ fg v334 10 2 2 0 => ck fun p2 : fg v334 13 6 89 0x2200b2c003c222e0e4812034a8000795000f00679b => split u334 (jn (cg p1.2.1) (jn (sg e335) (jn (cg p1.2.2) (jn (sg e338) (cg p2))))) p1.1
private def u339 := child u333 780287 11
private def v339 := cv u339 [1207959509,2339536841,2147090379,268433349,4294934473,441578436,1073739717,2415914435,599260354]
private def u340 := child u339 4194271 5
private def v340 := cv u340 [12477530061,2339536841,2147090379,4830953417,2415914435,4831828932,12784222152,2147466691]
private def u341 := child u340 33554167 3
private def v341 := cv u341 [12477530061,66534642115,56522047435,84783071178,51539509193,12784222152,76705333193,68718933957,12884800065,51539200451]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e341 : Safe u341 := ck fun p1 : B u341 = some v341 ∧ fg v341 0 5 36 0x39203c2824243869a19 => ck fun p2 : fg v341 5 3 75 0x3024887090e4851c053c696068240b0e247812090b1a0b0699 => ck fun p3 : fg v341 8 2 24 1512576648339 => split u341 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e340 : Safe u340 := ck fun p1 : B u340 = some v340 ∧ fg v340 0 7 56 0x283890007806950001c12186a6154c => split u340 (jn (cg p1.2) (sg e341)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e339 : Safe u339 := ck fun p1 : B u339 = some v339 ∧ fg v339 0 3 3 0 ∧ fg v339 4 5 66 0x48b2c1cb00b0f048e00680a38b2402479126059e => split u339 (jn (cg p1.2.1) (jn (sg e340) (cg p1.2.2))) p1.1
private def u342 := child u333 1015423 7
private def v342 := cv u342 [1207959509,299630540,449445835,2147090379,798868545,1811607494,268433349,2130690113,905962690,441578436,1987103171,1073739717,201326145,2415914435,519896515,2339534530]
private def u343 := child u342 4194271 5
private def v343 := cv u343 [3196059601,1207959509,299630540,449445835,2147090379,798868545,3195474371,1811607494,441578436,1987103171,1073739717,2415914435,519896515,2339534530,2147466691]
private def u344 := child u343 6899663 4
private def v344 := cv u344 [3196059601,1207959509,2147090379,4260632517,798868545,3195474371,4830953417,1073739717,2415914435,4831828932,519896515,2339534530,2147466691,2649470529]
private def u345 := child u344 8123383 3
private def v345 := cv u345 [3196059601,1207959509,2147090379,4260632517,3195474371,4830953417,1073739717,2415914435,4831828932,2147466691,2649470529,10597882307]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e345 : Safe u345 := ck fun p1 : B u345 = some v345 ∧ fg v345 0 2 10 481354887 => ck fun p2 : fg v345 2 1 95 0x141600b110160d02e00981600b3401e780341a02d905c282d1 => ck fun p3 : fg v345 3 9 85 0xe2c1c1c007924c38700f01a034780f5c1c06802a110709 => split u345 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e344 : Safe u344 := ck fun p1 : B u344 = some v344 ∧ fg v344 0 7 39 0x5800f3cb0381e0881a => ck fun p2 : fg v344 7 3 73 0x1a00f005aa004803405a609440b0162459a1d9 ∧ fg v344 11 3 11 42 => split u344 (jn (cg p1.2) (jn (cg p2.1) (jn (sg e345) (cg p2.2)))) p1.1
private def u346 := child u343 8123383 3
private def v346 := cv u346 [3196059601,1207959509,2147090379,4260632517,798868545,3195474371,4830953417,1811607494,1987103171,1073739717,2415914435,4831828932,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e346 : Safe u346 := ck fun p1 : B u346 = some v346 ∧ fg v346 0 9 51 0x2c0090d0e78f02c1a034048b22 => ck fun p2 : fg v346 9 4 87 0x130009440900126872c2405802c59304848070f033c3c99b => split u346 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e343 : Safe u343 := ck fun p1 : B u343 = some v343 ∧ fg v343 0 8 85 0xb1e03872c341c2870e1450c9143245145246889e0e02cb07070796681c924f01e => ck fun p2 : fg v343 9 3 19 102706 ∧ fg v343 13 2 2 0 => split u343 (jn (cg p1.2) (jn (sg e344) (jn (cg p2.1) (jn (sg e346) (cg p2.2))))) p1.1
private def u347 := child u342 3145721 1
private def v347 := cv u347 [3196059601,1207959509,299630540,2147090379,4260632517,798868545,3195474371,4830953417,268433349,4294934473,2130690113,441578436,519896515,2339534530,2415913666]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e347 : Safe u347 := ck fun p1 : B u347 = some v347 ∧ fg v347 0 11 85 0x161415071400b341a0126814484a2001a64640900c18e48934 => ck fun p2 : fg v347 11 1 33 0x2c01a6800b02c897 => ck fun p3 : fg v347 12 3 68 0x787071258060934048d090724b0092c241c0b125a21d9 => split u347 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e342 : Safe u342 := ck fun p1 : B u342 = some v342 ∧ fg v342 0 6 33 0x5961a1c0c3961a0d1a ∧ fg v342 7 5 46 0x170122c2e0098245c => ck fun p2 : fg v342 13 3 22 79697454 => split u342 (jn (cg p1.2.1) (jn (sg e343) (jn (cg p1.2.2) (jn (sg e347) (cg p2))))) p1.1
private def u348 := child u333 761567 5
private def v348 := cv u348 [3196059601,1207959509,299630540,2147090379,4260632517,798868545,3195474371,4830953417,268433349,4294934473,2130690113,441578436,1073739717,2415914435,4831828932,3119378374,292441665,584883394,1169766851]
private def u349 := child u348 6899663 4
private def v349 := cv u349 [3196059601,2147090379,4260632517,798868545,3195474371,4294934473,2130690113,1073739717,3119378374,1169766851,2649470529,10597882307]
private def u350 := child u349 16777183 5
private def v350 := cv u350 [3196059601,2147090379,4260632517,3195474371,4294934473,2130690113,25769607114,3119378374,18716270535,2649470529,10597882307,6442438209]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e350 : Safe u350 := ck fun p1 : B u350 = some v350 ∧ fg v350 0 9 95 0x16583878a140482201248a8480884b201e0e1a0002a88483826 => ck fun p2 : fg v350 9 3 11 172277965257 => split u350 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e349 : Safe u349 := ck fun p1 : B u349 = some v349 ∧ fg v349 0 7 58 0xe24280b0d34d0e0e24140e485924890904890cd091e ∧ fg v349 8 4 36 0xe2c2c51409242c73409012591 => split u349 (jn (cg p1.2.1) (jn (sg e350) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e348 : Safe u348 := ck fun p1 : B u348 = some v348 ∧ fg v348 0 11 91 0x1c380f1301a01c2601e01e7c0019a34680781c90c39a022 => ck fun p2 : fg v348 12 4 54 0x92c01a54024d0061a0c00cb1689b => ck fun p3 : fg v348 16 2 90 0x5960b0125805858f2e28e0704950001e04c0c321c034221d5 => ck fun p4 : fg v348 18 1 10 1425 => split u348 (jn (cg p1.2) (jn (sg e349) (jn (cg p2) (jn (cg p3) (cg p4))))) p1.1
private def u351 := child u333 1149943 3
private def v351 := cv u351 [1207959509,299630540,449445835,146220997,798868545,1811607494,268433349,905962690,1073739717,201326145,588770755,441578049]
private def u352 := child u351 2284703 5
private def v352 := cv u352 [3196059601,2147090379,4260632517,798868545,3195474371,268433349,4294934473,2130690113,1073739717,588770755,441578049,2339535812,877325889]
private def u353 := child u352 9199543 3
private def v353 := cv u353 [3196059601,2147090379,4260632517,798868545,3195474371,4294934473,2130690113,1073739717,2339535812,877325889,3532624449]
private def u354 := child u353 16777183 5
private def v354 := cv u354 [3196059601,2147090379,4260632517,3195474371,4294934473,2130690113,2339535812,3532624449,6442438209]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e354 : Safe u354 := ck fun p1 : B u354 = some v354 ∧ fg v354 0 6 73 0x1101e882c016681c0a0a070092c2c125455c0d26 => ck fun p2 : fg v354 6 3 28 497540822886037 => split u354 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e353 : Safe u353 := ck fun p1 : B u353 = some v353 ∧ fg v353 0 7 27 0x3816496038b0161a ∧ fg v353 8 3 21 0x38e380492880f => split u353 (jn (cg p1.2.1) (jn (sg e354) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e352 : Safe u352 := ck fun p1 : B u352 = some v352 ∧ fg v352 0 9 26 28236382752 ∧ fg v352 10 3 67 0x340f0161470e2439618e123819248489058592881258063922d3 => split u352 (jn (cg p1.2.1) (jn (sg e353) (cg p1.2.2))) p1.1
private def u355 := child u351 4194271 5
private def v355 := cv u355 [1207959509,299630540,449445835,2339536841,2147090379,798868545,1811607494,1073739717,2415914435,588770755,441578049,2649468610,2147466691]
private def u356 := child u355 4681727 12
private def v356 := cv u356 [2147090379,1073739717,588770755,441578049,2147466691,4794088388]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e356 : Safe u356 := ck fun p1 : B u356 = some v356 ∧ fg v356 0 3 81 0x2402c048e03c88181a090712058a91260058f2cf04812596 => ck fun p2 : fg v356 3 3 28 0x1c48e0b0e68091c92cf => split u356 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e355 : Safe u355 := ck fun p1 : B u355 = some v355 ∧ fg v355 0 1 1 0 ∧ fg v355 2 11 93 0x69503920b80000999001a220089b001950088 => split u355 (jn (cg p1.2.1) (jn (sg e356) (cg p1.2.2))) p1.1
private def u357 := child u351 3145721 1
private def v357 := cv u357 [3196059601,1207959509,299630540,2339536841,2147090379,798868545,3195474371,268433349,2130690113,588770755,441578049,2649468610,2415913666]
private def u358 := child u357 4194271 5
private def v358 := cv u358 [3196059601,1207959509,8253366215,2339536841,2147090379,4260632517,798868545,3195474371,4830953417,588770755,2649468610,2415913666,2147466691]
private def u359 := child u358 9199543 3
private def v359 := cv u359 [3196059601,38352715731,8253366215,12477530061,4260632517,3195474371,4830953417,12884873158,3532624449,14130497987,28260996036]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e359 : Safe u359 := ck fun p1 : B u359 = some v359 ∧ fg v359 0 4 51 0xe2c68382492c1228580a381a1493c160e495 => ck fun p2 : fg v359 4 1 79 0x161c160c583c0581c724583c1628e0e1cd1100e240a038386a65d3 => ck fun p3 : fg v359 5 6 87 0x3812024d048169824244c0b0d14389240b1c19602414524091c586a206593 => split u359 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e358 : Safe u358 := ck fun p1 : B u358 = some v358 ∧ fg v358 0 9 82 0xa341e00f02402d703402530120c680485824596161a445 => ck fun p2 : fg v358 10 3 27 854875662282782 => split u358 (jn (cg p1.2) (jn (sg e359) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e357 : Safe u357 := ck fun p1 : B u357 = some v357 ∧ fg v357 0 7 26 0x3803091c0e2cb3434 ∧ fg v357 8 5 33 2886264164154 => split u357 (jn (cg p1.2.1) (jn (sg e358) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e351 : Safe u351 := ck fun p1 : B u351 = some v351 ∧ fg v351 0 3 9 4634 ∧ fg v351 4 2 2 0 ∧ fg v351 7 2 2 0 ∧ fg v351 10 2 17 557079 => split u351 (jn (cg p1.2.1) (jn (sg e352) (jn (cg p1.2.2.1) (jn (sg e355) (jn (cg p1.2.2.2.1) (jn (sg e357) (cg p1.2.2.2.2))))))) p1.1
private def u360 := child u333 1048573 1
private def v360 := cv u360 [1207959509,299630540,449445835,146220997,2147090379,798868545,1811607494,268433349,2130690113,905962690,441578436,1987103171,402651969,1207956033]
private def u361 := child u360 4194271 5
private def v361 := cv u361 [3196059601,1207959509,299630540,449445835,2339536841,2147090379,798868545,3195474371,1811607494,441578436,1987103171,402651969,1207956033,2147466691]
private def u362 := child u361 6291437 1
private def v362 := cv u362 [3196059601,1207959509,2339536841,2147090379,4260632517,798868545,3195474371,4830953417,441578436,2147466691]
private def u363 := child u362 6899663 4
private def v363 := cv u363 [3196059601,8253366215,12477530061,2147090379,4260632517,3195474371,2147466691,2649470529,10597882307]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e363 : Safe u363 := ck fun p1 : B u363 = some v363 ∧ fg v363 0 6 83 0x4804922c9070e382c12160724380e0e1cd3c0a093451201eb8a82498 => ck fun p2 : fg v363 6 3 38 0x9012060e48d3401102c257 => split u363 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e362 : Safe u362 := ck fun p1 : B u362 = some v362 ∧ fg v362 0 8 28 0x38e058580b02459a ∧ fg v362 9 1 6 15 => split u362 (jn (cg p1.2.1) (jn (sg e363) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e361 : Safe u361 := ck fun p1 : B u361 = some v361 ∧ fg v361 0 11 63 0x110340724058680d3601a01c38392681a ∧ fg v361 12 2 6 13 => split u361 (jn (cg p1.2.1) (jn (sg e362) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e360 : Safe u360 := ck fun p1 : B u360 = some v360 ∧ fg v360 0 7 49 0x9340d090b0e245245147240242cd816 ∧ fg v360 8 6 25 2282815564 => split u360 (jn (cg p1.2.1) (jn (sg e361) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e333 : Safe u333 := ck fun p1 : B u333 = some v333 ∧ fg v333 2 3 22 8040320068291866 ∧ fg v333 7 4 25 0x7340724b051c068f ∧ fg v333 12 1 1 0 ∧ fg v333 14 1 9 3341 => split u333 (jn (sg e334) (jn (sg e339) (jn (cg p1.2.1) (jn (sg e342) (jn (sg e348) (jn (cg p1.2.2.1) (jn (sg e351) (jn (cg p1.2.2.2.1) (jn (sg e360) (cg p1.2.2.2.2)))))))))) p1.1
private def u364 := child u332 786431 18
private def v364 := cv u364 [299630540,64987079,146220997,268433349,73596355,441578436]
private def u365 := child u364 1015423 7
private def v365 := cv u365 [299630540,798868545,268433349,73596355,441578436,603978946,519896515]
private def u366 := child u365 1149943 3
private def v366 := cv u366 [3196059601,1207959509,299630540,2147090379,798868545,3195474371,268433349,2130690113,603978946,1207957955,3623873987,519896515,2339534530,588770755,441578049,2649468610]
private def u367 := child u366 4194271 5
private def v367 := cv u367 [3196059601,1207959509,2147090379,4260632517,798868545,3195474371,4830953417,1207957955,3623873987,2339534530,2649468610,10597874628,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e367 : Safe u367 := ck fun p1 : B u367 = some v367 => ck fun p2 : fg v367 0 10 96 0x24242412481c388838ea8121c386930a121c0e281c12b801d50e0b049604893c5 => ck fun p3 : fg v367 10 3 24 0x90e01c0d096c => split u367 (jn (cg p2) (cg p3)) p1
private def u368 := child u366 8123383 3
private def v368 := cv u368 [3196059601,1207959509,2147090379,4260632517,798868545,3195474371,4830953417,4294934473,2130690113,603978946,1207957955,3623873987,588770755,2649468610]
private def u369 := child u368 9199543 3
private def v369 := cv u369 [3196059601,1207959509,2147090379,4260632517,798868545,3195474371,4830953417,4294934473,2130690113,603978946,1207957955,3623873987,3532624449]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e369 : Safe u369 := ck fun p1 : B u369 = some v369 ∧ fg v369 0 10 95 0x30044f001a6854280e0f3c38240a008a61c1c7016049688a1c38e18a1c93c1c9 => ck fun p2 : fg v369 10 3 57 0x14480e240d09003cb14140e01668582488a997 => split u369 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e368 : Safe u368 := ck fun p1 : B u368 = some v368 ∧ fg v368 0 12 42 0x2c881c900716540240686 ∧ fg v368 13 1 1 0 => split u368 (jn (cg p1.2.1) (jn (sg e369) (cg p1.2.2))) p1.1
private def u370 := child u366 6899657 1
private def v370 := cv u370 [3196059601,2147090379,4260632517,798868545,3195474371,4294934473,2130690113,603978946,1207957955,519896515]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e370 : Safe u370 := ck fun p1 : B u370 = some v370 ∧ fg v370 0 9 24 128860798994 => ck fun p2 : fg v370 9 1 73 0x38e12161cb09005960d16584890162490580340f160a492795 => split u370 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e366 : Safe u366 := ck fun p1 : B u366 = some v366 ∧ fg v366 0 6 17 120335768636 ∧ fg v366 7 4 15 213030 ∧ fg v366 12 2 49 0x6930059600697005842 ∧ fg v366 15 1 1 0 => split u366 (jn (cg p1.2.1) (jn (sg e367) (jn (cg p1.2.2.1) (jn (sg e368) (jn (cg p1.2.2.2.1) (jn (sg e370) (cg p1.2.2.2.2))))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e365 : Safe u365 := ck fun p1 : B u365 = some v365 ∧ fg v365 0 3 10 76 ∧ fg v365 4 3 3 0 => split u365 (jn (cg p1.2.1) (jn (sg e366) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e364 : Safe u364 := ck fun p1 : B u364 = some v364 ∧ fg v364 0 1 1 0 ∧ fg v364 2 4 19 251892300 => split u364 (jn (cg p1.2.1) (jn (sg e365) (cg p1.2.2))) p1.1
private def u371 := child u332 780287 11
private def v371 := cv u371 [50331602,64987079,146220997,268433349,73596355,441578436]
private def u372 := child u371 1015423 7
private def v372 := cv u372 [268433349,73596355,441578436,599260354,519896515]
private def u373 := child u372 1149943 3
private def v373 := cv u373 [1207959509,2147090379,268433349,599260354,519896515,2339534530,588770755,441578049,2649468610]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e373 : Safe u373 := ck fun p1 : B u373 = some v373 ∧ fg v373 0 7 92 0x125826070901c9049a061c1259a7851c904c24044004849e078241cd4c => ck fun p2 : fg v373 7 2 55 0x4890e1c48b0024341c05920e34f059e69a0d => split u373 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e372 : Safe u372 := ck fun p1 : B u372 = some v372 ∧ fg v372 0 1 4 11 ∧ fg v372 2 3 3 0 => split u372 (jn (cg p1.2.1) (jn (sg e373) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e371 : Safe u371 := ck fun p1 : B u371 = some v371 ∧ fg v371 0 1 40 0x48d01607090b2c88f0351 ∧ fg v371 2 4 12 5692 => split u371 (jn (cg p1.2.1) (jn (sg e372) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e332 : Safe u332 := ck fun p1 : B u332 = some v332 ∧ fg v332 3 3 74 0x34120e2468d00e681e580d024481a0e240481cf03a21b => ck fun p2 : fg v332 6 2 51 0x88883c005072c58387072c6879a2cb => ck fun p3 : fg v332 8 2 74 0xb00688898001c39101e9801428a44016265d3 => ck fun p4 : fg v332 10 4 77 0xf048038524b2c5960489028e4853407342470092c122d9142c24711 => split u332 (jn (sg e333) (jn (sg e364) (jn (sg e371) (jn (cg p1.2) (jn (cg p2) (jn (cg p3) (cg p4))))))) p1.1
private def u374 := child u326 190391 3
private def v374 := cv u374 [33554387,50331602,12484553,49938379,18874319,73021891,110395337,164299329,25161155,146220226]
private def u375 := child u374 524287 19
private def v375 := cv u375 [50331602,49938379,299630540,73021891,110395337,164299329,268433349,146220226,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e375 : Safe u375 := ck fun p1 : B u375 = some v375 ∧ fg v375 0 8 87 0x160b00e123c04a20091c078058b0485848b0094d7000b355 => ck fun p2 : fg v375 8 2 23 0x580581c90e595 => split u375 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e374 : Safe u374 := ck fun p1 : B u374 = some v374 ∧ fg v374 1 7 64 0x38482c0e48b0b1214122c3848501c9344404963a6024d => ck fun p2 : fg v374 8 2 37 0x12090724071cb01e090b453 => split u374 (jn (sg e375) (jn (cg p1.2) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e326 : Safe u326 := ck fun p1 : B u326 = some v326 ∧ fg v326 0 2 76 0xd0016090d44160d001c581c122c69e0680b07845b => ck fun p2 : fg v326 3 4 77 0xb2c0900e4921a34b00072c16024b024f048240b0b1aaaa ∧ fg v326 8 3 3 0 => ck fun p3 : fg v326 12 3 93 0xb0093403402d100e3c1e01205868780e580069e049e22ca6 => split u326 (jn (cg p1.2) (jn (sg e327) (jn (cg p2.1) (jn (sg e332) (jn (cg p2.2) (jn (sg e374) (cg p3))))))) p1.1
private def u376 := child u325 73727 13
private def v376 := cv u376 [33554387,50331602,49938379,73021891,110395337,64987079,48740293,25161155]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e376 : Safe u376 := ck fun p1 : B u376 = some v376 => ck fun p2 : fg v376 0 2 96 0x7120509341624091203c0120e5aa0e120d440e121c4858349090a4858486861a2d7 => ck fun p3 : fg v376 2 6 15 31406726138122 => split u376 (jn (cg p2) (cg p3)) p1
private def u377 := child u325 143743 7
private def v377 := cv u377 [33554387,50331602,12484553,49938379,18874319,28311502,56180680,64987079,12185027,48740293,25161155,56612673,73596355]
private def u378 := child u377 195071 9
private def v378 := cv u378 [33554387,50331602,18874319,64987079,48740293,146220997,25161155,73596355]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e378 : Safe u378 := ck fun p1 : B u378 = some v378 ∧ fg v378 0 2 94 0x51c902c48480022682c3893c0079a0b2c0079a0b00582200551353 => ck fun p2 : fg v378 2 6 65 0x28247028916492058120f0581cb0e241e1299e090e0c24b => split u378 (jn (cg p1.2) (cg p2)) p1.1
private def u379 := child u377 190391 3
private def v379 := cv u379 [33554387,50331602,12484553,49938379,18874319,25161155,73596355,146220226]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e379 : Safe u379 := ck fun p1 : B u379 = some v379 ∧ fg v379 0 5 80 0x1c90582c1c90058d160580079e0587127800124cf00f351 => ck fun p2 : fg v379 5 3 35 0x7070078b01c51c28e7871474cf => split u379 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e377 : Safe u377 := ck fun p1 : B u377 = some v377 ∧ fg v377 0 2 27 0x49a0059a03355 ∧ fg v377 3 5 42 0x6038e049224b2c051c1851c580c4968a6 => ck fun p2 : fg v377 9 4 40 0x30303341c5860c3341c091c59a9a2 => split u377 (jn (cg p1.2.1) (jn (sg e378) (jn (cg p1.2.2) (jn (sg e379) (cg p2))))) p1.1
private def u380 := child u325 63463 3
private def v380 := cv u380 [33554387,50331602,49938379,299630540,28311502,56180680,449445835,73021891,110395337,438131652,164299329,56612673,73109313]
private def u381 := child u380 524287 19
private def v381 := cv u381 [3196059601,1207959509,299630540,449445835,1766326221,438131652,1752526790,164299329,985796290,2147090379,798868545,3195474371,1811607494,877312451,1073739717,201326145,2415914435]
private def u382 := child u381 3145721 1
private def v382 := cv u382 [3196059601,1207959509,1766326221,7065305039,1752526790,3505053639,2147090379,4260632517,3195474371,4830953417,6189927106,9284890689,12884873158,2415913666]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e382 : Safe u382 := ck fun p1 : B u382 = some v382 ∧ fg v382 0 4 85 0x242c2439206090122c163c381c50924b07130e389640a14093cf0e2c3848d09 => ck fun p2 : fg v382 4 10 92 0x1c121a0c38e9804848091e09039238980481c482c241ad87071c0289243cf => split u382 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e381 : Safe u381 := ck fun p1 : B u381 = some v381 ∧ fg v381 0 15 68 0x44b848090d024700b03343c120161e1c686 ∧ fg v381 16 1 1 0 => split u381 (jn (cg p1.2.1) (jn (sg e382) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e380 : Safe u380 := ck fun p1 : B u380 = some v380 ∧ fg v380 1 12 82 0x2961c0e123828392481c38924484960e1472c2c00f071c072c1c165824a95 => split u380 (jn (sg e381) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e325 : Safe u325 := ck fun p1 : B u325 = some v325 ∧ fg v325 1 4 18 54529348 ∧ fg v325 6 3 9 17 ∧ fg v325 10 1 43 0xcb0024d090341212162c1c68d34d => ck fun p2 : fg v325 12 4 34 0x1e034120069a0353 => split u325 (jn (sg e326) (jn (cg p1.2.1) (jn (sg e376) (jn (cg p1.2.2.1) (jn (sg e377) (jn (cg p1.2.2.2) (jn (sg e380) (cg p2)))))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e309 : Safe u309 := ck fun p1 : B u309 = some v309 ∧ fg v309 0 4 39 0xf000196001322981a6 ∧ fg v309 6 2 15 828558093 => ck fun p2 : fg v309 9 4 62 0x19e0d300079a0001860b24b0b3490658d34591 ∧ fg v309 14 1 1 0 => split u309 (jn (cg p1.2.1) (jn (sg e310) (jn (sg e319) (jn (cg p1.2.2) (jn (sg e322) (jn (cg p2.1) (jn (sg e325) (cg p2.2)))))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e308 : Safe u308 := ck fun p1 : B u308 = some v308 ∧ fg v308 1 8 10 36 => split u308 (jn (sg e309) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e120 : Safe u120 := ck fun p1 : B u120 = some v120 ∧ fg v120 0 1 52 0xd032600f018222e04878240917 ∧ fg v120 2 4 12 102107940 ∧ fg v120 7 1 1 0 ∧ fg v120 9 2 2 0 ∧ fg v120 12 1 1 0 => split u120 (jn (cg p1.2.1) (jn (sg e121) (jn (cg p1.2.2.1) (jn (sg e276) (jn (cg p1.2.2.2.1) (jn (sg e277) (jn (cg p1.2.2.2.2.1) (jn (sg e308) (cg p1.2.2.2.2.2))))))))) p1.1
private def u383 := child u119 6143 11
private def v383 := cv u383 [524237,503873,761799,1170372,431169,1724867,1572546,2358849]
private def u384 := child u383 7873 1
private def v384 := cv u384 [524237,1724867,2587330,1572546,2358849,3023169]
private def u385 := child u384 8191 13
private def v385 := cv u385 [4718541,1724867,2587330,1572546,2358849,4030915,3023169,1048385]
private def u386 := child u385 16381 1
private def v386 := cv u386 [8388561,4718541,9199559,1724867,2587330,1572546,2358849,7076673,4030915,3023169]
private def u387 := child u386 24571 2
private def v387 := cv u387 [8388561,4718541,9199559,1724867,2587330,4030915,3023169]
private def u388 := child u387 26951 3
private def v388 := cv u388 [8388561,4030915,3023169,25161155]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e388 : Safe u388 := ck fun p1 : B u388 = some v388 ∧ fg v388 0 1 4 11 => ck fun p2 : fg v388 1 1 94 0x78034092c011000161c1cb1c24b144891c49a34b012049e0129994d1 => ck fun p3 : fg v388 2 2 5 11 => split u388 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e387 : Safe u387 := ck fun p1 : B u387 = some v387 ∧ fg v387 0 3 3 0 ∧ fg v387 4 3 18 80421119898435 => split u387 (jn (cg p1.2.1) (jn (sg e388) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e386 : Safe u386 := ck fun p1 : B u386 = some v386 ∧ fg v386 0 5 10 461928 ∧ fg v386 6 4 10 36877 => split u386 (jn (cg p1.2.1) (jn (sg e387) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e385 : Safe u385 := ck fun p1 : B u385 = some v385 ∧ fg v385 0 7 15 364294 => split u385 (jn (cg p1.2) (sg e386)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e384 : Safe u384 := ck fun p1 : B u384 = some v384 ∧ fg v384 1 5 5 0 => split u384 (jn (sg e385) (cg p1.2)) p1.1
private def u389 := child u383 6737 1
private def v389 := cv u389 [524237,503873,3121095,761799,1572546,2358849,1724610]
private def u390 := child u389 8191 13
private def v390 := cv u390 [4063179,3121095,761799,6094794,1572546,2358849,1724610,6898628,1048385]
private def u391 := child u390 11903 7
private def v391 := cv u391 [8388561,1572546,1724610,6898628,1048385]
private def u392 := child u391 24571 2
private def v392 := cv u392 [8388561,33554387,6898628,16775109]
private def u393 := child u392 107791 4
private def v393 := cv u393 [8388561,33554387,16775109,67100615,50321349]
private def u394 := child u393 131071 17
private def v394 := cv u394 [33554387,16775109,67100615,195018696,50321349]
private def u395 := child u394 524287 19
private def v395 := cv u395 [67100615,195018696,50321349,399426113,268433349,67108673]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e395 : Safe u395 := ck fun p1 : B u395 = some v395 ∧ fg v395 0 2 88 0x1600d0d3c00b0f04920c48d0683c58d070cb0024b024d05829679e0f => ck fun p2 : fg v395 2 4 61 0x59601c51c51c52458349059a18122c240e0b24160d3cf => split u395 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e394 : Safe u394 := ck fun p1 : B u394 = some v394 ∧ fg v394 1 4 30 0x59603865807242414b34d => split u394 (jn (sg e395) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e393 : Safe u393 := ck fun p1 : B u393 = some v393 ∧ fg v393 1 4 12 12947990 => split u393 (jn (sg e394) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e392 : Safe u392 := ck fun p1 : B u392 = some v392 ∧ fg v392 0 2 11 6587789 ∧ fg v392 3 1 1 0 => split u392 (jn (cg p1.2.1) (jn (sg e393) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e391 : Safe u391 := ck fun p1 : B u391 = some v391 ∧ fg v391 0 1 1 0 ∧ fg v391 2 3 13 15092548171 => split u391 (jn (cg p1.2.1) (jn (sg e392) (cg p1.2.2))) p1.1
private def u396 := child u390 16381 1
private def v396 := cv u396 [8388561,4063179,3121095,6094794,1572546,2358849,1724610,6898628]
private def u397 := child u396 24571 2
private def v397 := cv u397 [8388561,4063179,16252877,3121095,12484553,6094794,1724610,6898628]
private def u398 := child u397 26947 2
private def v398 := cv u398 [33554387,16252877,50331602,12484553,49938379,48377798,25161155,50321349]
private def u399 := child u398 253951 13
private def v399 := cv u399 [33554387,50331602,49938379,25161155,50321349,301928390,165562309,32505665,195034306]
private def u400 := child u399 524287 19
private def v400 := cv u400 [50331602,49938379,798868545,50321349,399426113,301928390,603856839,882999241,165562309,520091589,195034306,780137412,67108673,201326145]
private def u401 := child u400 1048573 1
private def v401 := cv u401 [3196059601,2147090379,798868545,3195474371,399426113,301928390,603856839,882999241,1752201667,1314151233,520091589,2080366535,195034306,780137412,402651969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e401 : Safe u401 := ck fun p1 : B u401 = some v401 ∧ fg v401 0 10 81 0x1a02c6851c059214b110e0924481628392093401a0f3c1470e5930 => ck fun p2 : fg v401 10 4 90 0x122c38071c09260048f024883852c0e050e147343870a3892c1c49e59a0d101961b => ck fun p3 : fg v401 14 1 33 0xe02cb120b038b3c1490b11 => split u401 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e400 : Safe u400 := ck fun p1 : B u400 = some v400 ∧ fg v400 0 12 48 0x34050914145008990702438b0e349 ∧ fg v400 13 1 4 11 => split u400 (jn (cg p1.2.1) (jn (sg e401) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e399 : Safe u399 := ck fun p1 : B u399 = some v399 ∧ fg v399 1 8 27 0x4822009341609 => split u399 (jn (sg e400) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e398 : Safe u398 := ck fun p1 : B u398 = some v398 ∧ fg v398 0 1 24 0x480b051cf051472451d5 ∧ fg v398 2 6 43 0x48382c72490160e2438249162871628a892 => split u398 (jn (cg p1.2.1) (jn (sg e399) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e397 : Safe u397 := ck fun p1 : B u397 = some v397 ∧ fg v397 0 3 39 6226097872608779 => ck fun p2 : fg v397 3 3 73 0x1200580702449a001888d44f0242cb2cd007123922cb02cf ∧ fg v397 7 1 12 90957 => split u397 (jn (cg p1.2) (jn (cg p2.1) (jn (sg e398) (cg p2.2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e396 : Safe u396 := ck fun p1 : B u396 = some v396 ∧ fg v396 0 4 7 3094 ∧ fg v396 5 1 6 1163 => ck fun p2 : fg v396 6 2 96 0x38092c24141d30682c92490048916492049258b3c0005869a0d2c916016582d3 => split u396 (jn (cg p1.2.1) (jn (sg e397) (jn (cg p1.2.2) (cg p2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e390 : Safe u390 := ck fun p1 : B u390 = some v390 ∧ fg v390 0 2 2 0 ∧ fg v390 3 5 26 0x6078030348822 => split u390 (jn (cg p1.2.1) (jn (sg e391) (jn (cg p1.2.2) (sg e396)))) p1.1
private def u402 := child u389 7873 1
private def v402 := cv u402 [524237,1572546,2358849,1724610,4030915,3023169]
private def u403 := child u402 8191 13
private def v403 := cv u403 [8388561,33554387,6898628,4030915,16775109,12581315]
private def u404 := child u403 107791 4
private def v404 := cv u404 [8388561,33554387,50331602,16775109,67100615,12581315,82783426]
private def u405 := child u404 131071 17
private def v405 := cv u405 [33554387,50331602,100646856,150970311,67100615,82783426,268433349]
private def u406 := child u405 524287 19
private def v406 := cv u406 [1610350540,6441402318,1031929803,3095789515,883023815,4294934473,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e406 : Safe u406 := ck fun p1 : B u406 = some v406 ∧ fg v406 0 4 47 0x6065818b340b09058166a202459e09 => ck fun p2 : fg v406 4 2 94 0xe01c3cf038903414702a6a848300b24165870a1c90a3890092cb06249072533c1c2d1 => ck fun p3 : fg v406 6 1 14 361423 => split u406 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e405 : Safe u405 := ck fun p1 : B u405 = some v405 ∧ fg v405 1 3 14 302064333 => ck fun p2 : fg v405 4 1 95 0x30587812782c302961a1a01470039224b07143d1091a05245850912580e4960e886453 => ck fun p3 : fg v405 5 2 5 203 => split u405 (jn (sg e406) (jn (cg p1.2) (jn (cg p2) (cg p3)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e404 : Safe u404 := ck fun p1 : B u404 = some v404 ∧ fg v404 1 6 63 0x1920030b00c69e182402922cd44f001cb045100f => split u404 (jn (sg e405) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e403 : Safe u403 := ck fun p1 : B u403 = some v403 ∧ fg v403 0 2 50 0xb3c02c1699e016089a034f => ck fun p2 : fg v403 3 3 62 0x2c05801a1a88121491209048341c91600f4d3 => split u403 (jn (cg p1.2) (jn (sg e404) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e402 : Safe u402 := ck fun p1 : B u402 = some v402 ∧ fg v402 1 5 15 5767885 => split u402 (jn (sg e403) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e389 : Safe u389 := ck fun p1 : B u389 = some v389 ∧ fg v389 2 5 5 6 => split u389 (jn (sg e390) (jn (sg e402) (cg p1.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e383 : Safe u383 := ck fun p1 : B u383 = some v383 ∧ fg v383 0 1 37 0xf015000d0d048795 ∧ fg v383 2 2 2 3 ∧ fg v383 5 3 3 0 => split u383 (jn (cg p1.2.1) (jn (sg e384) (jn (cg p1.2.2.1) (jn (sg e389) (cg p1.2.2.2))))) p1.1
private def u407 := child u119 4463 4
private def v407 := cv u407 [524237,393163,431169,1724867,1142466,1713729]
private def u408 := child u407 6143 11
private def v408 := cv u408 [524237,1142466,1572546]
private def u409 := child u408 8191 13
private def v409 := cv u409 [8388561,9199559,1142466,1572546,1048385]
private def u410 := child u409 17851 2
private def v410 := cv u410 [8388561,33554387,9199559,16775109,36558789]
private def u411 := child u410 131071 17
private def v411 := cv u411 [33554387,73021891,100646856,16775109,67100615,36558789]
private def u412 := child u411 262111 5
private def v412 := cv u412 [33554387,73021891,100646856,199721154,36558789,268433349,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e412 : Safe u412 := ck fun p1 : B u412 = some v412 ∧ fg v412 0 6 91 0xe3860e58934038e1c7091c50a3828a59a0e0a38a59e181c1c4961c1c49a0d312787090514724b0351 => ck fun p2 : fg v412 6 1 11 5383684813 => split u412 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e411 : Safe u411 := ck fun p1 : B u411 = some v411 ∧ fg v411 0 3 78 0x1c68242438e2c0e2920e5860e5893c09120485968844024782211 ∧ fg v411 4 2 6 26 => split u411 (jn (cg p1.2.1) (jn (sg e412) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e410 : Safe u410 := ck fun p1 : B u410 = some v410 ∧ fg v410 1 2 94 0x16051cb0b01cb0b0292051c524d0d440485802c1cd0734092c3c3c058683c7a2 => ck fun p2 : fg v410 3 2 18 3503505613 => split u410 (jn (sg e411) (jn (cg p1.2) (cg p2))) p1.1
private def u413 := child u409 24571 2
private def v413 := cv u413 [8388561,9199559,18280390,16775109]
private def u414 := child u413 131071 17
private def v414 := cv u414 [33554387,9199559,18280390,16775109]
private def u415 := child u414 143743 7
private def v415 := cv u415 [33554387,18280390,16775109,67100615,50321349]
private def u416 := child u415 262111 5
private def v416 := cv u416 [33554387,18280390,50321349,73596355,33550145]
private def u417 := child u416 285631 6
private def v417 := cv u417 [33554387,50321349,73596355,33550145,36560705]
private def u418 := child u417 524221 1
private def v418 := cv u418 [33554387,50321349,73596355,36560705,146243011]
private def u419 := child u418 524287 19
private def v419 := cv u419 [50321349,268433349,73596355,36560705,146243011,67108673]
private def u420 := child u419 571261 1
private def v420 := cv u420 [50321349,399426113,268433349,73596355,67108673,292485571]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e420 : Safe u420 := ck fun p1 : B u420 = some v420 ∧ fg v420 0 4 38 0xc680628480e2cd0127920724d0cd => ck fun p2 : fg v420 4 2 63 0x381cb039a038048e58a292093c02cd0168961472c58f0d => split u420 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e419 : Safe u419 := ck fun p1 : B u419 = some v419 ∧ fg v419 0 3 22 62833410049421 ∧ fg v419 4 2 5 790 => split u419 (jn (cg p1.2.1) (jn (sg e420) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e418 : Safe u418 := ck fun p1 : B u418 = some v418 ∧ fg v418 1 4 9 2852 => split u418 (jn (sg e419) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e417 : Safe u417 := ck fun p1 : B u417 = some v417 ∧ fg v417 0 3 22 0x30032c5869a0cf ∧ fg v417 4 1 1 0 => split u417 (jn (cg p1.2.1) (jn (sg e418) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e416 : Safe u416 := ck fun p1 : B u416 = some v416 ∧ fg v416 0 1 1 0 ∧ fg v416 2 3 6 812 => split u416 (jn (cg p1.2.1) (jn (sg e417) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e415 : Safe u415 := ck fun p1 : B u415 = some v415 ∧ fg v415 0 2 16 26019742 ∧ fg v415 3 2 2 0 => split u415 (jn (cg p1.2.1) (jn (sg e416) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e414 : Safe u414 := ck fun p1 : B u414 = some v414 ∧ fg v414 0 1 1 0 ∧ fg v414 2 2 10 199962 => split u414 (jn (cg p1.2.1) (jn (sg e415) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e413 : Safe u413 := ck fun p1 : B u413 = some v413 ∧ fg v413 1 3 9 101131 => split u413 (jn (sg e414) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e409 : Safe u409 := ck fun p1 : B u409 = some v409 ∧ fg v409 0 2 2 0 ∧ fg v409 4 1 82 0x16018d00e382cd070cf089e0246800a4960d071244f01c39202c93cf => split u409 (jn (cg p1.2.1) (jn (sg e410) (jn (sg e413) (cg p1.2.2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e408 : Safe u408 := ck fun p1 : B u408 = some v408 ∧ fg v408 1 2 2 3 => split u408 (jn (sg e409) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e407 : Safe u407 := ck fun p1 : B u407 = some v407 ∧ fg v407 0 1 14 303696143 => ck fun p2 : fg v407 2 4 83 0x18120038b01490b3c1a21e0c58b34496092c1c002492419634d05963cb => split u407 (jn (cg p1.2) (jn (sg e408) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e119 : Safe u119 := ck fun p1 : B u119 = some v119 ∧ fg v119 0 1 12 851 ∧ fg v119 2 1 13 852939 ∧ fg v119 4 2 2 0 ∧ fg v119 7 7 47 0x1a3c0c79206812163cf063831c1c9 => split u119 (jn (cg p1.2.1) (jn (sg e120) (jn (cg p1.2.2.1) (jn (sg e383) (jn (cg p1.2.2.2.1) (jn (sg e407) (cg p1.2.2.2.2))))))) p1.1
private def u421 := child u118 991 5
private def v421 := cv u421 [524237,393163,215746,863172,1294787,1170372,442312,1769418,971073,1942210,438849,1755587,507331,1141569]
private def u422 := child u421 6143 11
private def v422 := cv u422 [524237,863172,3121095,1294787,1170372,507331,1141569,1572546,2358849]
private def u423 := child u422 8191 13
private def v423 := cv u423 [863172,3452870,3121095,4718541,1294787,1170372,1141569,1572546,2358849,1048385]
private def u424 := child u423 13487 4
private def v424 := cv u424 [8388561,3121095,1572546,2358849,1048385]
private def u425 := child u424 16381 1
private def v425 := cv u425 [8388561,3121095,12484553,12177350,1572546,2358849]
private def u426 := child u425 36857 1
private def v426 := cv u426 [8388561,33554387,37741508]
private def u427 := child u426 131071 17
private def v427 := cv u427 [33554387,129892299,37741508]
private def u428 := child u427 524287 19
private def v428 := cv u428 [129892299,220970952,37741508,268433349,67108673]
private def u429 := child u428 589711 4
private def v429 := cv u429 [129892299,220970952,268433349,67108673,75482945]
private def u430 := child u429 1048573 1
private def v430 := cv u430 [129892299,220970952,268433349,75482945]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e430 : Safe u430 := ck fun p1 : B u430 = some v430 => ck fun p2 : fg v430 0 4 96 0xa3828e680e782c09038489242472c9073468a2438724516091c16396071c2416164872d1341c5091c9 => split u430 (cg p2) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e429 : Safe u429 := ck fun p1 : B u429 = some v429 ∧ fg v429 0 3 3 0 ∧ fg v429 4 1 63 0x9024b2400c68307121c48122c090b244a23cd0702c934d => split u429 (jn (cg p1.2.1) (jn (sg e430) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e428 : Safe u428 := ck fun p1 : B u428 = some v428 ∧ fg v428 0 2 2 0 ∧ fg v428 3 2 2 6 => split u428 (jn (cg p1.2.1) (jn (sg e429) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e427 : Safe u427 := ck fun p1 : B u427 = some v427 ∧ fg v427 1 2 5 1558 => split u427 (jn (sg e428) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e426 : Safe u426 := ck fun p1 : B u426 = some v426 ∧ fg v426 1 2 2 0 => split u426 (jn (sg e427) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e425 : Safe u425 := ck fun p1 : B u425 = some v425 ∧ fg v425 0 5 44 0x282c09032c1a02c2ca82ae00d => split u425 (jn (cg p1.2) (sg e426)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e424 : Safe u424 := ck fun p1 : B u424 = some v424 ∧ fg v424 0 4 9 60 => split u424 (jn (cg p1.2) (sg e425)) p1.1
private def u431 := child u423 16381 1
private def v431 := cv u431 [8388561,3452870,6905799,3121095,4718541,1294787,1170372,1141569,1572546,2358849,7076673]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e431 : Safe u431 := ck fun p1 : B u431 = some v431 ∧ fg v431 0 9 95 0x78164c283838734b01668b02c91200580b002512c1cb1e596092c58160e => ck fun p2 : fg v431 9 2 6 13 => split u431 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e423 : Safe u423 := ck fun p1 : B u423 = some v423 ∧ fg v423 1 8 17 503915544 => split u423 (jn (sg e424) (jn (cg p1.2) (sg e431))) p1.1
private def u432 := child u422 7927 3
private def v432 := cv u432 [524237,863172,3452870,3121095,4718541,1294787,1170372,1572546,2358849]
private def u433 := child u432 8191 13
private def v433 := cv u433 [8388561,3452870,6905799,3121095,12484553,4718541,18874319,1294787,20717511,1572546,2358849,7076673,16775109,12581315]
private def u434 := child u433 48767 7
private def v434 := cv u434 [8388561,33554387,3452870,6905799,16775109,12581315,18726465]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e434 : Safe u434 := ck fun p1 : B u434 = some v434 ∧ fg v434 0 2 12 3855 => ck fun p2 : fg v434 2 1 95 0x90b00681204851c49a0a296048b4490d000e1c7122871c91a78e1e002492458d2cf3cd => ck fun p3 : fg v434 3 4 30 0xc000b0696161e34d => split u434 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
private def u435 := child u433 24571 2
private def v435 := cv u435 [8388561,33554387,36543428,50331602,55246794,12484553,49938379,54815171,18874319,20717511,97406918,36527555,16775109,67100615,12581315,37744067,50321349,113223107]
private def u436 := child u435 131071 17
private def v436 := cv u436 [50331602,55246794,49938379,54815171,219260869,662962124,299630540,128861249,97406918,855354945,386583873,67100615,50321349,399426113,301928390,603856839,113223107,268433349]
private def u437 := child u436 786431 18
private def v437 := cv u437 [3196059601,3508174793,7016349642,855354945,3421419971,386583873,3092671428,1767683266,1597834691,399426113,603856839,4294934473,2130690113,603978946,1207957955]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e437 : Safe u437 := ck fun p1 : B u437 = some v437 ∧ fg v437 0 10 90 0x160058a8a3824b038f0a3824b038f0034740d090b261c240e48e058 => ck fun p2 : fg v437 10 5 25 0x3834384868707090d => split u437 (jn (cg p1.2) (cg p2)) p1.1
private def u438 := child u436 863231 10
private def v438 := cv u438 [3196059601,386583873,3092671428,1597834691,399426113,301928390,603856839,268433349,2130690113,220987074,3535794118]
private def u439 := child u438 4194271 5
private def v439 := cv u439 [3196059601,8247123911,3092671428,1597834691,8311047233,9661710283,19323420620,3535794118,2147466691]
private def u440 := child u439 33554167 3
private def v440 := cv u440 [3196059601,8247123911,32988495817,3092671428,8311047233,9661710283,19323420620,3535794118,12884800065]
private def u441 := child u440 55246783 6
private def v441 := cv u441 [51136954325,8247123911,32988495817,103066632144,8311047233,132976756677,9661710283,19323420620,76689825735,68718933957,12884800065,51539200451]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e441 : Safe u441 := ck fun p1 : B u441 = some v441 ∧ fg v441 0 10 84 0x48d028e58092cd0a059e00a3c28a485007343ca8a1228a2872d101a1470e396 => ck fun p2 : fg v441 10 2 14 5920491791 => split u441 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e440 : Safe u440 := ck fun p1 : B u440 = some v440 ∧ fg v440 0 7 28 0x3824123c160340d ∧ fg v440 8 1 2 7 => split u440 (jn (cg p1.2.1) (jn (sg e441) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e439 : Safe u439 := ck fun p1 : B u439 = some v439 ∧ fg v439 0 8 20 317924231447433 => split u439 (jn (cg p1.2) (sg e440)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e438 : Safe u438 := ck fun p1 : B u438 = some v438 ∧ fg v438 0 7 20 757392609798 ∧ fg v438 8 3 51 0xa3868024b00b343816880220b3a => split u438 (jn (cg p1.2.1) (jn (sg e439) (cg p1.2.2))) p1.1
private def u442 := child u436 1048447 7
private def v442 := cv u442 [219260869,1207959509,662962124,299630540,128861249,855354945,386583873,399426113,301928390,603856839,1811570631,268433349,2130690113,134201153,402603585]
private def u443 := child u442 2013457 1
private def v443 := cv u443 [137438953439,56572772308,84859158483,339436634069,154587365327,84841893830,169683787719,57970261964,25769607114,42429255489,25766633415,65976958921,49482719175,296896315336]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e443 : Safe u443 := ck fun p1 : B u443 = some v443 ∧ fg v443 0 8 53 0x1c90e4838e028e09122403221c93405834f038d => ck fun p2 : fg v443 8 2 56 0xa0e24b0c49601a140c7249125870a0514d1471451c051511455d3 => ck fun p3 : fg v443 10 2 95 0x7243819209058d4c1c58143891a1c28724072428392482c5147245147144816240d445147241c96d3 => ck fun p4 : fg v443 12 2 23 320511175353169 => split u443 (jn (cg p1.2) (jn (cg p2) (jn (cg p3) (cg p4)))) p1.1
private def u444 := child u442 4194271 5
private def v444 := cv u444 [3196059601,3508174793,1207959509,662962124,299630540,855354945,3421419971,386583873,3092671428,399426113,301928390,603856839,1811570631,402603585,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e444 : Safe u444 := ck fun p1 : B u444 = some v444 ∧ fg v444 0 10 79 0x49a140b0d0e05892530088582c340c58a09031248b1a249072424 => ck fun p2 : fg v444 10 3 77 0x4407242602c120038734f0381c4c0c1c4816690838155 => ck fun p3 : fg v444 13 2 22 23018675225 => split u444 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
private def u445 := child u442 2096893 1
private def v445 := cv u445 [3196059601,51136954325,3508174793,7016349642,56130797517,38352715731,36495146952,8247123911,32988495817,3421419971,3092671428,18556028869,37112057798,9661710283,19323420620,10605236675,4294934473,25769607114,42429255489,34087092545]
private def u446 := child u445 67108351 9
private def v446 := cv u446 [137438953439,56572772308,51136954325,56130797517,84859158483,38352715731,36495146952,8247123911,32988495817,82114080710,18556028869,37112057798,74224115655,9661710283,19323420620,154587365327,10605236675,84841893830,76689825735,57970261964,34087092545,34359475651,51539213506]
private def u447 := child u446 301928447 12
private def v447 := cv u447 [137438953439,56572772308,51136954325,56130797517,36495146952,32988495817,34087092545,206132969417,204522555586,34359475651,51539213506]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e447 : Safe u447 := ck fun p1 : B u447 = some v447 ∧ fg v447 0 6 63 0xe48a382c0e380a681e98305a6024b001e982416 => ck fun p2 : fg v447 6 3 76 0xb240340e1c039e053438d0e2445102c0c3870e2469a581892c251 => ck fun p3 : fg v447 9 2 81 0x2c01600cb048b04870e1e0e0a38e4870b4d3090492181c1960d3403d9 => split u447 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e446 : Safe u446 := ck fun p1 : B u446 = some v446 ∧ fg v446 0 10 95 0x1300019e5c006970904838481201ed80f0034987004416 => ck fun p2 : fg v446 10 4 72 0xa5800cb0e0a39203c0d04812048a4872cb00e340f5dd0389 => ck fun p3 : fg v446 15 6 76 0x3c001c93406597004834126c00a396580249240127a6 => ck fun p4 : fg v446 21 2 56 0x32607007000b170e05808808a7 => split u446 (jn (cg p1.2) (jn (cg p2) (jn (sg e447) (jn (cg p3) (cg p4))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e445 : Safe u445 := ck fun p1 : B u445 = some v445 ∧ fg v445 0 9 80 0xe120b2600e58701920609122cb260a3800162c2449a6838e482d5 => ck fun p2 : fg v445 9 5 96 0x2a0a3802472414b4c024b2c00114c001c49a6824d0a383960701c9126849d => ck fun p3 : fg v445 14 2 13 106515 ∧ fg v445 17 3 3 0 => split u445 (jn (cg p1.2) (jn (cg p2) (jn (cg p3.1) (jn (sg e446) (cg p3.2))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e442 : Safe u442 := ck fun p1 : B u442 = some v442 ∧ fg v442 0 4 14 44058245915213 ∧ fg v442 5 6 32 0x90902415058a1a0916 ∧ fg v442 12 1 1 0 ∧ fg v442 14 1 8 4623 => split u442 (jn (cg p1.2.1) (jn (sg e443) (jn (cg p1.2.2.1) (jn (sg e444) (jn (cg p1.2.2.2.1) (jn (sg e445) (cg p1.2.2.2.2))))))) p1.1
private def u448 := child u436 786271 5
private def v448 := cv u448 [3196059601,3508174793,7016349642,1207959509,662962124,855354945,3421419971,386583873,3092671428,1767683266,1597834691,4294934473,2130690113,2415424452,905784129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e448 : Safe u448 := ck fun p1 : B u448 = some v448 => ck fun p2 : fg v448 0 10 96 0x3c28a090a120a0544d0a28e48a0e3838d547824122c3832c2209090b0d062c2209078 => ck fun p3 : fg v448 10 5 21 3862253806603 => split u448 (jn (cg p2) (cg p3)) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e436 : Safe u436 := ck fun p1 : B u436 = some v436 ∧ fg v436 2 6 59 0x1c3428d00b0d048120c068a20d0b0e24091611 => ck fun p2 : fg v436 8 3 50 0xe1a07090f01cb058981c90e00524d351 ∧ fg v436 13 5 20 633974246810642 => split u436 (jn (sg e437) (jn (sg e438) (jn (cg p1.2) (jn (cg p2.1) (jn (sg e442) (jn (sg e448) (cg p2.2))))))) p1.1
private def u449 := child u435 524287 19
private def v449 := cv u449 [36543428,50331602,55246794,49938379,54815171,128861249,97406918,36527555,67100615,37744067,50321349,113223107,67108673]
private def u450 := child u449 786271 5
private def v450 := cv u450 [50331602,55246794,54815171,128861249,97406918,67100615,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e450 : Safe u450 := ck fun p1 : B u450 = some v450 ∧ fg v450 0 6 93 0xf08801234680b006064c44440b005824164c2200c0e0cb1a355 => ck fun p2 : fg v450 6 2 5 11 => split u450 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e449 : Safe u449 := ck fun p1 : B u449 = some v449 ∧ fg v449 0 1 86 0x90380700b34d1a0482401a093c78d3c01a1e04801a1e1e355 => ck fun p2 : fg v449 1 6 93 0x2c3838068d02c0e49288123409441600d110d02c01e11001a353 => ck fun p3 : fg v449 7 3 47 0x122c01e110181892cb032c014524b2c334f ∧ fg v449 11 2 5 22 => split u449 (jn (cg p1.2) (jn (cg p2) (jn (cg p3.1) (jn (sg e450) (cg p3.2))))) p1.1
private def u451 := child u435 195071 9
private def v451 := cv u451 [33554387,50331602,55246794,97406918,16775109,67100615,50321349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e451 : Safe u451 := ck fun p1 : B u451 = some v451 ∧ fg v451 0 5 93 0xd0e26071c00a38b441c07064890a69e0a3809260161c4400e486ae182c255 => ck fun p2 : fg v451 5 2 29 0x9048b2c07242c90e39a0b => split u451 (jn (cg p1.2) (cg p2)) p1.1
private def u452 := child u435 262111 5
private def v452 := cv u452 [33554387,36543428,50331602,55246794,49938379,54815171,18874319,20717511,128861249,97406918,36527555,50321349,113223107,33550145]
private def u453 := child u452 524287 19
private def v453 := cv u453 [36543428,50331602,55246794,49938379,54815171,219260869,299630540,128861249,97406918,36527555,50321349,301928390,113223107,301951809,67108673,201326145]
private def u454 := child u453 786271 5
private def v454 := cv u454 [50331602,55246794,54815171,219260869,299630540,128861249,97406918,386583873,301951809,67108673,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e454 : Safe u454 := ck fun p1 : B u454 = some v454 ∧ fg v454 0 9 82 0x58a1601960b147014724340111a1c5a20a028e4803921cb072439612797 => ck fun p2 : fg v454 9 2 35 0x48700a0d0e0a59a14110259 => split u454 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e453 : Safe u453 := ck fun p1 : B u453 = some v453 ∧ fg v453 0 1 58 0x90701c980143848e0b1cd05854240f01c457 => ck fun p2 : fg v453 1 2 90 0x7801458d01a1aa80c16a800b028e2c07990090341c240935d => ck fun p3 : fg v453 3 7 66 0x7141c714b1c9120e680f058034340094414071c93c121d3 ∧ fg v453 11 5 24 17848520 => split u453 (jn (cg p1.2) (jn (cg p2) (jn (cg p3.1) (jn (sg e454) (cg p3.2))))) p1.1
private def u455 := child u452 524221 1
private def v455 := cv u455 [33554387,36543428,50331602,55246794,49938379,54815171,219260869,299630540,128861249,97406918,36527555,50321349,301928390,113223107]
private def u456 := child u455 524287 19
private def v456 := cv u456 [50331602,55246794,49938379,54815171,219260869,662962124,299630540,128861249,97406918,855354945,386583873,50321349,399426113,301928390,603856839,113223107,603902529,67108673,201326145]
private def u457 := child u456 786271 5
private def v457 := cv u457 [3196059601,3508174793,7016349642,1207959509,662962124,855354945,3421419971,386583873,3092671428,603902529,4831220676,1073739717,2415914435,4831828932,2415424452,905784129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e457 : Safe u457 := ck fun p1 : B u457 = some v457 => ck fun p2 : fg v457 0 14 96 0x5401202dd0707162c1c383c1c3050b0a072c90d11a090e1c1c1c934346848 => ck fun p3 : fg v457 14 2 10 1853455 => split u457 (jn (cg p2) (cg p3)) p1
private def u458 := child u456 1048573 1
private def v458 := cv u458 [219260869,1207959509,662962124,299630540,128861249,855354945,386583873,399426113,301928390,603856839,1811570631,603902529,402651969,1207956033]
private def u459 := child u458 2013457 1
private def v459 := cv u459 [137438953439,56572772308,84859158483,339436634069,154587365327,84841893830,169683787719,57970261964,137438560203,75430147266,412315680715,65976958921,49482719175,296896315336]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e459 : Safe u459 := ck fun p1 : B u459 = some v459 ∧ fg v459 0 7 84 0x48e125870482c0e2c120600b3c0287242d3071a7806680cf4c038493 => ck fun p2 : fg v459 7 4 51 0x70059e681c01203c99e1c38125824f => ck fun p3 : fg v459 11 1 96 0x1202cb2c0e0b02848058f1603c2a298120e0e2cb01e145241202c06124455b => ck fun p4 : fg v459 12 2 40 0x381c0582913c1438090e0e4d9 => split u459 (jn (cg p1.2) (jn (cg p2) (jn (cg p3) (cg p4)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e458 : Safe u458 := ck fun p1 : B u458 = some v458 ∧ fg v458 0 4 9 1345888715 ∧ fg v458 5 9 36 0x141a1c1c50704c121c5110716 => split u458 (jn (cg p1.2.1) (jn (sg e459) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e456 : Safe u456 := ck fun p1 : B u456 = some v456 ∧ fg v456 0 1 48 0xe145890700b81c689009220e0a3921d => ck fun p2 : fg v456 1 1 84 0x1202c380090b2c1204859a7801688e82c1c902c2c581c92406597 => ck fun p3 : fg v456 2 6 81 0x480e44058a0e5848e0b03824380cb1639600c33418882c0e49a7863c90324f => ck fun p4 : fg v456 8 3 23 0xe5851c580b090d3 ∧ fg v456 12 5 10 467986 ∧ fg v456 18 1 7 17 => split u456 (jn (cg p1.2) (jn (cg p2) (jn (cg p3) (jn (cg p4.1) (jn (sg e457) (jn (cg p4.2.1) (jn (sg e458) (cg p4.2.2)))))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e455 : Safe u455 := ck fun p1 : B u455 = some v455 ∧ fg v455 1 10 69 0x14b0901203960a78061288090581c196a801a0b0353 => ck fun p2 : fg v455 11 3 38 0x121c0c70903921239a01c164d5 => split u455 (jn (sg e456) (jn (cg p1.2) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e452 : Safe u452 := ck fun p1 : B u452 = some v452 ∧ fg v452 1 12 79 0x1c16009451070a392581c1c127851c29a1c14b0682c0781c1925824d => split u452 (jn (sg e453) (jn (cg p1.2) (sg e455))) p1.1
private def u460 := child u435 196583 3
private def v460 := cv u460 [33554387,36543428,50331602,55246794,49938379,54815171,219260869,128861249,97406918,50321349,201300932]
private def u461 := child u460 524287 19
private def v461 := cv u461 [36543428,50331602,55246794,49938379,54815171,219260869,128861249,97406918,386583873,50321349,399426113,301928390,201300932,67108673,201326145]
private def u462 := child u461 786271 5
private def v462 := cv u462 [219260869,128861249,97406918,855354945,386583873,201300932,1207805893,1073739717,201326145]
private def u463 := child u462 2013457 1
private def v463 := cv u463 [201300932,1207805893,1073739717,201326145,2415424452]
private def u464 := child u463 3145327 4
private def v464 := cv u464 [137438953439,56572772308,37715109570,51539509193,206158036939,226290657731,103058112459,339367143875,65976958921,49482719175,103066075081]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e464 : Safe u464 := ck fun p1 : B u464 = some v464 ∧ fg v464 0 8 65 0x1201472448f4400922781c3872c049a0c4870c486780cd => ck fun p2 : fg v464 8 3 54 0x1244d14514b01c022780e141a78380e3d3 => split u464 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e463 : Safe u463 := ck fun p1 : B u463 = some v463 ∧ fg v463 1 4 28 0x51c90e5839209092c39a12 => split u463 (jn (sg e464) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e462 : Safe u462 := ck fun p1 : B u462 = some v462 ∧ fg v462 0 1 1 0 ∧ fg v462 2 7 15 88304961737161 => split u462 (jn (cg p1.2.1) (jn (sg e463) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e461 : Safe u461 := ck fun p1 : B u461 = some v461 ∧ fg v461 0 9 75 0x316058683839212090b01259e0724147147149091c1cb14d24d070a0d11 => ck fun p2 : fg v461 10 5 44 0x509098028e28e34142961e64044 => split u461 (jn (cg p1.2) (jn (sg e462) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e460 : Safe u460 := ck fun p1 : B u460 = some v460 ∧ fg v460 1 10 36 0xc01960c94c01c90c24142490f => split u460 (jn (sg e461) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e435 : Safe u435 := ck fun p1 : B u435 = some v435 ∧ fg v435 2 3 21 257774977617 ∧ fg v435 6 6 71 0xb0070a2922c58162c69a1202438a1c5243962c1c2c340e1492cf3c ∧ fg v435 13 1 1 0 => ck fun p2 : fg v435 15 3 14 1954 => split u435 (jn (sg e436) (jn (sg e449) (jn (cg p1.2.1) (jn (sg e451) (jn (cg p1.2.2.1) (jn (sg e452) (jn (cg p1.2.2.2) (jn (sg e460) (cg p2))))))))) p1.1
private def u465 := child u433 36857 1
private def v465 := cv u465 [8388561,33554387,36543428,3452870,6905799,3121095,12484553,16775109,12581315,37741508,28306114]
private def u466 := child u465 131071 17
private def v466 := cv u466 [33554387,36543428,50331602,55246794,12484553,49938379,54815171,16775109,67100615,12581315,37741508,28306114]
private def u467 := child u466 262111 5
private def v467 := cv u467 [33554387,36543428,50331602,55246794,49938379,54815171,97406918,37741508,28306114,33550145]
private def u468 := child u467 524221 1
private def v468 := cv u468 [33554387,36543428,50331602,55246794,49938379,54815171,97406918,37741508]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e468 : Safe u468 := ck fun p1 : B u468 = some v468 => ck fun p2 : fg v468 0 7 96 0x161601e01e0780480c346816161ac8001a09068580c48b443d7 => ck fun p3 : fg v468 7 1 8 19 => split u468 (jn (cg p2) (cg p3)) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e467 : Safe u467 := ck fun p1 : B u467 = some v467 ∧ fg v467 0 9 57 0x2cb0b011000c2c05400162434357 => split u467 (jn (cg p1.2) (sg e468)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e466 : Safe u466 := ck fun p1 : B u466 = some v466 ∧ fg v466 0 7 94 0x244848024b2cb2406241c48122cd02cb122cb2c0b1668002a000783d7 => ck fun p2 : fg v466 8 4 14 362134 => split u466 (jn (cg p1.2) (jn (sg e467) (cg p2))) p1.1
private def u469 := child u465 107903 7
private def v469 := cv u469 [8388561,33554387,16775109,37741508,27623106]
private def u470 := child u469 131071 17
private def v470 := cv u470 [33554387,128861249,16775109,67100615,37741508,27623106,110492612]
private def u471 := child u470 524287 19
private def v471 := cv u471 [128861249,67100615,37741508,110492612,268433349,67108673]
private def u472 := child u471 589711 4
private def v472 := cv u472 [128861249,67100615,110492612,268433349,67108673,75482945]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e472 : Safe u472 := ck fun p1 : B u472 = some v472 ∧ fg v472 0 2 94 0x49203890e12122c69a001e6805960d02cf2c0481a2cb05834121278485a2 => ck fun p2 : fg v472 2 3 37 0x90b090d2c0585921c396340b => ck fun p3 : fg v472 5 1 81 0x1258012160d2cd01a02c293090b02c161a782416780524b2c2cd => split u472 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e471 : Safe u471 := ck fun p1 : B u471 = some v471 ∧ fg v471 0 2 33 0x91c480b0b1668d030d1e ∧ fg v471 3 3 6 1580 => split u471 (jn (cg p1.2.1) (jn (sg e472) (cg p1.2.2))) p1.1
private def u473 := child u470 431611 2
private def v473 := cv u473 [33554387,128861249,67100615,37741508,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e473 : Safe u473 := ck fun p1 : B u473 = some v473 ∧ fg v473 0 3 88 0x2c120b24048b07126890160cf02c78092205818187121c58d3c1a241a68d => ck fun p2 : fg v473 3 2 26 0x39258a1cb0244920e58d => split u473 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e470 : Safe u470 := ck fun p1 : B u470 = some v470 ∧ fg v470 1 3 75 0x489049a1c091239209343c065812392092c90385828b343812587a2 => ck fun p2 : fg v470 4 1 54 0x30d1a0240c48702490e58b0303922c69e19e0c78d ∧ fg v470 6 1 1 0 => split u470 (jn (sg e471) (jn (cg p1.2) (jn (cg p2.1) (jn (sg e473) (cg p2.2))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e469 : Safe u469 := ck fun p1 : B u469 = some v469 ∧ fg v469 1 4 70 0x5803030cb16161a34b090241cb0e2c59602448b165803469a => split u469 (jn (sg e470) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e465 : Safe u465 := ck fun p1 : B u465 = some v465 ∧ fg v465 1 3 42 0x51228712121258b160e0e0e4870e1258d3c ∧ fg v465 5 6 30 0x5804c18b0a38a3890e24d => split u465 (jn (sg e466) (jn (cg p1.2.1) (jn (sg e469) (cg p1.2.2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e433 : Safe u433 := ck fun p1 : B u433 = some v433 ∧ fg v433 0 3 29 534912844851215 ∧ fg v433 4 5 11 928786 ∧ fg v433 11 3 5 9 => split u433 (jn (cg p1.2.1) (jn (sg e434) (jn (cg p1.2.2.1) (jn (sg e435) (jn (sg e465) (cg p1.2.2.2)))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e432 : Safe u432 := ck fun p1 : B u432 = some v432 ∧ fg v432 1 8 19 3495955213 => split u432 (jn (sg e433) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e422 : Safe u422 := ck fun p1 : B u422 = some v422 ∧ fg v422 1 4 7 11 ∧ fg v422 6 3 3 0 => split u422 (jn (sg e423) (jn (cg p1.2.1) (jn (sg e432) (cg p1.2.2)))) p1.1
private def u474 := child u421 3371 2
private def v474 := cv u474 [524237,393163,3121095,4718541,1170372,507331,1141569]
private def u475 := child u474 8191 13
private def v475 := cv u475 [8388561,3121095,12484553,4718541,18874319,12177350,10355652,16775109,12581315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e475 : Safe u475 := ck fun p1 : B u475 = some v475 ∧ fg v475 0 1 17 3935507 => ck fun p2 : fg v475 1 4 96 0x4920078001a584858069e01c49a00c48e4960d34580489069624580d5d3 => ck fun p3 : fg v475 5 4 4 0 => split u475 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e474 : Safe u474 := ck fun p1 : B u474 = some v474 ∧ fg v474 1 4 84 0x502851c1218908a20a28e01c1248b2c24b16580e0e583441424261490243db => ck fun p2 : fg v474 5 2 32 0x3800b240b34d0483d1 => split u474 (jn (sg e475) (jn (cg p1.2) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e421 : Safe u421 := ck fun p1 : B u421 = some v421 ∧ fg v421 0 1 27 180389053273 => ck fun p2 : fg v421 3 11 85 0x48034160b818384801c7835b54071c71216486580165891c48 => split u421 (jn (cg p1.2) (jn (sg e422) (jn (sg e474) (cg p2)))) p1.1
private def u476 := child u118 761 1
private def v476 := cv u476 [524237,4063179,2229954,863172,3452870,761799,4718541,1294787,2337732,876609]
private def u477 := child u476 8191 13
private def v477 := cv u477 [8388561,4063179,16252877,2229954,3452870,6905799,6094794,13380035,4718541,18874319,20717511,10035009,27371585,2337732,18702279,7013316,16775109,12581315]
private def u478 := child u477 63487 11
private def v478 := cv u478 [8388561,33554387,50331602,6905799,55246794,4718541,18874319,20717511,27371585,18702279,37404616,7013316,16775109,12581315,37744067]
private def u479 := child u478 131071 17
private def v479 := cv u479 [33554387,50331602,55246794,18874319,20717511,27371585,18702279,37404616,16775109,67100615,12581315,37744067]
private def u480 := child u479 262111 5
private def v480 := cv u480 [33554387,50331602,55246794,18874319,20717511,27371585,18702279,37404616,112213960,33550145]
private def u481 := child u480 427681 1
private def v481 := cv u481 [33554387,50331602,33550145,218972611]
private def u482 := child u481 524221 1
private def v482 := cv u482 [33554387,50331602,268433349,218972611]
private def u483 := child u482 524287 19
private def v483 := cv u483 [1207959509,780128198,268433349,218972611,656917955,1313835972,603902529,1073739717,201326145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e483 : Safe u483 := ck fun p1 : B u483 = some v483 ∧ fg v483 0 3 14 13388 => ck fun p2 : fg v483 3 5 89 0x1602c58f00b04870b003550130068680e583801e6965c393 => ck fun p3 : fg v483 8 1 26 0x2c2404891248891 => split u483 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e482 : Safe u482 := ck fun p1 : B u482 = some v482 ∧ fg v482 1 3 18 54952653 => split u482 (jn (sg e483) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e481 : Safe u481 := ck fun p1 : B u481 = some v481 ∧ fg v481 0 2 76 0x9000d1e1e00050784870606392172a00681e3c164d1 ∧ fg v481 3 1 1 0 => split u481 (jn (cg p1.2.1) (jn (sg e482) (cg p1.2.2))) p1.1
private def u484 := child u480 524221 1
private def v484 := cv u484 [33554387,50331602,55246794,37404616,112213960,224427977]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e484 : Safe u484 := ck fun p1 : B u484 = some v484 => ck fun p2 : fg v484 0 1 96 0x110050e48b0e05809243961c5922510e0068d091a34003c4416038e4920cb457 => ck fun p3 : fg v484 1 5 12 723209 => split u484 (jn (cg p2) (cg p3)) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e480 : Safe u480 := ck fun p1 : B u480 = some v480 ∧ fg v480 0 5 62 0x70e2490e090e3893430e01e0120c3893c058d04818b355 => ck fun p2 : fg v480 6 3 61 0x9038907122c48e6800e1c68d0484832c070b1a24944f => split u480 (jn (cg p1.2) (jn (sg e481) (jn (cg p2) (sg e484)))) p1.1
private def u485 := child u479 196583 3
private def v485 := cv u485 [33554387,50331602,55246794,27371585,18702279,37404616]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e485 : Safe u485 := ck fun p1 : B u485 = some v485 ∧ fg v485 0 3 30 0x2c090b02c34242d3 => ck fun p2 : fg v485 3 1 91 0x2c0e24382cd0e120624724265403458192489048161634163c243890b4cf => ck fun p3 : fg v485 4 2 31 0x385122c28e24782488924b => split u485 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e479 : Safe u479 := ck fun p1 : B u479 = some v479 => ck fun p2 : fg v479 0 7 96 0xa049601659e681404960900b0f34d3400392242c34d2424b000d0903922d3 => ck fun p3 : fg v479 7 1 1 0 ∧ fg v479 9 1 1 0 ∧ fg v479 11 1 1 0 => split u479 (jn (cg p2) (jn (cg p3.1) (jn (sg e480) (jn (cg p3.2.1) (jn (sg e485) (cg p3.2.2)))))) p1
private def u486 := child u478 107903 7
private def v486 := cv u486 [8388561,33554387,50331602,18702279,37404616,16775109,67100615,12581315,27623106,41434689]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e486 : Safe u486 := ck fun p1 : B u486 = some v486 ∧ fg v486 0 5 47 0x1c92402cb340221c24487160a38b161cd => ck fun p2 : fg v486 5 5 93 0xa072c241249e6838514924196580121228e1a1cd3c0e02459a0e0249147091471228e389455 => split u486 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e478 : Safe u478 := ck fun p1 : B u478 = some v478 ∧ fg v478 1 2 2 0 => ck fun p2 : fg v478 4 11 95 0x88034d00b2c1a12160585c1c48e19203848b2cd02c0502890b1658a0e39249a => split u478 (jn (sg e479) (jn (cg p1.2) (jn (sg e486) (cg p2)))) p1.1
private def u487 := child u477 34843 2
private def v487 := cv u487 [33554387,50331602,18874319,18702279,37404616,112213960,16775109,67100615,12581315,37744067,17839555]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e487 : Safe u487 := ck fun p1 : B u487 = some v487 => ck fun p2 : fg v487 0 4 96 0x2c58a071cb2c3871c90e381628e090068788809051c483c1e1cd048044145044f2d5 => ck fun p3 : fg v487 4 7 55 0x1c38a0341c9142c18e881c1472d502c2401a68389 => split u487 (jn (cg p2) (cg p3)) p1
private def u488 := child u477 53951 6
private def v488 := cv u488 [8388561,33554387,16252877,50331602,6094794,18702279,37404616,36235715,16775109,12581315]
private def u489 := child u488 131071 17
private def v489 := cv u489 [33554387,16252877,50331602,18702279,37404616,36235715,16775109,67100615,12581315,82868675]
private def u490 := child u489 253951 13
private def v490 := cv u490 [33554387,50331602,18702279,37404616,16775109,67100615,82868675,32505665,195034306]
private def u491 := child u490 524287 19
private def v491 := cv u491 [50331602,37404616,67100615,82868675,268433349,520091589,195034306,67108673,201326145]
private def u492 := child u491 1048447 7
private def v492 := cv u492 [82868675,268433349,520091589,195034306,780137412,67108673,201326145,134201153,402603585]
private def u493 := child u492 1048573 1
private def v493 := cv u493 [3535732682,1325899719,4294934473,520091589,2080366535,780137412,6241099719]
private def u494 := child u493 8126431 5
private def v494 := cv u494 [3535732682,4294934473,25769607114,25766633415,4160732611,16642930629]
private def u495 := child u494 65011447 3
private def v495 := cv u495 [42428792780,4294934473,25769607114,25766633415,49928791234]
private def u496 := child u495 67108351 9
private def v496 := cv u496 [137438953439,204279381974,612838146006,42428792780,549688180685,204254250690,306381376065,137438560203,412315680715,133143443397,49928791234,51539213506]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e496 : Safe u496 := ck fun p1 : B u496 = some v496 ∧ fg v496 0 9 66 0x2404816160058d4530481890e12681602c02d3 => ck fun p2 : fg v496 9 1 82 0x38901c481c2c582c0a3809221c2c6a2981601603160d0048d4d7 => ck fun p3 : fg v496 10 2 77 0xa1c90b16071a12240c90581635102438d0685244870a39202c2478351 => split u496 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e495 : Safe u495 := ck fun p1 : B u495 = some v495 ∧ fg v495 0 1 1 0 ∧ fg v495 2 3 3 0 => split u495 (jn (cg p1.2.1) (jn (sg e496) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e494 : Safe u494 := ck fun p1 : B u494 = some v494 ∧ fg v494 0 4 23 224345656077 ∧ fg v494 5 1 1 0 => split u494 (jn (cg p1.2.1) (jn (sg e495) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e493 : Safe u493 := ck fun p1 : B u493 = some v493 ∧ fg v493 0 3 3 6 ∧ fg v493 4 3 8 2825 => split u493 (jn (cg p1.2.1) (jn (sg e494) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e492 : Safe u492 := ck fun p1 : B u492 = some v492 ∧ fg v492 0 5 37 0x6680389160c785149090e48734f => ck fun p2 : fg v492 6 3 89 0x1a0e4838e1634b028e1c5920680b004868680e2458163c0d1326541c9 => split u492 (jn (cg p1.2) (jn (sg e493) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e491 : Safe u491 := ck fun p1 : B u491 = some v491 ∧ fg v491 0 2 28 0x3016482491618d34032cb ∧ fg v491 3 6 34 0x19603890d0a29228e59a8809 => split u491 (jn (cg p1.2.1) (jn (sg e492) (cg p1.2.2))) p1.1
private def u497 := child u490 262111 5
private def v497 := cv u497 [3535732682,1325899719,4294934473,520091589,2080366535,780137412,6241099719,6441639879]
private def u498 := child u497 8126431 5
private def v498 := cv u498 [3535732682,4294934473,25769607114,6441639879,4160732611,16642930629]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e498 : Safe u498 := ck fun p1 : B u498 = some v498 ∧ fg v498 0 4 62 0x700b060123871224b01920072cb2492cf0d2c78389058d => ck fun p2 : fg v498 4 2 38 0xb070e381c02cd340e049698f => split u498 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e497 : Safe u497 := ck fun p1 : B u497 = some v497 ∧ fg v497 0 3 3 6 ∧ fg v497 4 4 9 4619 => split u497 (jn (cg p1.2.1) (jn (sg e498) (cg p1.2.2))) p1.1
private def u499 := child u490 507901 1
private def v499 := cv u499 [33554387,50331602,37404616,67100615,82868675,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e499 : Safe u499 := ck fun p1 : B u499 = some v499 ∧ fg v499 0 2 87 0xe28070e3c1228143241452453c28e0e2453414583838b0a481c28e39235154f3c50e39228714707251 => ck fun p2 : fg v499 2 4 39 0x1800f1e09048e49e039224592247 => split u499 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e490 : Safe u490 := ck fun p1 : B u490 = some v490 ∧ fg v490 1 3 15 1237802615497 ∧ fg v490 5 2 6 13 ∧ fg v490 8 1 1 0 => split u490 (jn (sg e491) (jn (cg p1.2.1) (jn (sg e497) (jn (cg p1.2.2.1) (jn (sg e499) (cg p1.2.2.2)))))) p1.1
private def u500 := child u489 262111 5
private def v500 := cv u500 [33554387,50331602,195035087,18702279,37404616,36235715,82868675,33550145]
private def u501 := child u500 524221 1
private def v501 := cv u501 [33554387,50331602,195035087,37404616,36235715,289886150,82868675,268433349]
private def u502 := child u501 524287 19
private def v502 := cv u502 [1560281042,3120562131,1546059722,289886150,3535732682,1325899719,268433349,520089665,1073739717,2080370753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e502 : Safe u502 := ck fun p1 : B u502 = some v502 ∧ fg v502 0 6 8 72 => ck fun p2 : fg v502 6 1 90 0x1603923c002c0d0160b068ab20b0126870609161c7014d1a123449a38f => ck fun p3 : fg v502 7 3 29 0x9048881c924514b0a1cb0d => split u502 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e501 : Safe u501 := ck fun p1 : B u501 = some v501 ∧ fg v501 1 7 15 19336937801 => split u501 (jn (sg e502) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e500 : Safe u500 := ck fun p1 : B u500 = some v500 ∧ fg v500 0 7 57 0x1c2920e024182458d11024120091a68092d9 => split u500 (jn (cg p1.2) (sg e501)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e489 : Safe u489 := ck fun p1 : B u489 = some v489 ∧ fg v489 0 1 30 0x480343c0592048b251 ∧ fg v489 2 4 27 0x24121c48583961a592 ∧ fg v489 7 3 19 3516982934 => split u489 (jn (cg p1.2.1) (jn (sg e490) (jn (cg p1.2.2.1) (jn (sg e500) (cg p1.2.2.2))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e488 : Safe u488 := ck fun p1 : B u488 = some v488 ∧ fg v488 1 7 90 0xa072492c003cf0048226801cb070e79a01c1e781238a1c91603530626 => ck fun p2 : fg v488 8 2 25 0x18e244800f3c0911 => split u488 (jn (sg e489) (jn (cg p1.2) (cg p2))) p1.1
private def u503 := child u477 107903 7
private def v503 := cv u503 [8388561,33554387,16252877,18702279,16775109,12581315,27623106]
private def u504 := child u503 131071 17
private def v504 := cv u504 [33554387,16252877,50331602,18702279,37404616,36235715,16775109,12581315,27623106,41434689]
private def u505 := child u504 253951 13
private def v505 := cv u505 [33554387,50331602,18702279,37404616,16775109,67100615,27623106,41434689,32505665]
private def u506 := child u505 262111 5
private def v506 := cv u506 [33554387,50331602,18702279,37404616,27623106,41434689,32505665,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e506 : Safe u506 := ck fun p1 : B u506 = some v506 ∧ fg v506 0 4 57 0x12596165859204960712485960e1c1658f00f => ck fun p2 : fg v506 4 2 71 0x1602c242d13400a0a496683873cd012090e24f340483cf => ck fun p3 : fg v506 6 2 66 0x24099e0016583890c1c492160e2490b4cf0070451 => split u506 (jn (cg p1.2) (jn (cg p2) (cg p3))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e505 : Safe u505 := ck fun p1 : B u505 = some v505 ∧ fg v505 0 4 13 2370612 ∧ fg v505 5 4 32 0x44f0034d0069e => split u505 (jn (cg p1.2.1) (jn (sg e506) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e504 : Safe u504 := ck fun p1 : B u504 = some v504 ∧ fg v504 0 1 1 0 ∧ fg v504 2 8 67 0x241216489162c0044f0034d0069e0389162a06 => split u504 (jn (cg p1.2.1) (jn (sg e505) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e503 : Safe u503 := ck fun p1 : B u503 = some v503 ∧ fg v503 1 6 21 53601293325350 => split u503 (jn (sg e504) (cg p1.2)) p1.1
private def u507 := child u477 95231 10
private def v507 := cv u507 [8388561,33554387,6905799,27371585,18702279,37404616,16775109,12581315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e507 : Safe u507 := ck fun p1 : B u507 = some v507 ∧ fg v507 0 2 40 0x1200d341209242c0353015 => ck fun p2 : fg v507 2 6 67 0x1806007122cb240e1c9240e01224924481c92cb3c02c34b3cd => split u507 (jn (cg p1.2) (cg p2)) p1.1
private def u508 := child u477 73727 13
private def v508 := cv u508 [8388561,33554387,16252877,27371585,16775109]
private def u509 := child u508 131071 17
private def v509 := cv u509 [33554387,16252877,27371585,16775109,67100615]
private def u510 := child u509 253951 13
private def v510 := cv u510 [33554387,27371585,16775109,67100615,32505665]
private def u511 := child u510 262111 5
private def v511 := cv u511 [33554387,27371585,32505665,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e511 : Safe u511 := ck fun p1 : B u511 = some v511 ∧ fg v511 0 3 95 0xe147048340f2c4892c00a09346831e342c31206018282424f1e018b063c88f0d3c389 => ck fun p2 : fg v511 3 1 42 0x3921a1c3890a0340f078e49a342c9 => split u511 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e510 : Safe u510 := ck fun p1 : B u510 = some v510 ∧ fg v510 0 2 41 0xe02890b0d244962c30d0d3490b09 ∧ fg v510 3 2 9 91282 => split u510 (jn (cg p1.2.1) (jn (sg e511) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e509 : Safe u509 := ck fun p1 : B u509 = some v509 ∧ fg v509 0 1 1 0 ∧ fg v509 2 3 18 8004824098554774 => split u509 (jn (cg p1.2.1) (jn (sg e510) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e508 : Safe u508 := ck fun p1 : B u508 = some v508 ∧ fg v508 1 4 15 23635106330 => split u508 (jn (sg e509) (cg p1.2)) p1.1
private def u512 := child u477 36527 4
private def v512 := cv u512 [33554387,16252877,50331602,55246794,13380035,16775109,67100615,12581315,56105411]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e512 : Safe u512 := ck fun p1 : B u512 = some v512 ∧ fg v512 0 4 93 0xe032492448e091600cb2c2c90a3892431c0e19e9838a0e49202c681204858d2c381c48b2d3 => ck fun p2 : fg v512 4 5 44 0x120914090e1c501a48606873c38d4c1c9 => split u512 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e477 : Safe u477 := ck fun p1 : B u477 = some v477 ∧ fg v477 0 1 68 0x9930180c8001a030307860c320c0ca1 ∧ fg v477 2 1 1 3 ∧ fg v477 7 1 1 0 ∧ fg v477 9 4 4 0 ∧ fg v477 14 4 21 0x90389162c596 => split u477 (jn (cg p1.2.1) (jn (sg e478) (jn (cg p1.2.2.1) (jn (sg e487) (jn (sg e488) (jn (sg e503) (jn (sg e507) (jn (cg p1.2.2.2.1) (jn (sg e508) (jn (cg p1.2.2.2.2.1) (jn (sg e512) (cg p1.2.2.2.2.2)))))))))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e476 : Safe u476 := ck fun p1 : B u476 = some v476 ∧ fg v476 1 9 20 848306479156 => split u476 (jn (sg e477) (cg p1.2)) p1.1
private def u513 := child u118 1523 2
private def v513 := cv u513 [524237,253895,393163,215746,863172,761799,285636,389826,584769]
private def u514 := child u513 3967 7
private def v514 := cv u514 [524237,393163,863172,1294787,389826,584769,507713,1523265]
private def u515 := child u514 6143 11
private def v515 := cv u515 [524237,863172,584769,507713,1523265,1572546]
private def u516 := child u515 7933 1
private def v516 := cv u516 [524237,863172,584769,2339267,1572546,2358849]
private def u517 := child u516 8191 13
private def v517 := cv u517 [863172,3452870,584769,2339267,1572546,2358849,4061635,1048385]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e517 : Safe u517 := ck fun p1 : B u517 = some v517 => ck fun p2 : fg v517 0 7 96 0xf0062c580165812164839200d1c58124966868d0c69a1893412004858d2c58d => ck fun p3 : fg v517 7 1 61 0x2400b3401c712596004892c5960d340b121288613 => split u517 (jn (cg p2) (cg p3)) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e516 : Safe u516 := ck fun p1 : B u516 = some v516 ∧ fg v516 1 5 5 0 => split u516 (jn (sg e517) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e515 : Safe u515 := ck fun p1 : B u515 = some v515 ∧ fg v515 0 3 18 38780559573 ∧ fg v515 4 2 2 0 => split u515 (jn (cg p1.2.1) (jn (sg e516) (cg p1.2.2))) p1.1
private def u518 := child u514 6091 2
private def v518 := cv u518 [524237,393163,863172,1294787,507713,1523265]
private def u519 := child u518 6143 11
private def v519 := cv u519 [524237,863172,3452870,507713,1523265,1572546,2358849]
private def u520 := child u519 8191 13
private def v520 := cv u520 [8388561,863172,3452870,6905799,8124357,1523265,4677826,1572546,2358849,1048385]
private def u521 := child u520 23801 1
private def v521 := cv u521 [8388561,12474309,1572546,6092994]
private def u522 := child u521 24571 2
private def v522 := cv u522 [8388561,12474309,16775109,6092994]
private def u523 := child u522 95203 2
private def v523 := cv u523 [8388561,33554387,12474309,16775109]
private def u524 := child u523 131071 17
private def v524 := cv u524 [33554387,12474309,16775109,67100615,50321349,48743875]
private def u525 := child u524 194911 5
private def v525 := cv u525 [33554387,16775109,67100615,50321349,48743875]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e525 : Safe u525 := ck fun p1 : B u525 = some v525 ∧ fg v525 0 1 93 0x124851c2c062cd2c0e014714b051c1c72451cd06483921cf079a24b2448b3401c49248916582cf => ck fun p2 : fg v525 1 4 23 0x9120483870e242cf => split u525 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e524 : Safe u524 := ck fun p1 : B u524 = some v524 ∧ fg v524 0 1 1 3 ∧ fg v524 2 4 43 0x580b0d1a0b0b34b004962cd => split u524 (jn (cg p1.2.1) (jn (sg e525) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e523 : Safe u523 := ck fun p1 : B u523 = some v523 ∧ fg v523 1 3 17 206252150042 => split u523 (jn (sg e524) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e522 : Safe u522 := ck fun p1 : B u522 = some v522 ∧ fg v522 0 3 9 50571 => split u522 (jn (cg p1.2) (sg e523)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e521 : Safe u521 := ck fun p1 : B u521 = some v521 ∧ fg v521 0 2 2 0 ∧ fg v521 3 1 1 0 => split u521 (jn (cg p1.2.1) (jn (sg e522) (cg p1.2.2))) p1.1
private def u526 := child u520 16381 1
private def v526 := cv u526 [8388561,3452870,6905799,8124357,1523265,12474309,4677826,18711492,1572546,2358849]
private def u527 := child u526 24571 2
private def v527 := cv u527 [8388561,33554387,50331602,6905799,55246794,8124357,12474309,18711492,25161155,50321349]
private def u528 := child u527 131071 17
private def v528 := cv u528 [33554387,50331602,55246794,129990601,438162114,50321349,301928390,268433349]
private def u529 := child u528 524287 19
private def v529 := cv u529 [129990601,1559887819,798359499,438162114,1197539274,301928390,603856839,268433349,1073739717,201326145]
private def u530 := child u529 2031103 9
private def v530 := cv u530 [798359499,1197539274,2147090379,603856839,9661710283,4294934473,1073739717,1039924675]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e530 : Safe u530 := ck fun p1 : B u530 = some v530 => ck fun p2 : fg v530 0 4 96 0x4862c2cb090b071c9034004870120702cf03600681c1428e583c840e5cf => ck fun p3 : fg v530 4 3 52 0x68281c098441c9072c381c59a092434744 => ck fun p4 : fg v530 7 1 54 0x702c381a0b82c00122e0f071c5241cb251 => split u530 (jn (cg p2) (jn (cg p3) (cg p4))) p1
private def u531 := child u529 4194271 5
private def v531 := cv u531 [1559887819,798359499,438162114,1197539274,2147090379,301928390,603856839,1073739717,2147466691]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e531 : Safe u531 := ck fun p1 : B u531 = some v531 ∧ fg v531 0 6 88 0x1451c9071228a38383065961c4962c1c492245871cb3c012049634048e05925866888161a => ck fun p2 : fg v531 6 3 18 55910146765 => split u531 (jn (cg p1.2) (cg p2)) p1.1
private def u532 := child u529 3145721 1
private def v532 := cv u532 [798359499,438162114,2147090379,268433349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e532 : Safe u532 := ck fun p1 : B u532 = some v532 ∧ fg v532 0 3 5 9 => ck fun p2 : fg v532 3 1 96 0x12038a38e48384851c48612161c28a58d3c702c12120e1c582c1923d12c39a0c1c4925834163c2cd => split u532 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e529 : Safe u529 := ck fun p1 : B u529 = some v529 ∧ fg v529 1 6 22 3024892212246 ∧ fg v529 8 1 1 0 => split u529 (jn (sg e530) (jn (cg p1.2.1) (jn (sg e531) (jn (cg p1.2.2) (sg e532))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e528 : Safe u528 := ck fun p1 : B u528 = some v528 ∧ fg v528 1 4 23 96866008286029 => ck fun p2 : fg v528 5 3 81 0x12000d0351071e07120e4851c4871e1c4858071c1c724682c3c78b34f => split u528 (jn (sg e529) (jn (cg p1.2) (cg p2))) p1.1
private def u533 := child u527 126943 5
private def v533 := cv u533 [33554387,50331602,55246794,438162114,50321349,301928390]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e533 : Safe u533 := ck fun p1 : B u533 = some v533 => ck fun p2 : fg v533 0 2 96 0x4812582c242c1c48387122cd147147120e1c38b3c019600916586583061468658d22120912357 => ck fun p3 : fg v533 2 4 6 36 => split u533 (jn (cg p2) (cg p3)) p1
private def u534 := child u527 194911 5
private def v534 := cv u534 [33554387,50331602,55246794,129990601,25161155,50321349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e534 : Safe u534 := ck fun p1 : B u534 = some v534 ∧ fg v534 0 5 95 0xe038a296596002cb00b0c2c1e487002c9161a0c3cb038a1238d2cf0901648b058e253 => ck fun p2 : fg v534 5 1 4 11 => split u534 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e527 : Safe u527 := ck fun p1 : B u527 = some v527 ∧ fg v527 1 4 22 1517757143567 ∧ fg v527 7 3 11 1180363 => split u527 (jn (sg e528) (jn (cg p1.2.1) (jn (sg e533) (jn (sg e534) (cg p1.2.2))))) p1.1
private def u535 := child u526 36857 1
private def v535 := cv u535 [8388561,33554387,8124357,12474309,37741508]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e535 : Safe u535 := ck fun p1 : B u535 = some v535 ∧ fg v535 0 2 7 1163 => ck fun p2 : fg v535 2 3 94 0x90049624384892c1248240a3921cb0b090d241c73478063c6890160d0f12582492cd => split u535 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e526 : Safe u526 := ck fun p1 : B u526 = some v526 ∧ fg v526 0 8 41 0x602471248024d0b0d3405961860b => split u526 (jn (cg p1.2) (jn (sg e527) (sg e535))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e520 : Safe u520 := ck fun p1 : B u520 = some v520 ∧ fg v520 0 5 9 794 ∧ fg v520 6 3 10 38 => split u520 (jn (cg p1.2.1) (jn (sg e521) (jn (cg p1.2.2) (sg e526)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e519 : Safe u519 := ck fun p1 : B u519 = some v519 ∧ fg v519 1 6 34 0x34064c01224b0b4c => split u519 (jn (sg e520) (cg p1.2)) p1.1
private def u536 := child u518 7933 1
private def v536 := cv u536 [524237,863172,1294787]
private def u537 := child u536 8191 13
private def v537 := cv u537 [863172,3452870,4718541,1294787,4677826,4061635,1048385]
private def u538 := child u537 13487 4
private def v538 := cv u538 [8388561,4677826,4061635,1048385]
private def u539 := child u538 16381 1
private def v539 := cv u539 [8388561,33554387,50331602,12474309,18711492,64987079,12185027,48740293,25161155]
private def u540 := child u539 131071 17
private def v540 := cv u540 [33554387,50331602,12474309,18711492,64987079,12185027,48740293,25161155]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e540 : Safe u540 := ck fun p1 : B u540 = some v540 ∧ fg v540 0 5 74 0xa00c3069a682c28a1239228e58b24090034340038a486868d0d353 => ck fun p2 : fg v540 5 3 62 0xc2458182839a1c7072c79a6814340091269e04964858b => split u540 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e539 : Safe u539 := ck fun p1 : B u539 = some v539 ∧ fg v539 1 8 25 0x912489000d3c => split u539 (jn (sg e540) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e538 : Safe u538 := ck fun p1 : B u538 = some v538 ∧ fg v538 0 3 7 52 => split u538 (jn (cg p1.2) (sg e539)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e537 : Safe u537 := ck fun p1 : B u537 = some v537 ∧ fg v537 1 6 42 0x181e0062c92c1a1a0160f260 => split u537 (jn (sg e538) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e536 : Safe u536 := ck fun p1 : B u536 = some v536 ∧ fg v536 1 2 2 0 => split u536 (jn (sg e537) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e518 : Safe u518 := ck fun p1 : B u518 = some v518 ∧ fg v518 0 1 15 251732559 ∧ fg v518 2 2 2 0 ∧ fg v518 5 1 1 0 => split u518 (jn (cg p1.2.1) (jn (sg e519) (jn (cg p1.2.2.1) (jn (sg e536) (cg p1.2.2.2))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e514 : Safe u514 := ck fun p1 : B u514 = some v514 ∧ fg v514 0 1 9 2831 ∧ fg v514 2 2 2 0 ∧ fg v514 5 3 26 0xd04819a091279a => split u514 (jn (cg p1.2.1) (jn (sg e515) (jn (cg p1.2.2.1) (jn (sg e518) (cg p1.2.2.2))))) p1.1
private def u541 := child u513 3371 2
private def v541 := cv u541 [524237,253895,393163,761799,389826,584769]
private def u542 := child u541 3967 7
private def v542 := cv u542 [524237,393163,389826,584769,2339267,507713,1523265]
private def u543 := child u542 7933 1
private def v543 := cv u543 [524237,584769,2339267,4061635]
private def u544 := child u543 8191 13
private def v544 := cv u544 [8388561,33554387,50331602,10355652,4061635,12185027,48740293,16775109,12581315]
private def u545 := child u544 131071 17
private def v545 := cv u545 [33554387,50331602,10355652,64987079,12185027,48740293,16775109,67100615,12581315]
private def u546 := child u545 262111 5
private def v546 := cv u546 [33554387,50331602,149716937,64987079,48740293,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e546 : Safe u546 := ck fun p1 : B u546 = some v546 ∧ fg v546 0 5 73 0x2401a058912001e0f0251088162400b0d078d2d3 => ck fun p2 : fg v546 5 1 37 0xb005868b241624068451 => split u546 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e545 : Safe u545 := ck fun p1 : B u545 = some v545 ∧ fg v545 0 6 76 0xb120161a2cb2c003922c596048b16683812340e02c68d11 => ck fun p2 : fg v545 7 2 56 0x481268582c5801cb06850f0161a0f1e696 => split u545 (jn (cg p1.2) (jn (sg e546) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e544 : Safe u544 := ck fun p1 : B u544 = some v544 ∧ fg v544 1 8 43 0x1a681e062c071e0249242c34 => split u544 (jn (sg e545) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e543 : Safe u543 := ck fun p1 : B u543 = some v543 ∧ fg v543 1 3 17 22476105524875 => split u543 (jn (sg e544) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e542 : Safe u542 := ck fun p1 : B u542 = some v542 ∧ fg v542 0 5 49 0x24380f00c01c147244892c58d0d2c30b34d ∧ fg v542 6 1 1 0 => split u542 (jn (cg p1.2.1) (jn (sg e543) (cg p1.2.2))) p1.1
private def u547 := child u541 6091 2
private def v547 := cv u547 [524237,393163,761799]
private def u548 := child u547 6143 11
private def v548 := cv u548 [524237,1572546]
private def u549 := child u548 8191 13
private def v549 := cv u549 [8388561,4063179,12474309,1572546,1048385]
private def u550 := child u549 24571 2
private def v550 := cv u550 [8388561,33554387,4063179,16252877,12474309,16775109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e550 : Safe u550 := ck fun p1 : B u550 = some v550 ∧ fg v550 0 2 78 0xb0124858002c7122c34b2402872439659601c7165961a3c780c78f => ck fun p2 : fg v550 2 4 75 0x160242c0e2470712396039248b3402c90392241c7072c0e1492c58f351 => split u550 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e549 : Safe u549 := ck fun p1 : B u549 = some v549 ∧ fg v549 0 3 3 0 ∧ fg v549 4 1 38 0x2c7058005834f08961c2cf => split u549 (jn (cg p1.2.1) (jn (sg e550) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e548 : Safe u548 := ck fun p1 : B u548 = some v548 ∧ fg v548 1 1 1 0 => split u548 (jn (sg e549) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e547 : Safe u547 := ck fun p1 : B u547 = some v547 ∧ fg v547 0 1 5 1161 ∧ fg v547 2 1 1 0 => split u547 (jn (cg p1.2.1) (jn (sg e548) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e541 : Safe u541 := ck fun p1 : B u541 = some v541 ∧ fg v541 0 1 4 11 ∧ fg v541 2 2 6 25161 ∧ fg v541 5 1 1 0 => split u541 (jn (cg p1.2.1) (jn (sg e542) (jn (cg p1.2.2.1) (jn (sg e547) (cg p1.2.2.2))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e513 : Safe u513 := ck fun p1 : B u513 = some v513 ∧ fg v513 0 1 1 3 ∧ fg v513 2 1 10 973 ∧ fg v513 4 5 24 0xc0644d034f0c => split u513 (jn (cg p1.2.1) (jn (sg e514) (jn (cg p1.2.2.1) (jn (sg e541) (cg p1.2.2.2))))) p1.1
private def u551 := child u118 743 3
private def v551 := cv u551 [524237,863172,3452870,6905799,3121095,4718541,1294787,1170372,760772,4564933]
private def u552 := child u551 8191 13
private def v552 := cv u552 [33554387,36543428,50331602,55246794,49938379,54815171,219260869,299630540,292159435,320690627,438239178,240517953,108703809,67100615,37744067]
private def u553 := child u552 524287 19
private def v553 := cv u553 [219260869,1207959509,662962124,299630540,292159435,320690627,2319015879,438239178,240517953,1767683266,1597834691,2336990529,1073739717,201326145,2415914435]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e553 : Safe u553 := ck fun p1 : B u553 = some v553 => ck fun p2 : fg v553 0 15 96 0x28e0e0e3921c7121c1c3ae00a81452451c0b0b01e143829e0c260883920e481c1e2858b => split u553 (cg p2) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e552 : Safe u552 := ck fun p1 : B u552 = some v552 ∧ fg v552 1 14 86 0x500480b5451c032005120e1a1c3834580680c0c49a34d1414f07838b => split u552 (jn (sg e553) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e551 : Safe u551 := ck fun p1 : B u551 = some v551 ∧ fg v551 1 7 12 98319 => ck fun p2 : fg v551 8 2 91 0x164803014907070487345a2687071201658453003cd002c1889e03d7 => split u551 (jn (sg e552) (jn (cg p1.2) (cg p2))) p1.1
private def u554 := child u118 1487 4
private def v554 := cv u554 [524237,393163,215746,863172,97474]
private def u555 := child u554 1523 2
private def v555 := cv u555 [524237,863172,3452870,584769,2339267]
private def u556 := child u555 8191 13
private def v556 := cv u556 [8388561,33554387,3452870,6905799,16775109,12581315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e556 : Safe u556 := ck fun p1 : B u556 = some v556 ∧ fg v556 0 3 63 0x242c582448e0034061a0b0b44d01c0e24f340351 => ck fun p2 : fg v556 3 3 56 0x680a4890c5920e122491a061c70e2c12586071cb1a34f => split u556 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e555 : Safe u555 := ck fun p1 : B u555 = some v555 ∧ fg v555 1 4 7 50980 => split u555 (jn (sg e556) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e554 : Safe u554 := ck fun p1 : B u554 = some v554 ∧ fg v554 0 4 16 1679936922637 => split u554 (jn (cg p1.2) (sg e555)) p1.1
private def u557 := child u118 1151 7
private def v557 := cv u557 [524237,253895,503873,393163,215746,863172,761799,294594]
private def u558 := child u557 3967 7
private def v558 := cv u558 [524237,393163,863172,294594,507713,1523265]
private def u559 := child u558 6143 11
private def v559 := cv u559 [524237,507713,1572546]
private def u560 := child u559 8191 13
private def v560 := cv u560 [8388561,8124357,1572546,1048385]
private def u561 := child u560 24571 2
private def v561 := cv u561 [8388561,33554387,36543428,37421250,8124357,16775109]
private def u562 := child u561 126943 5
private def v562 := cv u562 [8388561,33554387,36543428,37421250,16775109,50321349]
private def u563 := child u562 131071 17
private def v563 := cv u563 [33554387,36543428,75431882,37421250,16775109,67100615,50321349]
private def u564 := child u563 262111 5
private def v564 := cv u564 [33554387,36543428,75431882,37421250,50321349,268433349,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e564 : Safe u564 := ck fun p1 : B u564 = some v564 ∧ fg v564 0 4 93 0x1c90092c5848048162c90b090724f3402c581c714524b161202450334b0b05891a2d3 => ck fun p2 : fg v564 4 3 93 0x7121472448483891624381e0709038e787044090d07048514724b071c24d221cb22981c9 => split u564 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e563 : Safe u563 := ck fun p1 : B u563 = some v563 ∧ fg v563 0 4 77 0x24024b0d1a058b004890b16582cd018122409340b346863d1 ∧ fg v563 5 2 2 0 => split u563 (jn (cg p1.2.1) (jn (sg e564) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e562 : Safe u562 := ck fun p1 : B u562 = some v562 ∧ fg v562 1 5 21 15974536 => split u562 (jn (sg e563) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e561 : Safe u561 := ck fun p1 : B u561 = some v561 ∧ fg v561 0 4 27 207315018257 ∧ fg v561 5 1 1 3 => split u561 (jn (cg p1.2.1) (jn (sg e562) (cg p1.2.2))) p1.1
private def u565 := child u560 16381 1
private def v565 := cv u565 [33554387,36543428,75431882,37421250,129990601,100646856,199721154]
private def u566 := child u565 524287 19
private def v566 := cv u566 [75431882,129990601,1031800773,100646856,199721154,67108673,1073739717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e566 : Safe u566 := ck fun p1 : B u566 = some v566 ∧ fg v566 0 5 49 0x70340712163402927803890514934093d1 => ck fun p2 : fg v566 5 2 54 0xe03a201c1cb0c29e07241c1c71c90e687245073c1d9 => split u566 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e565 : Safe u565 := ck fun p1 : B u565 = some v565 ∧ fg v565 1 6 34 0xe0e2470e4851c3960a1c92c7123824b => split u565 (jn (sg e566) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e560 : Safe u560 := ck fun p1 : B u560 = some v560 ∧ fg v560 0 2 2 0 => split u560 (jn (cg p1.2) (jn (sg e561) (sg e565))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e559 : Safe u559 := ck fun p1 : B u559 = some v559 ∧ fg v559 1 2 41 0xe28e28e1448704849a780008a278b => split u559 (jn (sg e560) (cg p1.2)) p1.1
private def u567 := child u558 4603 2
private def v567 := cv u567 [524237,863172,3452870,3121095,507713,1523265,1767489]
private def u568 := child u567 8191 13
private def v568 := cv u568 [8388561,33554387,36543428,50331602,6905799,55246794,12484553,49938379,54815171,8124357,28280773,16775109,67100615,12581315]
private def u569 := child u568 131071 17
private def v569 := cv u569 [33554387,36543428,50331602,55246794,49938379,54815171,219260869,129990601,193462593,452493257,67100615,268433349]
private def u570 := child u569 524287 19
private def v570 := cv u570 [3196059601,3508174793,7016349642,33277607889,6848882629,5297942470,42052418754,3619946444,7239892941,3973456836,28733325256,4294934473,25769607114,37715109570]
private def u571 := child u570 67108351 9
private def v571 := cv u571 [56572772308,51136954325,7016349642,56130797517,33277607889,6848882629,54363006273,42052418754,7239892941,28733325256,103066632144,37715109570,51539509193,51136856770,34359475651,51539213506]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e571 : Safe u571 := ck fun p1 : B u571 = some v571 ∧ fg v571 0 8 85 0x7072490b00b006c0580d8240a29a1c240e39a68241c487121c59a3c => ck fun p2 : fg v571 8 8 68 0x2401b01601624b0e051c38734d049207090a38a2452cd13 => split u571 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e570 : Safe u570 := ck fun p1 : B u570 = some v570 ∧ fg v570 0 11 51 0x4848120d2c0222838481a00b0693 ∧ fg v570 12 2 2 0 => split u570 (jn (cg p1.2.1) (jn (sg e571) (cg p1.2.2))) p1.1
private def u572 := child u569 1048447 7
private def v572 := cv u572 [219260869,129990601,1031800773,193462593,452493257,268433349,134201153,402603585]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e572 : Safe u572 := ck fun p1 : B u572 = some v572 ∧ fg v572 0 6 93 0x385812481212090314712580b340e2464009805438716014724640905ae => ck fun p2 : fg v572 6 2 54 0x90b2c028a38a39638a4920111b02424481d9 => split u572 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e569 : Safe u569 := ck fun p1 : B u569 = some v569 ∧ fg v569 1 9 68 0x1c2c02c72490e1216484890e0581c524d34241c2c1a580e38f ∧ fg v569 11 1 1 0 => split u569 (jn (sg e570) (jn (cg p1.2.1) (jn (sg e572) (cg p1.2.2)))) p1.1
private def u573 := child u568 262111 5
private def v573 := cv u573 [33554387,36543428,50331602,55246794,49938379,54815171,129990601,28280773,33550145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e573 : Safe u573 := ck fun p1 : B u573 = some v573 ∧ fg v573 0 8 72 0x1c90241c4960e59a0090162c038903922c51c48059609093d9 => ck fun p2 : fg v573 8 1 89 0x90e1c480e0703868910160904890e2c909019216681c487165808828f6d7 => split u573 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e568 : Safe u568 := ck fun p1 : B u568 = some v568 ∧ fg v568 1 8 74 0x487164838e1c1c58241c6960b1258b341c002c0b16034355 => ck fun p2 : fg v568 9 2 57 0x122c058b34b071c022028e320f0387147121d3 ∧ fg v568 12 2 20 0x38e48300e596696 => split u568 (jn (sg e569) (jn (cg p1.2) (jn (cg p2.1) (jn (sg e573) (cg p2.2))))) p1.1
private def u574 := child u567 7933 1
private def v574 := cv u574 [33554387,36543428,50331602,55246794,12484553,49938379,54815171,28280773,64987079,12185027,48740293]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e574 : Safe u574 := ck fun p1 : B u574 = some v574 ∧ fg v574 0 7 66 0x38382c1c51c068b048a0e4920e051c92cb1428e492090e0b07459 => ck fun p2 : fg v574 7 4 35 0x285071c70703920e04924962922cb2cb => split u574 (jn (cg p1.2) (cg p2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e567 : Safe u567 := ck fun p1 : B u567 = some v567 ∧ fg v567 1 3 3 3 ∧ fg v567 5 2 2 0 => split u567 (jn (sg e568) (jn (cg p1.2.1) (jn (sg e574) (cg p1.2.2)))) p1.1
private def u575 := child u558 7933 1
private def v575 := cv u575 [524237,863172,3452870,3121095]
private def u576 := child u575 8191 13
private def v576 := cv u576 [8388561,863172,3452870,6905799,3121095,4061635,1048385]
private def u577 := child u576 13487 4
private def v577 := cv u577 [8388561,33554387,4061635,16775109]
private def u578 := child u577 63463 3
private def v578 := cv u578 [8388561,33554387,75431882,37421250,16775109,67100615]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e578 : Safe u578 := ck fun p1 : B u578 = some v578 => ck fun p2 : fg v578 0 3 96 0x301c90b340e1472cb0242c50e1a343839204870b0d049200f3450e1e3c0724242cd3d1 => ck fun p3 : fg v578 3 3 21 7072902971917722 => split u578 (jn (cg p2) (cg p3)) p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e577 : Safe u577 := ck fun p1 : B u577 = some v577 ∧ fg v577 0 2 5 779 ∧ fg v577 3 1 1 0 => split u577 (jn (cg p1.2.1) (jn (sg e578) (cg p1.2.2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e576 : Safe u576 := ck fun p1 : B u576 = some v576 ∧ fg v576 0 1 1 0 => ck fun p2 : fg v576 2 5 96 0xe482448d2c0c1a79a000caa038e04925960596181859601a681aa848 => split u576 (jn (cg p1.2) (jn (sg e577) (cg p2))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e575 : Safe u575 := ck fun p1 : B u575 = some v575 ∧ fg v575 1 3 3 0 => split u575 (jn (sg e576) (cg p1.2)) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e558 : Safe u558 := ck fun p1 : B u558 = some v558 ∧ fg v558 0 1 9 360655 ∧ fg v558 2 1 1 0 ∧ fg v558 5 1 1 0 => split u558 (jn (cg p1.2.1) (jn (sg e559) (jn (cg p1.2.2.1) (jn (sg e567) (jn (sg e575) (cg p1.2.2.2)))))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e557 : Safe u557 := ck fun p1 : B u557 = some v557 ∧ fg v557 0 1 4 11 ∧ fg v557 2 5 31 0x4848e121c49a064861658249 => ck fun p2 : fg v557 7 1 95 0x48032c1a581472cb012582cd00c596091e0f3404861100944b00f0607124d3 => split u557 (jn (cg p1.2.1) (jn (sg e558) (jn (cg p1.2.2) (cg p2)))) p1.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev e118 : Safe u118 := ck fun p1 : B u118 = some v118 ∧ fg v118 0 1 1 0 ∧ fg v118 3 4 23 0xc48b220058f ∧ fg v118 12 5 32 0xa164824241921c585869e => split u118 (jn (cg p1.2.1) (jn (sg e119) (jn (sg e421) (jn (cg p1.2.2.1) (jn (sg e476) (jn (sg e513) (jn (sg e551) (jn (sg e554) (jn (sg e557) (cg p1.2.2.2)))))))))) p1.1
theorem with281_initial_absent : ¬ Counterexample u118 := e118
end FleetCertificate.ForestChunks

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  apply FleetInitialSupport.solution_of_root_exclusions
  · change ¬ FleetCertificate.Counterexample FleetCertificate.no383Initial
    exact FleetCertificate.ForestChunks.no383_initial_absent
  · change ¬ FleetCertificate.Counterexample FleetCertificate.with281Initial
    exact FleetCertificate.ForestChunks.with281_initial_absent
