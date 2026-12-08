import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-!
# The forced least prime for the Erdős 1052 balance

This proves H1 of @RobVanProd’s reduction `95188`. The successor forest,
reserved-prime bounds and kernel-checked search semantics are from W20's
canonical force383 proof for the sibling H2. A table proposes divisors, checked
by W20's proper-factor predicate. The two initial states, their terminal
certificates, and the deduction of H1 are specific to the present proof.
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


end FleetInitialSupport

end

namespace Force127Oracle

private def seedAt (i : ℕ) : ℕ :=
  let blockIndex := i / 32
  let word : ℕ := (if blockIndex < 16 then (if blockIndex < 8 then (if blockIndex < 4 then (if blockIndex < 2 then (if blockIndex < 1 then 0x1000c30050820c00020000010041803040c4042005000000 else 0x11c40890421041010800420800820460000c9100001000) else (if blockIndex < 3 then 0xc00810800000c30850c400a1c01c40830010820c4002200 else 0x1040c30811400c1000001002180104102101082084081006)) else (if blockIndex < 6 then (if blockIndex < 5 then 0x8000900304114c2490010410802c3007007000006000002 else 0x14f048183000140000041140005080085082202041000082) else (if blockIndex < 7 then 0x1410010000001400921c10020400c21020042801840c2 else 0x1020100030800100c00c20020c00030010811030c02811c0))) else (if blockIndex < 12 then (if blockIndex < 10 then (if blockIndex < 9 then 0x1030040402c01030040000831800c6000300085000002180 else 0x700008208308314608a1000090800800c30033c9000080) else (if blockIndex < 11 then 0x1020811c21830800c00000010c00020c10040420010c2100 else 0x831400c70041060c11c00c50433050840420c0004045243)) else (if blockIndex < 14 then (if blockIndex < 13 then 0x18018500000110c0060800020800041c01400821060820c3 else 0x1441060800c214f0400c024218604804510600028c242) else (if blockIndex < 15 then 0x10c20d11851010d30000030020000470071440001010c0 else 0x204000100030418d581143009004201345009104000006)))) else (if blockIndex < 24 then (if blockIndex < 20 then (if blockIndex < 18 then (if blockIndex < 17 then 0x18010000b28b00120628314000e100003006040003002042 else 0x2801001cd1000010800000840cc08010100a100000190182) else (if blockIndex < 19 then 0x805061001000020c00c0003081040083001004159180424 else 0x3011400800045400010020010c009c00300b10a111244141)) else (if blockIndex < 22 then (if blockIndex < 21 then 0xc65430c50401450c200008000208108200424c080 else 0x10040010e2c0003080001140205090040200080005000083) else (if blockIndex < 23 then 0x2802802440062822c00490000840040400c2141040081145 else 0x8320d1001810012820021081ca1801c01091840c1040080))) else (if blockIndex < 28 then (if blockIndex < 26 then (if blockIndex < 25 then 0x2c01081801c11c21800001001020030003c02000841000c0 else 0x1200d0c50c00850c30820000880002452cb0070942991c7) else (if blockIndex < 27 then 0x1051020c00030cf1c84490871060020022803802c028000e else 0x141010032092480c62c42420002032c22852800c77c4181)) else (if blockIndex < 30 then (if blockIndex < 29 then 0x98218310e18a0011c40902400121001c3145000300002005 else 0x1020191806d51c108a0040881c8005040108002083002205) else (if blockIndex < 31 then 0xa1c640208300410004a00d24020014604000a089085080 else (if blockIndex < 32 then 0x10204034800200b4821000010c0008006146003400001306 else 0x51800000041830c064411000f0061c5082))))))
  (word >>> (6 * (i % 32))) % 64

private def indexAt (i : ℕ) : ℕ :=
  let blockIndex := i / 32
  let word : ℕ := (if blockIndex < 74 then (if blockIndex < 37 then (if blockIndex < 18 then (if blockIndex < 9 then (if blockIndex < 4 then (if blockIndex < 2 then (if blockIndex < 1 then 0x480001400000a90000000402018270400000092000000dc0009c8603c00000b3000d8000004e00e else 0x55828060040000501803b62dc4e40007b0e0000426800aa8000000b188093e000008150004fb1001) else (if blockIndex < 3 then 0x1b0441c9d800002e5abc00000000240000c00148050040000c0200000004000000019c0003c00 else 0x8081140000000000010740500000000010140a07c01090010b800000000000000002004000c80b)) else (if blockIndex < 6 then (if blockIndex < 5 then 0xcd0000000004e0080000007000026f800a483302833b0803028001d0000001704c08000005c004 else 0x1401b549e0001100000001230b000000ef0200000005284004503100000000070b8010055100cd4) else (if blockIndex < 7 then 0x1d53e2000003c0128800b8a1a000030000000001004350040603291000070000005c080040001ced else (if blockIndex < 8 then 0x1d8700040006860004705800018030004717c01000000042b000011f40b0140400000000026e82a else 0x33002002b300111a780200c0003aa908400018020041207c03c340500400150004114b00c057e029)))) else (if blockIndex < 13 then (if blockIndex < 11 then (if blockIndex < 10 then 0xac00000350c4000040e0000800055014000000400400058ec01c410007f01402054060640100423 else 0x4400004014bc0058004000000010d01000034300002804c050100007c08000013a0080043b00135) else (if blockIndex < 12 then 0x2948d16c0001c4d05c000d00c0580101841008240000f0dc000500b00c00000000000007800002ab else 0x10000080000100c0000c0e034000000004c0001003018010a00f09007c5c00000000380a0ec06)) else (if blockIndex < 15 then (if blockIndex < 14 then 0xc9d55eceb540000080f42d290000000400000093561b0001001000048db8d8000011b0001b00003 else 0x4070540000cea0781200410280940500000c01011120a800000000008501c0067c020040500012) else (if blockIndex < 16 then 0x264000b5730101e000060000300c010401c0023900000004000000000183168190000008c04ad400 else (if blockIndex < 17 then 0x40000c1003800004ad0085702400000121e40a09955000741c8000000000000004f20000039400 else 0x8400b200f000000380008c42001083600100c000cc000600012d34041400b4010a4000888f00400))))) else (if blockIndex < 27 then (if blockIndex < 22 then (if blockIndex < 20 then (if blockIndex < 19 then 0x50c006540015c01000010040002c0000000004000102100003000f904007004013dc080009906800 else 0x3c0a000001040073806004020000900d44024001f2da4dc070382506e78000001ac4f0dc1b02c00) else (if blockIndex < 21 then 0x800200c0000c00470005bc00000c10100000c0004e710003b0300000012010120500100c0064400 else 0x1004002ac000a5598130008004800006095700303800000be4ec0020066009220000002002000c8)) else (if blockIndex < 24 then (if blockIndex < 23 then 0x6532ee0c4054100600158018001102a8c800b9c3f000010006c00000000006dc0201c0707028 else 0x2dfe0004140c01944030100a190070540100801004086d1a893c00000000200b00ae3108010700e) else (if blockIndex < 25 then 0xd00001405001420040030c000000202c03bcc0c4fc030ec0a068006280400000000500ac0000002 else (if blockIndex < 26 then 0x40e0180000adf020203ec75014007d9686741b0004c04e420140000c000428969c002ac0022425 else 0xa1c0d034007e801000010000000c01010010004c0000b0c03b000000061800006454000003500014)))) else (if blockIndex < 32 then (if blockIndex < 29 then (if blockIndex < 28 then 0x9014000005001c0001c0700000624130201000000000413480006c0000000000050e00f00000 else 0xaab409c190100a060cd0002002c440000d01403005fc018050001c0000200806040000000200400) else (if blockIndex < 30 then 0x202c0000000001b90d084002d60000002004000000003100040214000b307024030280902c05 else (if blockIndex < 31 then 0xc000000001001c702033801aec00bd43ba000031175000da00c0310400000042380300021004ba else 0x89f3046ed0004104800000600ac000001a0002e03400000c338cb40000245c060108d0100100d27))) else (if blockIndex < 34 then (if blockIndex < 33 then 0x144000000300000000030000a000270280db800e000040001a0b406ad81302018000000000100004 else 0xbe680000000000030018a80000000000000001100402000740799600c0600c00000008e0007b428) else (if blockIndex < 35 then 0x187000000aafc02800000bd000021040003403020000040295c240341506c0000db10040700413 else (if blockIndex < 36 then 0xa9300c180010e000030cd770004000004010000000300000000000200a000000026e1bc0967829 else 0xa3c00004000102a00800002ce000006c048000000025f0000f8900001000000cd98a1c02c0000888)))))) else (if blockIndex < 55 then (if blockIndex < 46 then (if blockIndex < 41 then (if blockIndex < 39 then (if blockIndex < 38 then 0x4000002c00000390c70000480d6a00305000139cc01084070c800010160040a010000040001800 else 0x578223641f001e8c44010000032400034003862200a28000ffc00020980000000078250c46401d05) else (if blockIndex < 40 then 0x400000000240102401a80000004a0a2e600c000380018a690440009c000001c00008 else 0x44000080200406001ca17aa300050000000040000000050a800000008096180000014086a83d800)) else (if blockIndex < 43 then (if blockIndex < 42 then 0x40bf01c00004020240064ab70003c00122000026140113809298109340f004030c8c81442e02800 else 0x10006f000507500300003002f210401000000040a00009000000000a00806000000100100248) else (if blockIndex < 44 then 0x80b00c0003000004040980b0023d0000007000008030000900c1e00003000000ac002ec068f9a4 else (if blockIndex < 45 then 0x50383601c01000020080102c110000101282be0640003e020002880074c0c0420e818000280d else 0x5d0000680111c9e01802030010740108d4700006008199b0029d00074800721f0604029a80000000)))) else (if blockIndex < 50 then (if blockIndex < 48 then (if blockIndex < 47 then 0xc0130080e0080c010000000a4240005c2d00000070070c00022c4a0002409898000010000000000 else 0xc200400000020000000000998000000421c0335c070000300aa205800048140009c016be0080a) else (if blockIndex < 49 then 0x1c5e0040d00cc0006a7004000f00000153011da08c00000030400000a020040001d986a40103c00 else 0x1001044010002600001015d6490010000007003014020a4070cae90162e00001014ee0000800000)) else (if blockIndex < 52 then (if blockIndex < 51 then 0x784b806800804b8002cc00000000000001d01002498110000100001120050200003187000000700d else 0x251f00c0002800008000bc0020000000c100e1202401003131b400000530003000c0600c0300407) else (if blockIndex < 53 then 0x11058220002302c5a4840001c496fc07010140014a000000000000c00028000017c0000000003 else (if blockIndex < 54 then 0x6640b0081a00000040000000002804a5c000400b0f8360401204c36320000080a0d28b0000100c55 else 0x964f4000a43e14000038015a8019500b000032d71b7c80b0003b15800001af4c06f))))) else (if blockIndex < 64 then (if blockIndex < 59 then (if blockIndex < 57 then (if blockIndex < 56 then 0x4031f800000000fc340080000000004030e400000480701f09b1000c035fc08010011947b00302 else 0x180798c0063c00000762bd640ca7f000001900d03c000004f04c00000000218800275000000367e) else (if blockIndex < 58 then 0x64000a7000020084100d320000100001008020000065c00ba800024070000500029 else 0x2402000162401f0000057c02000018ed5c64e340180001800000000500000009004a48dcc5)) else (if blockIndex < 61 then (if blockIndex < 60 then 0x1c140240b26800c641c00c00028000280200002ab800000000040010802760cf008020b81f0b58c else 0x968200080901004000011a00a00c000000026c070041d0000184caa419ac12c0000009004030000c) else (if blockIndex < 62 then 0x3400700000024050009f0012e109190fe9c00004770000b4000000001c027c41f00003054000b803 else (if blockIndex < 63 then 0x351e400000000044501000000880000100410118d10680504c07c60030000100000028020000e else 0x37006ac8020057a004010080296c000097a168071981f0081900c02000070097100009000010180f)))) else (if blockIndex < 69 then (if blockIndex < 66 then (if blockIndex < 65 then 0x8003d00000c0201c02018330041a01c6d015e443005000110000b0080001801026841300300400 else 0x208001b800204030410c00c0109800000300b800000932340015d1a00000000050001a0093f00004) else (if blockIndex < 67 then 0xbc431e000054000011300cb05b4030000a002150000700018004f00000f000001d0000900101400 else (if blockIndex < 68 then 0x1741543c00000010101c0ec04150025494f00c012902d900010480f00002062230001a0049c00001 else 0x180305000000b6000110180000000984001344d1c56c00004000077280b02800a90200000000400))) else (if blockIndex < 71 then (if blockIndex < 70 then 0x2dc0700001010000286a00c0001023004020000800c0055cd3001c90030600008008086ec3a02000 else 0x49dba000044670025eb50008fc000740000000008000003c0000005802000010080d000000c801) else (if blockIndex < 72 then 0x180b07c0001ed9004231dc040001a0200035c128f0020062b0100a06ca00a27241c00058000c818 else (if blockIndex < 73 then 0xa5800006b9160000000c0001101c00014000041b0240000401000a0bf80000004004030000010802 else 0x3a404018061f40100c009bc000540a001fd0bc3a00003844000043a148100004870a2700e41))))))) else (if blockIndex < 111 then (if blockIndex < 92 then (if blockIndex < 83 then (if blockIndex < 78 then (if blockIndex < 76 then (if blockIndex < 75 then 0x4000240400005000070000300002022770140e00c6c0001127c00001d0000000000000c0600c39 else 0x800000b5910f1000280080000ec930c0002c00274003592d008140100200004025d7001a502000) else (if blockIndex < 77 then 0x1c1f008024cc0000c00020010000005001020010000107818014000000e098180001f068390380c else 0x1b000000300900071002100100101074008460000003c0010e98bc400b3451024430000003802)) else (if blockIndex < 80 then (if blockIndex < 79 then 0x800100001080104d2c08c1f0040500c2c0000301c000001500924020070380047400b2c220521d else 0xc04c03028580001eaf000000013fc000000900e16008000d40b0024700026000561b80001002) else (if blockIndex < 81 then 0xcc0000008008000000000d5a23810008015200e0001f19038a34017780101006006200080000000 else (if blockIndex < 82 then 0xc07042cf0d80068c3f0000887c95014011f00e000145bc0402409028010158b000220022500000 else 0x2014010040222009594000001518800c28098c400001190000200000014045f41500408006c5)))) else (if blockIndex < 87 then (if blockIndex < 85 then (if blockIndex < 84 then 0x77c12000000b4064780914c0000c0d5c8ac048120000001400000000001010c94278076680000c00 else 0x5400000004ec330108f0000000c190141e00002000830004300301160030a00509000088000040e) else (if blockIndex < 86 then 0xc0000948a005a6000000580001c6e0000001c00008970080000c1e58c000004800000684010b808 else 0x4141f41a0009f000091a8120140c00003002d10140c00802194000080500407040030d40001805)) else (if blockIndex < 89 then (if blockIndex < 88 then 0x3300006000050016b0700e0181573d80000032044e01000000050000507000408000005303c03 else 0x6002000000004900c43000000000700a2900400028000041d000000085516c2a7fddd000000096e) else (if blockIndex < 90 then 0x80100800000111988b12c000002100f151040007c0037c000000000800001e900c08000f12b804 else (if blockIndex < 91 then 0x245104a0c00400008107e400174008d41e0000001424030190000402cde004000f1ec0fc0001402 else 0x4400000000000002c00b840000000010000002606c0c00807010000025301002000000000d00c04))))) else (if blockIndex < 101 then (if blockIndex < 96 then (if blockIndex < 94 then (if blockIndex < 93 then 0x401019744000002b00000000fd51af000000040080001000003020400740e1c002000f000003 else 0x1c81600004b5c0d0a8004da7c0262100000000000000c000010000001c00000002780107c0000000) else (if blockIndex < 95 then 0x200a0482421007be8d605c700600d000030000200017bf45300c018c00070402170e30140100808 else 0x35360002c000001764500000000004f4122a0588b40016001000000441c0900c11408000b300c05)) else (if blockIndex < 98 then (if blockIndex < 97 then 0x7a8063c00000c0111000001ad0340010800020000080700000054010341b01801035040180300401 else 0x5124430305eb01c1c0302a0000000007000a701003000060000600000000000841b0000a0e830) else (if blockIndex < 99 then 0x81e00064ca940022c0009c991e40400000078030000076e850040200004000e70000000403a553c else (if blockIndex < 100 then 0x402000000000100000538000602700000000004f4000655992c0000b16000f6000160440101c08 else 0x2f70840c0040a7180000001001f54300002c4c0000200005a98001242a0300008dcc01420)))) else (if blockIndex < 106 then (if blockIndex < 103 then (if blockIndex < 102 then 0x30000300000018080244f0011caf400000030c40000e2f0a61e0ec000100009d8db000a03430 else 0x183040700000000051197e0041000000000010100d0180c002ca1ec4c0ba33004000000114c01) else (if blockIndex < 104 then 0x3af912c1a0000201c17000004c42b00c020b400000000000000c04001bd4b423000000581d03401 else (if blockIndex < 105 then 0x7340000c000240032c490a40000d7800005001aa27c12002591c800000031800d0000103400c0c88 else 0x2dc000040000001008010083431800064010080f22c00a4000000000000002050000230780d72c00))) else (if blockIndex < 108 then (if blockIndex < 107 then 0x30040000200019366db258006f1e300214002eb0082c000fab05b51b80000001000080000000005 else 0x800000000030500504c1aa840c974310000400c000000f02c00002b800005000000056200190) else (if blockIndex < 109 then 0x174020000203c0b2000b09800000009f400002070001100073b48005a41b00001000060000700096 else (if blockIndex < 110 then 0x1c00019788000c40f17c02004030b400003095e40034c000010a000005d8005c007014210003a else 0x3e01c379ec0b00006000000453a0c400024040000100c00000010041800000898910d00100003)))))) else (if blockIndex < 129 then (if blockIndex < 120 then (if blockIndex < 115 then (if blockIndex < 113 then (if blockIndex < 112 then 0x1dc27328830012a00005070210485a00015104fc02dee0700700608224000000d9700a1240001804 else 0x1800000050101718801040010031a1e477b0c04000b30359b000021003d00000000000068a) else (if blockIndex < 114 then 0x8c00068260000259e990005c000003c0070002a03c0500000008039e652256b009c0000000 else 0x202c8a0c0000001f0001d0b12139009024ef00005834041ec000000b0140c940010000400062)) else (if blockIndex < 117 then (if blockIndex < 116 then 0x314500000002bf0000003c032980204f142a00029c000840305c00004162e4000cc1407edd00000 else 0x60610003d0080c000a700c000000000000054023d40000ceb2f000c3c140000b0b001000000080a) else (if blockIndex < 118 then 0x1c18000550001203c000000100456000102a4190000a01007651c40001f670020040030c2d else (if blockIndex < 119 then 0x10800000050001700c380480000816000000141e011c510800001e50200071d5d048ac000286b800 else 0x6ac6a86466004c202000010000440a28c040020b0001e000001e40383c02018181cc03)))) else (if blockIndex < 124 then (if blockIndex < 122 then (if blockIndex < 121 then 0xac0a000000000000008040040000802431000e20029b0008c26c06000000186c000021d001001b8 else 0x15064040000b00001010000000004000002670240a000a909c0400007002c60507a0000100000) else (if blockIndex < 123 then 0x7000000000a03c453bc0e03c0002004000120083800001000001001500400010000070c01a9d else 0xa51c300003000100000100000014000000001800041200000000c040640600037020000000004001)) else (if blockIndex < 126 then (if blockIndex < 125 then 0x1b00001010000016b00000000f9034000040d024060040d02c000000f19400460004000200670 else 0x1b305c1a00424044040002c0380000407a6800032ef00c0c000000700a0026b040010030b002c7) else (if blockIndex < 127 then 0xec13050000000a04803001610000000e4e0041713800008020000004e8e0000c000014a00704c93 else (if blockIndex < 128 then 0x100c0000c6103000000000000204c0992442000010000300a6d01417000030000500141 else 0xbc0007400011010000000013000010080d1681106c0000000008070a82208400000b10001d0c000))))) else (if blockIndex < 138 then (if blockIndex < 133 then (if blockIndex < 131 then (if blockIndex < 130 then 0x21bc1e02004000020001600400990060000000c010965802c0000003000f106003000000382f else 0x720000003800005ef012467d0070140f06c04004000040300000a200820c1e000001940318643) else (if blockIndex < 132 then 0x3740010405019a20000300c1402c00138027644c000000000000000014000000b6d8000146901000 else 0x30015b0182c02c01050000000d79c00954000044000402004031440600c010012504c0004401)) else (if blockIndex < 135 then (if blockIndex < 134 then 0x1000000001000331080406000000050595fb400017000000000014d0800400c0004c04002ba26000 else 0x1e00009000000040702c000004d0f6f418c060002900002002b10000600000000000503b) else (if blockIndex < 136 then 0x9e80000a4a070001700003c025602d0800803c0607c100002000000000640018e000590004400000 else (if blockIndex < 137 then 0xd00000c0802c0400402000ef0040000800000e6038000205228c19000000006945954700900022c else 0x3b00400050030f00304402174290000b0042900801018010740001c0100014)))) else (if blockIndex < 143 then (if blockIndex < 140 then (if blockIndex < 139 then 0xdcac05c0f7ec0b168d500000040001080007810a30060000345c0003c0204400000090051700000 else 0x40000002014fe0000a0540785c020acba0001d00c12004040040601d210608c0000750de609007) else (if blockIndex < 141 then 0x202e4000000600000002ff000000000a000500014b01c0200023000720000d0000c02c276c804 else (if blockIndex < 142 then 0x22808010b8002e400000000040000c1020a0001400001008020380160800c1026280000000100000 else 0x281000000000405001006de05000a0cf3037120e0122c8004400000000994080101f054000b401))) else (if blockIndex < 145 then (if blockIndex < 144 then 0x4000023ac20be0a8007dc0003c0400a00006fb000e01941200434000450000b02404002f60d807 else 0x3c01000000000000a01c009800100c00002041c008068082f4000005900000a7c020012e00c02) else (if blockIndex < 146 then 0x868149000af0141e000090240000000000050006300433000130000595800000020140104000 else (if blockIndex < 147 then 0x13418b4c150080000810002050880000800140002981700447bb0be0000b0340d0282d000013202a else 0xa14c000000f0000000000010014ad846bc7d00ead))))))))
  (word >>> (10 * (i % 32))) % 1024

private def factorAt (i : ℕ) : ℕ :=
  let blockIndex := i / 32
  let word : ℕ := (if blockIndex < 12 then (if blockIndex < 6 then (if blockIndex < 3 then (if blockIndex < 1 then 0x4e800025c00012a00008b000044800020c0000fe00007100003680001ac0000ce00006500003080001640000a600004f000024800011c00008600003d00001d80000d400005e00002b000014800009400003e00001d00000b800004c000022000000 else (if blockIndex < 2 then 0xad800054400029600013d00009c80004dc00026600012500008d800046400022a00010f000086800041c0002020000fb00007880003bc0001d20000e5000071800037c0001a60000c7000062800030400017e0000b500005980002b400014e0000a3 else 0x11180008740004160002090000fe80007dc0003e60001eb0000f3800077c0003a60001cf0000e680007240003820001bb0000db80006c400035e0001a50000d1800066400032200018d0000c280005fc0002f60001750000b7800059c0002c200015d)) else (if blockIndex < 4 then 0x1828000c040005f20002f50001778000b9c0005c60002dd0001678000acc0005560002a50001508000a5400052600028d0001438000a040004ee00026b00013480009940004be00025900012b800094400049600024100011d80008e400046600022d else (if blockIndex < 5 then 0x21380010940008360004070001fe8000fec0007e20003e50001ef8000f440007960003c70001d98000eb400075200038f0001bb8000dcc0006e200036d0001af8000d6c0006b200034700019e8000cec00066e0003350001958000ca400063a000313 else 0x2c08001594000aba0005570002a880014bc000a5200052700028d800145c000a1600050900028180013fc0009c20004d5000267800133400098e0004b1000254800128c00093a00049300024580012040008fe00046300022a800113c00088a00043f))) else (if blockIndex < 9 then (if blockIndex < 7 then 0x35c8001ab4000d4200069d0003428001a0c000cfe00065b00032a800194c000c9a00064900032380018bc000c5600062300030f800185c000c1a0005fb0002f38001754000ba20005cf0002e580016fc000b660005ad0002d3800167c000b2a000593 else (if blockIndex < 8 then 0x46e800236c0011960008c300045f80022f400114a000883000428800210400107e000827000411800203c000fee0007eb0003e98001f3c000f9a0007c30003cf8001e74000ee600076d0003ab8001d44000e6e00071f0003848001bc4000db20006c5 else 0x5968002bcc0015e2000ae50005678002b0400156a000aab0005548002a7c001526000a7f00053d800298c0014c2000a3d00051c80027f40013c600098f0004b8800255400128600092f000492800248c00123a00090700047c80023d40011de0008e1)) else (if blockIndex < 10 then 0x710800385c001bfe000dfd0006f28003634001b0e000d21000687800340c0019e2000ce500066380032ec001966000c9100064480031dc0018e6000c4100061880030bc001822000c0b0005fa8002f7400179e000bb70005cd8002e340016a2000b3f else (if blockIndex < 11 then 0x8cd80045bc0022c600114500088a80044140021fa0010f300087880042c400213a00109100083480040f4002006000fef0007ec8003f44001f76000fb50007d38003e8c001f2a000f590007a98003d3c001e52000eef00075b8003a54001d1e000e4b else 0xb368005954002c8a001609000acd80055ac002aca00152b000a8f800539c0029aa0014cb000a3a80051bc00289a00143b000a1780050840028360013eb0009e18004eec00273e00138b0009ae8004cb400264e00130700096880047ec0023a20011c5)))) else (if blockIndex < 18 then (if blockIndex < 15 then (if blockIndex < 13 then 0xd978006c8c00360a001ac9000d5c8006ac40034d20019db000ce3800668c003326001949000c6c800631c00315a00188f000c2680060ec00306a0017b9000bd98005e54002ef6001741000b918005be4002db60016d9000b698005af4002cea00166f else (if blockIndex < 14 then 0x10b9800857c0042b600214100107d800817c003fce001f99000fba8007d9c003e72001eef000f628007a3c003c9a001e17000f09800781c003bea001da5000eca800748c0039e6001ca3000e2780070f4003856001c09000dec8006e9c003706001b37 else 0x1535800a9540053e60029c30014ae800a37c00510200285d001428800a06c004fa20026ef0013598009784004b560024f700126b800928400487a0024190011ca8008e3c0046d60023270011858008bb4004546002267001101800877400438e002197)) else (if blockIndex < 16 then 0x1b5c800d9ac006bba003551001a45800d0dc0068320033eb0019bf800cb2c00651a00321d00190b800c7fc0061fa0030550017d2800bc9c005e22002ea5001749800ba14005c7e002e25001701800b804005a76002c770015c6800acfc0055f6002ab9 else (if blockIndex < 17 then 0x259d801295c00923e0048ef00244b801189c008b5a0045a30022508010c7c0084b60042530020b2800ff74007ebe003f3d001f2b800f704007b56003d43001e4b800f044007736003b39001d7e800e96c007496003a1f001c5b800e1c40070960036f7 else 0x316e801899400bf9e005f63002f15801783400b90e005c4b002db38016c3c00b45e005827002be88015d1c00ad1e005689002b418014ffc00a73e0052eb0028d080144d400a0a6004fbb0027d28013ba4009d6a004e670027298013544009a52004d0f))) else (if blockIndex < 21 then (if blockIndex < 19 then 0x4c6780247cc01228a008fe100470a8022c84010aa20084e30042578020fb40106820081c70040a980201dc01007e007b71003d2b801e6dc00ee06007507003899801bf4c00d966006c2b0035af801a00c00cfca0067850033b78019c6400c6ee006305 else (if blockIndex < 20 then 0x692c8032204018ffa00c6dd00625b8030f440186fe00c1790060958030404017eba00bb69005d8f802e6b401723600b6e1005ab9802d52c01698200b3770056ff802af14014ff600a6bb00529a80287ec0141e2009f2f004f47802765c01373e0099f1 else 0xc65c805fad402c78e0156bb00a7d680533b4028f660145c900a1b1804f26402767a012f3100959d804a044024c320123d9008fc68047ccc02304e010f0700862d8041c3c01faaa00fc61007adb803b7c401d84200e80100717f8037cf401bcfa00dc85)) else (if blockIndex < 23 then (if blockIndex < 22 then 0x1582480a50ac0527de0291d901489e809fd7c04eb6202500901200c808ff44047f1a0238e5011ade808990c042dde02162f0108388083e9403f19a01ee0900f63f8079a8403c41e01db5700e06a806e824036f8201b51500d1dc80666ec03253a018d75 else 0x29930814a7dc0a47ce0519d90286438136ea4096c9a049f79024a5e811cd7408c132041bb501f0ad80f05a40737b60394b101c17c80dbfbc06cfd60361b701a5bb80d0f6406565a030cfb01841080c1eac05df2e02e9270171f680b7e0c058c9a02beef) else (if blockIndex < 24 then 0x9c35684bcd4c25b2fe0eac4d0713f7837b79c1ae0ae0c62ab05e72882e49e41605be0abf2f052aea82805bc128d2208d6bf04443081f375c0f367a07444903a17281bfa840df6960667cf032706818dd440c65f60611b90303b3817e75c0b6cea0540c7 else 0x1505b337b76f8a4d744d17dcea6c762d2e64b494ba894a54ade4eb06b25c03e921f4ec7858d238eec51c41f28d57b1c55cb0a2551991191dd88bce2c4128161eeff30f169287332c438e2ce1aaa4b0ce7ed85f98242c82b2149383)))))
  (word >>> (25 * (i % 32))) % 33554432

private def candidate (n : ℕ) : ℕ :=
  factorAt (indexAt ((n % 4721 + (n / 4721 % 4720 + 1) * seedAt (n % 1049)) % 4721))

def isComposite (n : ℕ) : Bool :=
  ([3, 5, 7, 11, 13] : List ℕ).any (W20CompositeOracle.properFactor n) ||
    W20CompositeOracle.properFactor n (candidate n)

theorem isComposite_sound {n : ℕ} (h : isComposite n = true) : ¬ n.Prime := by
  have disj : ([3, 5, 7, 11, 13] : List ℕ).any (W20CompositeOracle.properFactor n) = true ∨
      W20CompositeOracle.properFactor n (candidate n) = true := by
    simpa only [isComposite, Bool.or_eq_true] using h
  rcases disj with left | right
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp left
    exact W20CompositeOracle.properFactor_sound hd
  · exact W20CompositeOracle.properFactor_sound right

end Force127Oracle

namespace Force127
open FleetCertificate
open Force127Oracle
private def next := eagerChildrenWith (childrenCombinedFast isComposite)
private def leaf := leafOKLinearDirect isComposite
private theorem small : smallPureCheck isComposite = true := by decide +kernel
private theorem leafSound (s : State) (h : leaf s = true) : ¬ Counterexample s :=
  leafOKLinearDirect_sound isComposite (@isComposite_sound) small s h
private theorem nextSound (s : State) (cs : List State)
    (h : next s = some cs) (w : Counterexample s) : ∃ t ∈ cs, Counterexample t := by
  have eq : next s = children isComposite s :=
    (eagerChildrenWith_eq (childrenCombinedFast isComposite) s).trans (childrenCombinedFast_eq isComposite s)
  exact children_sound isComposite (@isComposite_sound) s cs (eq.symm.trans h) w
private theorem plan (code : List ℕ) (s : State)
    (h : checkPlan leaf leaf next code [s] = true) : ¬ Counterexample s :=
  checkPlan_sound Counterexample leaf leaf next leafSound leafSound nextSound code [s] h s (by simp)
private theorem step (s : State) (cs : List State) (h : next s = some cs)
    (all : ∀ t ∈ cs, ¬ Counterexample t) : ¬ Counterexample s := by
  intro bad
  obtain ⟨t, mem, w⟩ := nextSound s cs h bad
  exact all t mem w
private theorem cons {x : State} {xs : List State} (h : ¬ Counterexample x)
    (rest : ∀ y ∈ xs, ¬ Counterexample y) : ∀ y ∈ x :: xs, ¬ Counterexample y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | mem
  · exact h
  · exact rest y mem

private def sb1 : State := ⟨[751,3,31,107],26,752⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb1 : ¬ Counterexample sb1 :=
  plan [6,8,0,0,5,0,4,0,3,4,0,0,0,0,0,0,0,0,0] sb1 (by decide +kernel)

private def sb20 : State := ⟨[991,3,47,107],27,992⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb20 : ¬ Counterexample sb20 :=
  plan [3,0] sb20 (by decide +kernel)

private def sb23 : State := ⟨[8191,383,31,47,107],42,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb23 : ¬ Counterexample sb23 :=
  plan [0] sb23 (by decide +kernel)

private def sb24 : State := ⟨[3967,383,47,107],36,3968⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb24 : ¬ Counterexample sb24 :=
  plan [4,0,0] sb24 (by decide +kernel)

private def sb27 : State := ⟨[5827,383,107],31,5828⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb27 : ¬ Counterexample sb27 :=
  plan [0] sb27 (by decide +kernel)

private def sb29 : State := ⟨[8191,1531,31,47,107],44,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb29 : ¬ Counterexample sb29 :=
  plan [8,0,0,4,0,5,0,3,0,0,0,0,7,0,0,0,5,0,0,0,0] sb29 (by decide +kernel)

private def sb51 : State := ⟨[131071,3967,1531,47,107],55,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb51 : ¬ Counterexample sb51 :=
  plan [0] sb51 (by decide +kernel)

private def sb52 : State := ⟨[109567,3967,1531,47],48,109568⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb52 : ¬ Counterexample sb52 :=
  plan [6,0,0,0,0] sb52 (by decide +kernel)

private def sb57 : State := ⟨[40231,3967,1531],41,40232⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb57 : ¬ Counterexample sb57 :=
  plan [7,0,5,0,0,4,0,3,3,0,0,6,5,0,4,0,3,0,0,0,0,0,0] sb57 (by decide +kernel)

private def sb80 : State := ⟨[48991,3967,47,107],43,48992⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb80 : ¬ Counterexample sb80 :=
  plan [5,4,0,0,6,5,0,0,4,0,0,0,6,5,5,0,0,0,0,5,0,0,5,3,3,0,4,3,0,3,0,2,0,0,4,0,0,0,5,5,0,0,0,0,0] sb80 (by decide +kernel)

private def sb125 : State := ⟨[195967,3967,47,107],45,195968⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb125 : ¬ Counterexample sb125 :=
  plan [0] sb125 (by decide +kernel)

private def sb126 : State := ⟨[126943,1531,47,107],43,126944⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb126 : ¬ Counterexample sb126 :=
  plan [0] sb126 (by decide +kernel)

private def sb50 : State := ⟨[3967,1531,47,107],38,3968⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb50 : ¬ Counterexample sb50 :=
  step sb50 [sb51,sb52,sb57,sb80,sb125,sb126] (by decide +kernel) (cons cb51 (cons cb52 (cons cb57 (cons cb80 (cons cb125 (cons cb126 (by simp)))))))

private def sb127 : State := ⟨[13267,1531,47],33,13268⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb127 : ¬ Counterexample sb127 :=
  plan [0] sb127 (by decide +kernel)

private def sb130 : State := ⟨[131071,8191,5827,1531,107],63,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb130 : ¬ Counterexample sb130 :=
  plan [5,5,0,0,5,0,0,0,0,4,0,0] sb130 (by decide +kernel)

private def sb142 : State := ⟨[524287,8191,5827,1531,107],65,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb142 : ¬ Counterexample sb142 :=
  plan [5,0,0,0] sb142 (by decide +kernel)

private def sb146 : State := ⟨[438271,8191,5827,1531],58,438272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb146 : ¬ Counterexample sb146 :=
  plan [4,0,0] sb146 (by decide +kernel)

private def sb149 : State := ⟨[195967,8191,5827,107],53,195968⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb149 : ¬ Counterexample sb149 :=
  plan [5,4,4,0,0,4,0,0,2,3,0] sb149 (by decide +kernel)

private def sb160 : State := ⟨[655267,8191,5827],48,655268⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb160 : ¬ Counterexample sb160 :=
  plan [0] sb160 (by decide +kernel)

private def sb161 : State := ⟨[262111,5827,1531,107],51,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb161 : ¬ Counterexample sb161 :=
  plan [6,5,0,3,0,3,0,5,5,3,3,0,0,0,0,4,3,3,0,0,0,5,4,4,0,0,0,0,0] sb161 (by decide +kernel)

private def sb190 : State := ⟨[1048447,5827,1531,107],53,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb190 : ¬ Counterexample sb190 :=
  plan [0] sb190 (by decide +kernel)

private def sb129 : State := ⟨[8191,5827,1531,107],46,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb129 : ¬ Counterexample sb129 :=
  step sb129 [sb130,sb142,sb146,sb149,sb160,sb161,sb190] (by decide +kernel) (cons cb130 (cons cb142 (cons cb146 (cons cb149 (cons cb160 (cons cb161 (cons cb190 (by simp))))))))

private def sb191 : State := ⟨[48991,5827,107],38,48992⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb191 : ¬ Counterexample sb191 :=
  plan [0] sb191 (by decide +kernel)

private def sb128 : State := ⟨[5827,1531,107],33,5828⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb128 : ¬ Counterexample sb128 :=
  step sb128 [sb129,sb191] (by decide +kernel) (cons cb129 (cons cb191 (by simp)))

private def sb192 : State := ⟨[23311,1531,107],35,23312⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb192 : ¬ Counterexample sb192 :=
  plan [0] sb192 (by decide +kernel)

private def sb28 : State := ⟨[1531,31,47,107],31,1532⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb28 : ¬ Counterexample sb28 :=
  step sb28 [sb29,sb50,sb127,sb128,sb192] (by decide +kernel) (cons cb29 (cons cb50 (cons cb127 (cons cb128 (cons cb192 (by simp))))))

private def sb22 : State := ⟨[383,31,47,107],29,384⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb22 : ¬ Counterexample sb22 :=
  step sb22 [sb23,sb24,sb27,sb28] (by decide +kernel) (cons cb23 (cons cb24 (cons cb27 (cons cb28 (by simp)))))

private def sb193 : State := ⟨[641,31,47],23,642⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb193 : ¬ Counterexample sb193 :=
  plan [5,5,0,5,0,4,0,5,6,5,4,4,4,0,0,0,0,0,0,0,5,4,0,0,0,3,0,0,0,0,3,0,0,0,0] sb193 (by decide +kernel)

private def sb228 : State := ⟨[1283,31,47],24,1284⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb228 : ¬ Counterexample sb228 :=
  plan [0] sb228 (by decide +kernel)

private def sb229 : State := ⟨[281,31,107],23,282⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb229 : ¬ Counterexample sb229 :=
  plan [7,6,6,3,0,6,0,0,0,0,0,0,4,5,3,0,0,3,3,0,4,0,0,0,0,0,3,0,3,0,5,3,0,4,3,3,0,3,3,4,0,3,0,3,3,2] sb229 (by decide +kernel)

private def sb277 : State := ⟨[8191,991,563,107],42,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb277 : ¬ Counterexample sb277 :=
  plan [0] sb277 (by decide +kernel)

private def sb279 : State := ⟨[8191,2251,991,107],44,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb279 : ¬ Counterexample sb279 :=
  plan [0] sb279 (by decide +kernel)

private def sb282 : State := ⟨[131071,8191,7927,2251,107],64,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb282 : ¬ Counterexample sb282 :=
  plan [0] sb282 (by decide +kernel)

private def sb283 : State := ⟨[109567,8191,7927,2251],57,109568⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb283 : ¬ Counterexample sb283 :=
  plan [0] sb283 (by decide +kernel)

private def sb284 : State := ⟨[72031,8191,7927,107],52,72032⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb284 : ¬ Counterexample sb284 :=
  plan [0] sb284 (by decide +kernel)

private def sb286 : State := ⟨[131071,16381,7927,2251,107],65,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb286 : ¬ Counterexample sb286 :=
  plan [0] sb286 (by decide +kernel)

private def sb287 : State := ⟨[109567,16381,7927,2251],58,109568⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb287 : ¬ Counterexample sb287 :=
  plan [5,4,0,0,0,0] sb287 (by decide +kernel)

private def sb293 : State := ⟨[438271,16381,7927,2251],60,438272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb293 : ¬ Counterexample sb293 :=
  plan [0] sb293 (by decide +kernel)

private def sb294 : State := ⟨[72031,16381,7927,107],53,72032⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb294 : ¬ Counterexample sb294 :=
  plan [7,4,4,0,3,0,4,7,0,0,6,0,0,6,0,0,4,3,0,0,0,0,0,0,0,0,3,3,4,3,5,0,0,0,0,0,4,3,0,3,3,0] sb294 (by decide +kernel)

private def sb285 : State := ⟨[16381,7927,2251,107],48,16382⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb285 : ¬ Counterexample sb285 :=
  step sb285 [sb286,sb287,sb293,sb294] (by decide +kernel) (cons cb286 (cons cb287 (cons cb293 (cons cb294 (by simp)))))

private def sb281 : State := ⟨[8191,7927,2251,107],47,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb281 : ¬ Counterexample sb281 :=
  step sb281 [sb282,sb283,sb284,sb285] (by decide +kernel) (cons cb282 (cons cb283 (cons cb284 (cons cb285 (by simp)))))

private def sb280 : State := ⟨[7927,2251,107],34,7928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb280 : ¬ Counterexample sb280 :=
  step sb280 [sb281] (by decide +kernel) (cons cb281 (by simp))

private def sb278 : State := ⟨[2251,991,107],31,2252⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb278 : ¬ Counterexample sb278 :=
  step sb278 [sb279,sb280] (by decide +kernel) (cons cb279 (cons cb280 (by simp)))

private def sb336 : State := ⟨[9007,991,107],33,9008⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb336 : ¬ Counterexample sb336 :=
  plan [0] sb336 (by decide +kernel)

private def sb337 : State := ⟨[7927,563,107],32,7928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb337 : ¬ Counterexample sb337 :=
  plan [0] sb337 (by decide +kernel)

private def sb276 : State := ⟨[991,563,107],29,992⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb276 : ¬ Counterexample sb276 :=
  step sb276 [sb277,sb278,sb336,sb337] (by decide +kernel) (cons cb277 (cons cb278 (cons cb336 (cons cb337 (by simp)))))

private def sb338 : State := ⟨[3967,563,107],31,3968⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb338 : ¬ Counterexample sb338 :=
  plan [0] sb338 (by decide +kernel)

private def sb339 : State := ⟨[2251,31,107],26,2252⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb339 : ¬ Counterexample sb339 :=
  plan [0] sb339 (by decide +kernel)

private def sb275 : State := ⟨[563,31,107],24,564⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb275 : ¬ Counterexample sb275 :=
  step sb275 [sb276,sb338,sb339] (by decide +kernel) (cons cb276 (cons cb338 (cons cb339 (by simp))))

private def sb340 : State := ⟨[743,47,107],25,744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb340 : ¬ Counterexample sb340 :=
  plan [4,5,0,4,0,4,0,0,0,0] sb340 (by decide +kernel)

private def sb350 : State := ⟨[1487,47,107],26,1488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb350 : ¬ Counterexample sb350 :=
  plan [0] sb350 (by decide +kernel)

private def sb0 : State := ⟨[3,31,47,107],22,281⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cb0 : ¬ Counterexample sb0 :=
  step sb0 [sb1,sb20,sb22,sb193,sb228,sb229,sb275,sb340,sb350] (by decide +kernel) (cons cb1 (cons cb20 (cons cb22 (cons cb193 (cons cb228 (cons cb229 (cons cb275 (cons cb340 (cons cb350 (by simp))))))))))
theorem with107 : ¬ Counterexample ⟨[3,31,47,107],22,281⟩ := cb0

private def sa1 : State := ⟨[751,3,3,3,3,31],24,752⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1 : ¬ Counterexample sa1 :=
  plan [0] sa1 (by decide +kernel)

private def sa2 : State := ⟨[991,3,3,3,3,47],25,992⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2 : ¬ Counterexample sa2 :=
  plan [0] sa2 (by decide +kernel)

private def sa4 : State := ⟨[751,191,3,3,3,31],30,752⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4 : ¬ Counterexample sa4 :=
  plan [6,0,0,0,0] sa4 (by decide +kernel)

private def sa9 : State := ⟨[991,191,3,3,3,47],31,992⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca9 : ¬ Counterexample sa9 :=
  plan [0] sa9 (by decide +kernel)

private def sa15 : State := ⟨[8191,1531,1151,991,751,191],64,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca15 : ¬ Counterexample sa15 :=
  plan [0] sa15 (by decide +kernel)

private def sa16 : State := ⟨[6007,1531,1151,991,191],54,6008⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca16 : ¬ Counterexample sa16 :=
  plan [0] sa16 (by decide +kernel)

private def sa17 : State := ⟨[7927,1531,1151,751,191],54,7928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca17 : ¬ Counterexample sa17 :=
  plan [0] sa17 (by decide +kernel)

private def sa18 : State := ⟨[4603,1531,991,751,191],53,4604⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca18 : ¬ Counterexample sa18 :=
  plan [0] sa18 (by decide +kernel)

private def sa20 : State := ⟨[8191,3061,1151,991,751,191],65,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca20 : ¬ Counterexample sa20 :=
  plan [0] sa20 (by decide +kernel)

private def sa21 : State := ⟨[6007,3061,1151,991,191],55,6008⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca21 : ¬ Counterexample sa21 :=
  plan [5,0,0,5,0,4,0,0,0] sa21 (by decide +kernel)

private def sa30 : State := ⟨[7927,3061,1151,751,191],55,7928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca30 : ¬ Counterexample sa30 :=
  plan [0] sa30 (by decide +kernel)

private def sa31 : State := ⟨[4603,3061,991,751,191],54,4604⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca31 : ¬ Counterexample sa31 :=
  plan [6,0,5,0,0,5,4,6,0,5,0,4,0,0,0,0,0,0,4,4,0,0,0,0,0,5,0,4,4,5,5,0,0,0,0,0,0,0,0] sa31 (by decide +kernel)

private def sa70 : State := ⟨[6121,1151,991,751,191],53,6122⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca70 : ¬ Counterexample sa70 :=
  plan [0] sa70 (by decide +kernel)

private def sa19 : State := ⟨[3061,1151,991,751,191],52,3062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca19 : ¬ Counterexample sa19 :=
  step sa19 [sa20,sa21,sa30,sa31,sa70] (by decide +kernel) (cons ca20 (cons ca21 (cons ca30 (cons ca31 (cons ca70 (by simp))))))

private def sa14 : State := ⟨[1531,1151,991,751,191],51,1532⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca14 : ¬ Counterexample sa14 :=
  step sa14 [sa15,sa16,sa17,sa18,sa19] (by decide +kernel) (cons ca15 (cons ca16 (cons ca17 (cons ca18 (cons ca19 (by simp))))))

private def sa71 : State := ⟨[6007,1151,991,383,191],52,6008⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca71 : ¬ Counterexample sa71 :=
  plan [0] sa71 (by decide +kernel)

private def sa72 : State := ⟨[4603,991,751,383,191],51,4604⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca72 : ¬ Counterexample sa72 :=
  plan [0] sa72 (by decide +kernel)

private def sa13 : State := ⟨[1151,991,751,383,191],49,1152⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca13 : ¬ Counterexample sa13 :=
  step sa13 [sa14,sa71,sa72] (by decide +kernel) (cons ca14 (cons ca71 (cons ca72 (by simp))))

private def sa73 : State := ⟨[4583,991,751,383,3],45,4584⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca73 : ¬ Counterexample sa73 :=
  plan [0] sa73 (by decide +kernel)

private def sa74 : State := ⟨[1531,991,751,191,3,3],44,1532⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca74 : ¬ Counterexample sa74 :=
  plan [6,0,0,0,9,0,0,0,0,0,0,0] sa74 (by decide +kernel)

private def sa86 : State := ⟨[2297,991,751,191,3],43,2298⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca86 : ¬ Counterexample sa86 :=
  plan [0] sa86 (by decide +kernel)

private def sa12 : State := ⟨[991,751,383,191,3,3],42,992⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca12 : ¬ Counterexample sa12 :=
  step sa12 [sa13,sa73,sa74,sa86] (by decide +kernel) (cons ca13 (cons ca73 (cons ca74 (cons ca86 (by simp)))))

private def sa87 : State := ⟨[3967,751,383,191,3,3],44,3968⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca87 : ¬ Counterexample sa87 :=
  plan [0] sa87 (by decide +kernel)

private def sa88 : State := ⟨[1487,751,383,191,3],41,1488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca88 : ¬ Counterexample sa88 :=
  plan [5,0,4,0,0,0] sa88 (by decide +kernel)

private def sa94 : State := ⟨[1151,751,383,191,31],44,1152⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca94 : ¬ Counterexample sa94 :=
  plan [0] sa94 (by decide +kernel)

private def sa95 : State := ⟨[1531,751,191,3,3,31],39,1532⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca95 : ¬ Counterexample sa95 :=
  plan [6,0,0,0,0] sa95 (by decide +kernel)

private def sa100 : State := ⟨[2297,751,191,3,31],38,2298⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca100 : ¬ Counterexample sa100 :=
  plan [0] sa100 (by decide +kernel)

private def sa11 : State := ⟨[751,383,191,3,3,31],37,752⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca11 : ¬ Counterexample sa11 :=
  step sa11 [sa12,sa87,sa88,sa94,sa95,sa100] (by decide +kernel) (cons ca12 (cons ca87 (cons ca88 (cons ca94 (cons ca95 (cons ca100 (by simp)))))))

private def sa101 : State := ⟨[991,383,191,3,3,47],38,992⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca101 : ¬ Counterexample sa101 :=
  plan [5,0,4,0,0,0] sa101 (by decide +kernel)

private def sa109 : State := ⟨[6143,991,563,383,191],51,6144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca109 : ¬ Counterexample sa109 :=
  plan [0] sa109 (by decide +kernel)

private def sa110 : State := ⟨[4583,991,563,383],43,4584⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca110 : ¬ Counterexample sa110 :=
  plan [0] sa110 (by decide +kernel)

private def sa112 : State := ⟨[8191,1531,991,563,191,3],55,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca112 : ¬ Counterexample sa112 :=
  plan [0] sa112 (by decide +kernel)

private def sa113 : State := ⟨[6143,1531,991,563,191],53,6144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca113 : ¬ Counterexample sa113 :=
  plan [0] sa113 (by decide +kernel)

private def sa114 : State := ⟨[4583,1531,991,563],45,4584⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca114 : ¬ Counterexample sa114 :=
  plan [0] sa114 (by decide +kernel)

private def sa116 : State := ⟨[8191,2251,1531,991,191,3],57,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca116 : ¬ Counterexample sa116 :=
  plan [0] sa116 (by decide +kernel)

private def sa117 : State := ⟨[6143,2251,1531,991,191],55,6144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca117 : ¬ Counterexample sa117 :=
  plan [0] sa117 (by decide +kernel)

private def sa118 : State := ⟨[4583,2251,1531,991],47,4584⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca118 : ¬ Counterexample sa118 :=
  plan [0] sa118 (by decide +kernel)

private def sa119 : State := ⟨[7927,2251,1531,191,3],47,7928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca119 : ¬ Counterexample sa119 :=
  plan [0] sa119 (by decide +kernel)

private def sa121 : State := ⟨[8191,3061,2251,991,191,3],58,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca121 : ¬ Counterexample sa121 :=
  plan [0] sa121 (by decide +kernel)

private def sa122 : State := ⟨[6143,3061,2251,991,191],56,6144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca122 : ¬ Counterexample sa122 :=
  plan [0] sa122 (by decide +kernel)

private def sa123 : State := ⟨[4583,3061,2251,991],48,4584⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca123 : ¬ Counterexample sa123 :=
  plan [5,0,0,5,0,4,4,7,0,0,7,0,7,0,6,0,5,4,0,4,0,0,0,0,0,0,0,0,0,0,7,4,0,3,0,0,2,2,0,0,0,0,0,0,0] sa123 (by decide +kernel)

private def sa168 : State := ⟨[7927,3061,2251,191,3],48,7928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca168 : ¬ Counterexample sa168 :=
  plan [0] sa168 (by decide +kernel)

private def sa170 : State := ⟨[8191,6121,2251,991,191,3],59,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca170 : ¬ Counterexample sa170 :=
  plan [5,0,0,0] sa170 (by decide +kernel)

private def sa175 : State := ⟨[8191,6143,6121,2251,991,191],70,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca175 : ¬ Counterexample sa175 :=
  plan [0] sa175 (by decide +kernel)

private def sa179 : State := ⟨[72031,12241,8191,7927,6143,191],79,72032⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca179 : ¬ Counterexample sa179 :=
  plan [0] sa179 (by decide +kernel)

private def sa180 : State := ⟨[24571,12241,8191,7927,2251,191],76,24572⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca180 : ¬ Counterexample sa180 :=
  plan [0] sa180 (by decide +kernel)

private def sa181 : State := ⟨[16381,12241,7927,6143,2251,191],75,16382⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca181 : ¬ Counterexample sa181 :=
  plan [7,0,0,0,5,0,0,5,0,0,6,5,0,0,5,0,5,3,0,5,0,4,0,4,3,0,5,6,4,0,0,0,3,0,0,0,0,4,0,0,0,0,0,0,4,0,0,0] sa181 (by decide +kernel)

private def sa229 : State := ⟨[24481,8191,7927,6143,2251,191],75,24482⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca229 : ¬ Counterexample sa229 :=
  plan [0] sa229 (by decide +kernel)

private def sa178 : State := ⟨[12241,8191,7927,6143,2251,191],74,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca178 : ¬ Counterexample sa178 :=
  step sa178 [sa179,sa180,sa181,sa229] (by decide +kernel) (cons ca179 (cons ca180 (cons ca181 (cons ca229 (by simp)))))

private def sa230 : State := ⟨[24571,8191,7927,6121,2251,191],75,24572⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca230 : ¬ Counterexample sa230 :=
  plan [0] sa230 (by decide +kernel)

private def sa231 : State := ⟨[16381,7927,6143,6121,2251,191],74,16382⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca231 : ¬ Counterexample sa231 :=
  plan [0] sa231 (by decide +kernel)

private def sa177 : State := ⟨[8191,7927,6143,6121,2251,191],73,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca177 : ¬ Counterexample sa177 :=
  step sa177 [sa178,sa230,sa231] (by decide +kernel) (cons ca178 (cons ca230 (cons ca231 (by simp))))

private def sa232 : State := ⟨[12241,7927,6143,2251,191],61,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca232 : ¬ Counterexample sa232 :=
  plan [0] sa232 (by decide +kernel)

private def sa233 : State := ⟨[24571,7927,6121,2251,191],62,24572⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca233 : ¬ Counterexample sa233 :=
  plan [0] sa233 (by decide +kernel)

private def sa176 : State := ⟨[7927,6143,6121,2251,191],60,7928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca176 : ¬ Counterexample sa176 :=
  step sa176 [sa177,sa232,sa233] (by decide +kernel) (cons ca177 (cons ca232 (cons ca233 (by simp))))

private def sa234 : State := ⟨[12241,6143,2251,991,191],58,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca234 : ¬ Counterexample sa234 :=
  plan [0] sa234 (by decide +kernel)

private def sa235 : State := ⟨[24571,6121,2251,991,191],59,24572⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca235 : ¬ Counterexample sa235 :=
  plan [0] sa235 (by decide +kernel)

private def sa174 : State := ⟨[6143,6121,2251,991,191],57,6144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca174 : ¬ Counterexample sa174 :=
  step sa174 [sa175,sa176,sa234,sa235] (by decide +kernel) (cons ca175 (cons ca176 (cons ca234 (cons ca235 (by simp)))))

private def sa236 : State := ⟨[7927,6121,2251,191,3],49,7928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca236 : ¬ Counterexample sa236 :=
  plan [4,6,0,0,6,0,0,0,0,0,0] sa236 (by decide +kernel)

private def sa247 : State := ⟨[12241,2251,991,191,3],47,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca247 : ¬ Counterexample sa247 :=
  plan [0] sa247 (by decide +kernel)

private def sa169 : State := ⟨[6121,2251,991,191,3],46,6122⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca169 : ¬ Counterexample sa169 :=
  step sa169 [sa170,sa174,sa236,sa247] (by decide +kernel) (cons ca170 (cons ca174 (cons ca236 (cons ca247 (by simp)))))

private def sa120 : State := ⟨[3061,2251,991,191,3],45,3062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca120 : ¬ Counterexample sa120 :=
  step sa120 [sa121,sa122,sa123,sa168,sa169] (by decide +kernel) (cons ca121 (cons ca122 (cons ca123 (cons ca168 (cons ca169 (by simp))))))

private def sa115 : State := ⟨[2251,1531,991,191,3],44,2252⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca115 : ¬ Counterexample sa115 :=
  step sa115 [sa116,sa117,sa118,sa119,sa120] (by decide +kernel) (cons ca116 (cons ca117 (cons ca118 (cons ca119 (cons ca120 (by simp))))))

private def sa248 : State := ⟨[7927,1531,563,191,3],45,7928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca248 : ¬ Counterexample sa248 :=
  plan [0] sa248 (by decide +kernel)

private def sa249 : State := ⟨[3061,991,563,191,3],43,3062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca249 : ¬ Counterexample sa249 :=
  plan [8,0,0,0,0,0,7,0,0,0,0,0] sa249 (by decide +kernel)

private def sa111 : State := ⟨[1531,991,563,191,3],42,1532⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca111 : ¬ Counterexample sa111 :=
  step sa111 [sa112,sa113,sa114,sa115,sa248,sa249] (by decide +kernel) (cons ca112 (cons ca113 (cons ca114 (cons ca115 (cons ca248 (cons ca249 (by simp)))))))

private def sa261 : State := ⟨[2297,991,563,191],41,2298⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca261 : ¬ Counterexample sa261 :=
  plan [0] sa261 (by decide +kernel)

private def sa262 : State := ⟨[2251,991,383,191,3],42,2252⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca262 : ¬ Counterexample sa262 :=
  plan [5,0,0,0] sa262 (by decide +kernel)

private def sa108 : State := ⟨[991,563,383,191,3],40,992⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca108 : ¬ Counterexample sa108 :=
  step sa108 [sa109,sa110,sa111,sa261,sa262] (by decide +kernel) (cons ca109 (cons ca110 (cons ca111 (cons ca261 (cons ca262 (by simp))))))

private def sa266 : State := ⟨[3967,563,383,191,3],42,3968⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca266 : ¬ Counterexample sa266 :=
  plan [0] sa266 (by decide +kernel)

private def sa269 : State := ⟨[8191,1531,743,563,191],53,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca269 : ¬ Counterexample sa269 :=
  plan [0] sa269 (by decide +kernel)

private def sa271 : State := ⟨[8191,2251,1531,743,191],55,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca271 : ¬ Counterexample sa271 :=
  plan [0] sa271 (by decide +kernel)

private def sa273 : State := ⟨[8191,2971,2251,1531,191],57,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca273 : ¬ Counterexample sa273 :=
  plan [0] sa273 (by decide +kernel)

private def sa276 : State := ⟨[131071,8191,3061,2971,2251,191],75,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca276 : ¬ Counterexample sa276 :=
  plan [0] sa276 (by decide +kernel)

private def sa279 : State := ⟨[524287,131071,72031,8191,3061,2971,191],99,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca279 : ¬ Counterexample sa279 :=
  plan [0] sa279 (by decide +kernel)

private def sa280 : State := ⟨[380287,131071,72031,8191,3061,191],87,380288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca280 : ¬ Counterexample sa280 :=
  plan [4,0,0] sa280 (by decide +kernel)

private def sa283 : State := ⟨[262111,131071,72031,3061,2971,191],85,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca283 : ¬ Counterexample sa283 :=
  plan [5,0,5,5,0,0,0,0,5,5,0,0,4,0,3,0,0,0,5,5,0,0,0,0,0] sa283 (by decide +kernel)

private def sa308 : State := ⟨[1048447,131071,72031,3061,2971,191],87,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca308 : ¬ Counterexample sa308 :=
  plan [0] sa308 (by decide +kernel)

private def sa310 : State := ⟨[524287,144061,131071,8191,3061,2971,191],100,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca310 : ¬ Counterexample sa310 :=
  plan [7,0,0,7,0,0,0,6,0,0,0,5,3,4,0,7,0,0,0,3,0,5,0,0,0,3,4,0,3,0,3,0,5,0,0,0,0,5,0,0,0] sa310 (by decide +kernel)

private def sa351 : State := ⟨[380287,144061,131071,8191,3061,191],88,380288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca351 : ¬ Counterexample sa351 :=
  plan [6,5,3,0,5,0,4,0,0,0,0,0,5,0,0,4,0,0,0] sa351 (by decide +kernel)

private def sa370 : State := ⟨[2269843,144061,131071,8191,3061],83,2269844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca370 : ¬ Counterexample sa370 :=
  plan [0] sa370 (by decide +kernel)

private def sa371 : State := ⟨[2338603,144061,131071,8191,2971],83,2338604⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca371 : ¬ Counterexample sa371 :=
  plan [0] sa371 (by decide +kernel)

private def sa372 : State := ⟨[262111,144061,131071,3061,2971,191],86,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca372 : ¬ Counterexample sa372 :=
  plan [5,0,0,0] sa372 (by decide +kernel)

private def sa376 : State := ⟨[1048447,144061,131071,3061,2971,191],88,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca376 : ¬ Counterexample sa376 :=
  plan [0] sa376 (by decide +kernel)

private def sa309 : State := ⟨[144061,131071,8191,3061,2971,191],81,144062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca309 : ¬ Counterexample sa309 :=
  step sa309 [sa310,sa351,sa370,sa371,sa372,sa376] (by decide +kernel) (cons ca310 (cons ca351 (cons ca370 (cons ca371 (cons ca372 (cons ca376 (by simp)))))))

private def sa278 : State := ⟨[131071,72031,8191,3061,2971,191],80,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca278 : ¬ Counterexample sa278 :=
  step sa278 [sa279,sa280,sa283,sa308,sa309] (by decide +kernel) (cons ca279 (cons ca280 (cons ca283 (cons ca308 (cons ca309 (by simp))))))

private def sa377 : State := ⟨[524287,72031,8191,3061,2971,191],82,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca377 : ¬ Counterexample sa377 :=
  plan [0] sa377 (by decide +kernel)

private def sa379 : State := ⟨[131071,95071,72031,8191,3061,191],85,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca379 : ¬ Counterexample sa379 :=
  plan [6,0,4,4,0,0,4,0,0,5,0,0,5,3,2,0,3,0,0] sa379 (by decide +kernel)

private def sa398 : State := ⟨[524287,95071,72031,8191,3061,191],87,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca398 : ¬ Counterexample sa398 :=
  plan [5,0,6,0,0,0,0,0] sa398 (by decide +kernel)

private def sa406 : State := ⟨[262111,95071,72031,3061,191],73,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca406 : ¬ Counterexample sa406 :=
  plan [6,5,0,5,0,4,0,2,3,0,0,0,0,5,5,0,4,3,4,0,0,2,3,0,0,4,0,0] sa406 (by decide +kernel)

private def sa434 : State := ⟨[1048447,95071,72031,3061,191],75,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca434 : ¬ Counterexample sa434 :=
  plan [0] sa434 (by decide +kernel)

private def sa435 : State := ⟨[144061,95071,8191,3061,191],69,144062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca435 : ¬ Counterexample sa435 :=
  plan [6,5,0,0,4,0,0,0,4,0,3,0,4,0,3,0] sa435 (by decide +kernel)

private def sa451 : State := ⟨[760567,72031,8191,3061,191],71,760568⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca451 : ¬ Counterexample sa451 :=
  plan [0] sa451 (by decide +kernel)

private def sa378 : State := ⟨[95071,72031,8191,3061,191],68,95072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca378 : ¬ Counterexample sa378 :=
  step sa378 [sa379,sa398,sa406,sa434,sa435,sa451] (by decide +kernel) (cons ca379 (cons ca398 (cons ca406 (cons ca434 (cons ca435 (cons ca451 (by simp)))))))

private def sa452 : State := ⟨[380287,72031,8191,3061,191],70,380288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca452 : ¬ Counterexample sa452 :=
  plan [0] sa452 (by decide +kernel)

private def sa453 : State := ⟨[262111,72031,3061,2971,191],68,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca453 : ¬ Counterexample sa453 :=
  plan [0] sa453 (by decide +kernel)

private def sa454 : State := ⟨[144061,8191,3061,2971,191],64,144062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca454 : ¬ Counterexample sa454 :=
  plan [6,0,0,5,0,4,0,4,4,0,3,0,0,3,0,0] sa454 (by decide +kernel)

private def sa277 : State := ⟨[72031,8191,3061,2971,191],63,72032⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca277 : ¬ Counterexample sa277 :=
  step sa277 [sa278,sa377,sa378,sa452,sa453,sa454] (by decide +kernel) (cons ca278 (cons ca377 (cons ca378 (cons ca452 (cons ca453 (cons ca454 (by simp)))))))

private def sa470 : State := ⟨[95071,8191,3061,2251,191],63,95072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca470 : ¬ Counterexample sa470 :=
  plan [5,5,0,5,0,0,4,6,0,0,0,0,0,0,0,0] sa470 (by decide +kernel)

private def sa486 : State := ⟨[380287,8191,3061,2251,191],65,380288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca486 : ¬ Counterexample sa486 :=
  plan [0] sa486 (by decide +kernel)

private def sa487 : State := ⟨[262111,3061,2971,2251,191],63,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca487 : ¬ Counterexample sa487 :=
  plan [0] sa487 (by decide +kernel)

private def sa275 : State := ⟨[8191,3061,2971,2251,191],58,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca275 : ¬ Counterexample sa275 :=
  step sa275 [sa276,sa277,sa470,sa486,sa487] (by decide +kernel) (cons ca276 (cons ca277 (cons ca470 (cons ca486 (cons ca487 (by simp))))))

private def sa488 : State := ⟨[72031,3061,2971,191],50,72032⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca488 : ¬ Counterexample sa488 :=
  plan [0] sa488 (by decide +kernel)

private def sa489 : State := ⟨[23767,3061,2251,191],48,23768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca489 : ¬ Counterexample sa489 :=
  plan [0] sa489 (by decide +kernel)

private def sa274 : State := ⟨[3061,2971,2251,191],45,3062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca274 : ¬ Counterexample sa274 :=
  step sa274 [sa275,sa488,sa489] (by decide +kernel) (cons ca275 (cons ca488 (cons ca489 (by simp))))

private def sa490 : State := ⟨[23767,2251,1531,191],47,23768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca490 : ¬ Counterexample sa490 :=
  plan [0] sa490 (by decide +kernel)

private def sa272 : State := ⟨[2971,2251,1531,191],44,2972⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca272 : ¬ Counterexample sa272 :=
  step sa272 [sa273,sa274,sa490] (by decide +kernel) (cons ca273 (cons ca274 (cons ca490 (by simp))))

private def sa491 : State := ⟨[11887,2251,1531,191],46,11888⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca491 : ¬ Counterexample sa491 :=
  plan [0] sa491 (by decide +kernel)

private def sa493 : State := ⟨[8191,3061,2251,743,191],56,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca493 : ¬ Counterexample sa493 :=
  plan [0] sa493 (by decide +kernel)

private def sa494 : State := ⟨[11887,3061,2251,191],47,11888⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca494 : ¬ Counterexample sa494 :=
  plan [0] sa494 (by decide +kernel)

private def sa498 : State := ⟨[72031,11887,8191,6121,191],66,72032⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca498 : ¬ Counterexample sa498 :=
  plan [0] sa498 (by decide +kernel)

private def sa500 : State := ⟨[131071,12241,11887,8191,2251,191],79,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca500 : ¬ Counterexample sa500 :=
  plan [0] sa500 (by decide +kernel)

private def sa503 : State := ⟨[524287,131071,72031,12241,11887,8191,191],103,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca503 : ¬ Counterexample sa503 :=
  plan [0] sa503 (by decide +kernel)

private def sa504 : State := ⟨[262111,131071,72031,12241,11887,191],89,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca504 : ¬ Counterexample sa504 :=
  plan [6,0,5,0,5,0,0,0,0,0,0] sa504 (by decide +kernel)

private def sa515 : State := ⟨[380383,131071,72031,12241,8191,191],89,380384⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca515 : ¬ Counterexample sa515 :=
  plan [0] sa515 (by decide +kernel)

private def sa516 : State := ⟨[391711,131071,72031,11887,8191,191],89,391712⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca516 : ¬ Counterexample sa516 :=
  plan [0] sa516 (by decide +kernel)

private def sa518 : State := ⟨[524287,144061,131071,12241,11887,8191,191],104,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca518 : ¬ Counterexample sa518 :=
  plan [0] sa518 (by decide +kernel)

private def sa520 : State := ⟨[524287,262111,144061,131071,12241,11887,191],109,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca520 : ¬ Counterexample sa520 :=
  plan [0] sa520 (by decide +kernel)

private def sa522 : State := ⟨[524287,380383,262111,144061,131071,12241,191],114,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca522 : ¬ Counterexample sa522 :=
  plan [6,0,0,0,0] sa522 (by decide +kernel)

private def sa528 : State := ⟨[524287,391711,380383,262111,144061,131071,191],119,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca528 : ¬ Counterexample sa528 :=
  plan [6,0,0,6,0,0,4,0,0,5,5,0,6,0,4,0,3,2,5,2,4,3,0,3,0,3,3,0,3,0,4,0,3,0,3,0,3,0,4,4,0,0,3,0] sa528 (by decide +kernel)

private def sa572 : State := ⟨[4194271,391711,380383,262111,144061,191],105,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca572 : ¬ Counterexample sa572 :=
  plan [0] sa572 (by decide +kernel)

private def sa573 : State := ⟨[524221,391711,380383,144061,131071,191],101,524222⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca573 : ¬ Counterexample sa573 :=
  plan [5,0,0,5,0,0,6,6,0,0,7,0,4,0,3,0,5,0,2,0,5,2,4,3,0,3,0,3,3,0,0,4,0,0,4,0,0,0,4,0,0] sa573 (by decide +kernel)

private def sa614 : State := ⟨[3043063,391711,262111,144061,131071,191],103,3043064⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca614 : ¬ Counterexample sa614 :=
  plan [0] sa614 (by decide +kernel)

private def sa615 : State := ⟨[783421,380383,262111,144061,131071,191],101,783422⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca615 : ¬ Counterexample sa615 :=
  plan [5,0,0,0] sa615 (by decide +kernel)

private def sa527 : State := ⟨[391711,380383,262111,144061,131071,191],100,391712⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca527 : ¬ Counterexample sa527 :=
  step sa527 [sa528,sa572,sa573,sa614,sa615] (by decide +kernel) (cons ca528 (cons ca572 (cons ca573 (cons ca614 (cons ca615 (by simp))))))

private def sa619 : State := ⟨[1566847,380383,262111,144061,131071,191],102,1566848⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca619 : ¬ Counterexample sa619 :=
  plan [0] sa619 (by decide +kernel)

private def sa620 : State := ⟨[524221,380383,144061,131071,12241,191],96,524222⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca620 : ¬ Counterexample sa620 :=
  plan [5,6,4,0,0,0,0,5,4,4,0,0,3,0,0,3,0,0,0] sa620 (by decide +kernel)

private def sa521 : State := ⟨[380383,262111,144061,131071,12241,191],95,380384⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca521 : ¬ Counterexample sa521 :=
  step sa521 [sa522,sa527,sa619,sa620] (by decide +kernel) (cons ca522 (cons ca527 (cons ca619 (cons ca620 (by simp)))))

private def sa639 : State := ⟨[391711,262111,144061,131071,11887,191],95,391712⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca639 : ¬ Counterexample sa639 :=
  plan [5,5,0,5,0,0,0,0,4,5,0,5,4,0,0,0,0,3,0,0,0] sa639 (by decide +kernel)

private def sa660 : State := ⟨[1566847,262111,144061,131071,11887,191],97,1566848⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca660 : ¬ Counterexample sa660 :=
  plan [0] sa660 (by decide +kernel)

private def sa661 : State := ⟨[524221,144061,131071,12241,11887,191],91,524222⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca661 : ¬ Counterexample sa661 :=
  plan [4,0,0] sa661 (by decide +kernel)

private def sa519 : State := ⟨[262111,144061,131071,12241,11887,191],90,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca519 : ¬ Counterexample sa519 :=
  step sa519 [sa520,sa521,sa639,sa660,sa661] (by decide +kernel) (cons ca520 (cons ca521 (cons ca639 (cons ca660 (cons ca661 (by simp))))))

private def sa664 : State := ⟨[1048447,144061,131071,12241,11887,191],92,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca664 : ¬ Counterexample sa664 :=
  plan [0] sa664 (by decide +kernel)

private def sa665 : State := ⟨[380383,144061,131071,12241,8191,191],90,380384⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca665 : ¬ Counterexample sa665 :=
  plan [6,0,0,5,6,0,0,6,6,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0] sa665 (by decide +kernel)

private def sa689 : State := ⟨[391711,144061,131071,11887,8191,191],90,391712⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca689 : ¬ Counterexample sa689 :=
  plan [5,0,0,0] sa689 (by decide +kernel)

private def sa517 : State := ⟨[144061,131071,12241,11887,8191,191],85,144062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca517 : ¬ Counterexample sa517 :=
  step sa517 [sa518,sa519,sa664,sa665,sa689] (by decide +kernel) (cons ca518 (cons ca519 (cons ca664 (cons ca665 (cons ca689 (by simp))))))

private def sa502 : State := ⟨[131071,72031,12241,11887,8191,191],84,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca502 : ¬ Counterexample sa502 :=
  step sa502 [sa503,sa504,sa515,sa516,sa517] (by decide +kernel) (cons ca503 (cons ca504 (cons ca515 (cons ca516 (cons ca517 (by simp))))))

private def sa693 : State := ⟨[262111,72031,12241,11887,191],72,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca693 : ¬ Counterexample sa693 :=
  plan [0] sa693 (by decide +kernel)

private def sa694 : State := ⟨[380383,72031,12241,8191,191],72,380384⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca694 : ¬ Counterexample sa694 :=
  plan [0] sa694 (by decide +kernel)

private def sa697 : State := ⟨[524287,131071,97927,72031,11887,8191,191],106,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca697 : ¬ Counterexample sa697 :=
  plan [0] sa697 (by decide +kernel)

private def sa698 : State := ⟨[262111,131071,97927,72031,11887,191],92,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca698 : ¬ Counterexample sa698 :=
  plan [5,4,0,0,6,5,0,4,5,0,4,0,3,0,0,0,0,0,4,0,3,4,0,0,0,4,4,0,3,4,0,0,0] sa698 (by decide +kernel)

private def sa731 : State := ⟨[1048447,131071,97927,72031,11887,191],94,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca731 : ¬ Counterexample sa731 :=
  plan [0] sa731 (by decide +kernel)

private def sa732 : State := ⟨[380383,131071,97927,72031,8191,191],92,380384⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca732 : ¬ Counterexample sa732 :=
  plan [4,5,6,0,0,0,0,0,0,0] sa732 (by decide +kernel)

private def sa742 : State := ⟨[144061,131071,97927,11887,8191,191],88,144062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca742 : ¬ Counterexample sa742 :=
  plan [5,6,0,5,0,0,3,2,0,4,0,0,4,0,3,2,0] sa742 (by decide +kernel)

private def sa696 : State := ⟨[131071,97927,72031,11887,8191,191],87,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca696 : ¬ Counterexample sa696 :=
  step sa696 [sa697,sa698,sa731,sa732,sa742] (by decide +kernel) (cons ca697 (cons ca698 (cons ca731 (cons ca732 (cons ca742 (by simp))))))

private def sa759 : State := ⟨[524287,97927,72031,11887,8191,191],89,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca759 : ¬ Counterexample sa759 :=
  plan [0] sa759 (by decide +kernel)

private def sa760 : State := ⟨[262111,97927,72031,11887,191],75,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca760 : ¬ Counterexample sa760 :=
  plan [5,0,0,0] sa760 (by decide +kernel)

private def sa764 : State := ⟨[380383,97927,72031,8191,191],75,380384⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca764 : ¬ Counterexample sa764 :=
  plan [0] sa764 (by decide +kernel)

private def sa765 : State := ⟨[144061,97927,11887,8191,191],71,144062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca765 : ¬ Counterexample sa765 :=
  plan [6,0,5,0,5,4,0,3,3,0,3,0,0,3,3,2,0,4,5,0,0,0,0] sa765 (by decide +kernel)

private def sa695 : State := ⟨[97927,72031,11887,8191,191],70,97928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca695 : ¬ Counterexample sa695 :=
  step sa695 [sa696,sa759,sa760,sa764,sa765] (by decide +kernel) (cons ca696 (cons ca759 (cons ca760 (cons ca764 (cons ca765 (by simp))))))

private def sa788 : State := ⟨[391711,72031,11887,8191,191],72,391712⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca788 : ¬ Counterexample sa788 :=
  plan [0] sa788 (by decide +kernel)

private def sa789 : State := ⟨[144061,12241,11887,8191,191],68,144062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca789 : ¬ Counterexample sa789 :=
  plan [6,0,6,0,5,0,0,0,0,0,0,0] sa789 (by decide +kernel)

private def sa501 : State := ⟨[72031,12241,11887,8191,191],67,72032⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca501 : ¬ Counterexample sa501 :=
  step sa501 [sa502,sa693,sa694,sa695,sa788,sa789] (by decide +kernel) (cons ca502 (cons ca693 (cons ca694 (cons ca695 (cons ca788 (cons ca789 (by simp)))))))

private def sa801 : State := ⟨[262111,12241,11887,2251,191],67,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca801 : ¬ Counterexample sa801 :=
  plan [0] sa801 (by decide +kernel)

private def sa802 : State := ⟨[97927,11887,8191,2251,191],65,97928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca802 : ¬ Counterexample sa802 :=
  plan [5,5,0,0,0,0,0] sa802 (by decide +kernel)

private def sa499 : State := ⟨[12241,11887,8191,2251,191],62,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca499 : ¬ Counterexample sa499 :=
  step sa499 [sa500,sa501,sa801,sa802] (by decide +kernel) (cons ca500 (cons ca501 (cons ca801 (cons ca802 (by simp)))))

private def sa809 : State := ⟨[16381,11887,6121,2251,191],62,16382⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca809 : ¬ Counterexample sa809 :=
  plan [5,0,0,5,4,0,0,0,4,5,4,0,3,0,0,0,0] sa809 (by decide +kernel)

private def sa826 : State := ⟨[23773,8191,6121,2251,191],62,23774⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca826 : ¬ Counterexample sa826 :=
  plan [0] sa826 (by decide +kernel)

private def sa497 : State := ⟨[11887,8191,6121,2251,191],61,11888⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca497 : ¬ Counterexample sa497 :=
  step sa497 [sa498,sa499,sa809,sa826] (by decide +kernel) (cons ca498 (cons ca499 (cons ca809 (cons ca826 (by simp)))))

private def sa827 : State := ⟨[12241,8191,2251,743,191],58,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca827 : ¬ Counterexample sa827 :=
  plan [6,0,7,0,0,6,0,0,0,0,6,4,0,3,0,0,0,6,3,0,0,3,4,0,4,0,0,3,5,0,4,0,3,0,0,0,0,0] sa827 (by decide +kernel)

private def sa865 : State := ⟨[16381,6121,2251,743,191],58,16382⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca865 : ¬ Counterexample sa865 :=
  plan [0] sa865 (by decide +kernel)

private def sa496 : State := ⟨[8191,6121,2251,743,191],57,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca496 : ¬ Counterexample sa496 :=
  step sa496 [sa497,sa827,sa865] (by decide +kernel) (cons ca497 (cons ca827 (cons ca865 (by simp))))

private def sa866 : State := ⟨[11887,6121,2251,191],48,11888⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca866 : ¬ Counterexample sa866 :=
  plan [4,0,0] sa866 (by decide +kernel)

private def sa869 : State := ⟨[12241,2251,743,191],45,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca869 : ¬ Counterexample sa869 :=
  plan [0] sa869 (by decide +kernel)

private def sa495 : State := ⟨[6121,2251,743,191],44,6122⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca495 : ¬ Counterexample sa495 :=
  step sa495 [sa496,sa866,sa869] (by decide +kernel) (cons ca496 (cons ca866 (cons ca869 (by simp))))

private def sa492 : State := ⟨[3061,2251,743,191],43,3062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca492 : ¬ Counterexample sa492 :=
  step sa492 [sa493,sa494,sa495] (by decide +kernel) (cons ca493 (cons ca494 (cons ca495 (by simp))))

private def sa270 : State := ⟨[2251,1531,743,191],42,2252⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca270 : ¬ Counterexample sa270 :=
  step sa270 [sa271,sa272,sa491,sa492] (by decide +kernel) (cons ca271 (cons ca272 (cons ca491 (cons ca492 (by simp)))))

private def sa870 : State := ⟨[9007,1531,743,191],44,9008⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca870 : ¬ Counterexample sa870 :=
  plan [0] sa870 (by decide +kernel)

private def sa872 : State := ⟨[8191,2971,1531,563,191],55,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca872 : ¬ Counterexample sa872 :=
  plan [0] sa872 (by decide +kernel)

private def sa873 : State := ⟨[9007,2971,1531,191],46,9008⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca873 : ¬ Counterexample sa873 :=
  plan [0] sa873 (by decide +kernel)

private def sa875 : State := ⟨[8191,3061,2971,563,191],56,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca875 : ¬ Counterexample sa875 :=
  plan [0] sa875 (by decide +kernel)

private def sa876 : State := ⟨[9007,3061,2971,191],47,9008⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca876 : ¬ Counterexample sa876 :=
  plan [0] sa876 (by decide +kernel)

private def sa880 : State := ⟨[23767,9007,8191,6121,191],64,23768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca880 : ¬ Counterexample sa880 :=
  plan [0] sa880 (by decide +kernel)

private def sa882 : State := ⟨[23767,12241,9007,8191,191],65,23768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca882 : ¬ Counterexample sa882 :=
  plan [6,0,5,0,0,5,5,0,4,0,3,4,0,4,0,0,0,0,0,0,0] sa882 (by decide +kernel)

private def sa903 : State := ⟨[95071,12241,9007,8191,191],67,95072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca903 : ¬ Counterexample sa903 :=
  plan [0] sa903 (by decide +kernel)

private def sa905 : State := ⟨[131071,16381,12241,9007,2971,191],80,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca905 : ¬ Counterexample sa905 :=
  plan [0] sa905 (by decide +kernel)

private def sa906 : State := ⟨[23767,16381,12241,9007,191],66,23768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca906 : ¬ Counterexample sa906 :=
  plan [6,4,0,4,0,0,0,4,3,4,0,0,0,0] sa906 (by decide +kernel)

private def sa920 : State := ⟨[95071,16381,12241,9007,191],68,95072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca920 : ¬ Counterexample sa920 :=
  plan [0] sa920 (by decide +kernel)

private def sa921 : State := ⟨[18013,16381,12241,2971,191],64,18014⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca921 : ¬ Counterexample sa921 :=
  plan [7,5,0,0,4,0,3,0,4,4,0,0,0,0,5,4,4,0,3,0,0,0,4,0,0,0] sa921 (by decide +kernel)

private def sa947 : State := ⟨[24481,16381,9007,2971,191],64,24482⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca947 : ¬ Counterexample sa947 :=
  plan [6,4,0,0,0,5,4,7,0,0,6,0,4,0,0,0,5,0,4,3,0,4,5,0,4,0,3,0,0,0,4,0,0,0,5,0,0,0,0,0,0,0] sa947 (by decide +kernel)

private def sa989 : State := ⟨[97927,16381,9007,2971,191],66,97928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca989 : ¬ Counterexample sa989 :=
  plan [0] sa989 (by decide +kernel)

private def sa904 : State := ⟨[16381,12241,9007,2971,191],63,16382⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca904 : ¬ Counterexample sa904 :=
  step sa904 [sa905,sa906,sa920,sa921,sa947,sa989] (by decide +kernel) (cons ca905 (cons ca906 (cons ca920 (cons ca921 (cons ca947 (cons ca989 (by simp)))))))

private def sa991 : State := ⟨[131071,18013,12241,8191,2971,191],80,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca991 : ¬ Counterexample sa991 :=
  plan [0] sa991 (by decide +kernel)

private def sa994 : State := ⟨[524287,131071,23767,18013,12241,8191,191],102,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca994 : ¬ Counterexample sa994 :=
  plan [0] sa994 (by decide +kernel)

private def sa995 : State := ⟨[262111,131071,23767,18013,12241,191],88,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca995 : ¬ Counterexample sa995 :=
  plan [5,0,5,0,0,0,0] sa995 (by decide +kernel)

private def sa1002 : State := ⟨[391711,131071,23767,18013,8191,191],88,391712⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1002 : ¬ Counterexample sa1002 :=
  plan [0] sa1002 (by decide +kernel)

private def sa1004 : State := ⟨[524287,144103,131071,23767,12241,8191,191],105,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1004 : ¬ Counterexample sa1004 :=
  plan [0] sa1004 (by decide +kernel)

private def sa1005 : State := ⟨[262111,144103,131071,23767,12241,191],91,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1005 : ¬ Counterexample sa1005 :=
  plan [6,5,0,0,0,6,4,0,4,0,3,0,0,3,0,4,0,0,0,5,5,3,0,0,5,4,0,3,0,3,0,0,0,0] sa1005 (by decide +kernel)

private def sa1039 : State := ⟨[1048447,144103,131071,23767,12241,191],93,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1039 : ¬ Counterexample sa1039 :=
  plan [0] sa1039 (by decide +kernel)

private def sa1040 : State := ⟨[391711,144103,131071,23767,8191,191],91,391712⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1040 : ¬ Counterexample sa1040 :=
  plan [5,5,0,5,6,0,5,0,0,0,0,0,0,0,0,0,0] sa1040 (by decide +kernel)

private def sa1057 : State := ⟨[1566847,144103,131071,23767,8191,191],93,1566848⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1057 : ¬ Counterexample sa1057 :=
  plan [0] sa1057 (by decide +kernel)

private def sa1003 : State := ⟨[144103,131071,23767,12241,8191,191],86,144104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1003 : ¬ Counterexample sa1003 :=
  step sa1003 [sa1004,sa1005,sa1039,sa1040,sa1057] (by decide +kernel) (cons ca1004 (cons ca1005 (cons ca1039 (cons ca1040 (cons ca1057 (by simp))))))

private def sa993 : State := ⟨[131071,23767,18013,12241,8191,191],83,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca993 : ¬ Counterexample sa993 :=
  step sa993 [sa994,sa995,sa1002,sa1003] (by decide +kernel) (cons ca994 (cons ca995 (cons ca1002 (cons ca1003 (by simp)))))

private def sa1058 : State := ⟨[524287,23767,18013,12241,8191,191],85,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1058 : ¬ Counterexample sa1058 :=
  plan [0] sa1058 (by decide +kernel)

private def sa1059 : State := ⟨[262111,23767,18013,12241,191],71,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1059 : ¬ Counterexample sa1059 :=
  plan [0] sa1059 (by decide +kernel)

private def sa1060 : State := ⟨[97927,23767,18013,8191,191],69,97928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1060 : ¬ Counterexample sa1060 :=
  plan [6,5,5,5,0,0,0,0,0,5,4,5,0,4,2,3,2,3,0,0,0,3,4,0,3,0,0,0,4,0,0,5,4,0,0,4,3,4,0,3,2,2,0] sa1060 (by decide +kernel)

private def sa1103 : State := ⟨[391711,23767,18013,8191,191],71,391712⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1103 : ¬ Counterexample sa1103 :=
  plan [0] sa1103 (by decide +kernel)

private def sa1104 : State := ⟨[144103,23767,12241,8191,191],69,144104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1104 : ¬ Counterexample sa1104 :=
  plan [5,0,5,0,0,0,0] sa1104 (by decide +kernel)

private def sa1111 : State := ⟨[47533,18013,12241,8191,191],67,47534⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1111 : ¬ Counterexample sa1111 :=
  plan [6,5,3,0,3,0,3,2,4,3,0,0,2,0] sa1111 (by decide +kernel)

private def sa992 : State := ⟨[23767,18013,12241,8191,191],66,23768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca992 : ¬ Counterexample sa992 :=
  step sa992 [sa993,sa1058,sa1059,sa1060,sa1103,sa1104,sa1111] (by decide +kernel) (cons ca993 (cons ca1058 (cons ca1059 (cons ca1060 (cons ca1103 (cons ca1104 (cons ca1111 (by simp))))))))

private def sa1125 : State := ⟨[95071,18013,12241,8191,191],68,95072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1125 : ¬ Counterexample sa1125 :=
  plan [0] sa1125 (by decide +kernel)

private def sa1128 : State := ⟨[524287,131071,24481,18013,8191,2971,191],100,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1128 : ¬ Counterexample sa1128 :=
  plan [0] sa1128 (by decide +kernel)

private def sa1129 : State := ⟨[380287,131071,24481,18013,8191,191],88,380288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1129 : ¬ Counterexample sa1129 :=
  plan [0] sa1129 (by decide +kernel)

private def sa1130 : State := ⟨[262111,131071,24481,18013,2971,191],86,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1130 : ¬ Counterexample sa1130 :=
  plan [0] sa1130 (by decide +kernel)

private def sa1132 : State := ⟨[524287,144103,131071,24481,8191,2971,191],103,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1132 : ¬ Counterexample sa1132 :=
  plan [0] sa1132 (by decide +kernel)

private def sa1133 : State := ⟨[380287,144103,131071,24481,8191,191],91,380288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1133 : ¬ Counterexample sa1133 :=
  plan [4,0,0] sa1133 (by decide +kernel)

private def sa1136 : State := ⟨[262111,144103,131071,24481,2971,191],89,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1136 : ¬ Counterexample sa1136 :=
  plan [6,0,4,4,0,4,0,0,4,6,0,6,5,0,0,4,2,3,2,4,0,4,0,0,5,0,0,6,4,0,0,0,0,0,3,0,0,0,0,0,4,5,0,0,4,0,0,0] sa1136 (by decide +kernel)

private def sa1184 : State := ⟨[1048447,144103,131071,24481,2971,191],91,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1184 : ¬ Counterexample sa1184 :=
  plan [0] sa1184 (by decide +kernel)

private def sa1131 : State := ⟨[144103,131071,24481,8191,2971,191],84,144104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1131 : ¬ Counterexample sa1131 :=
  step sa1131 [sa1132,sa1133,sa1136,sa1184] (by decide +kernel) (cons ca1132 (cons ca1133 (cons ca1136 (cons ca1184 (by simp)))))

private def sa1127 : State := ⟨[131071,24481,18013,8191,2971,191],81,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1127 : ¬ Counterexample sa1127 :=
  step sa1127 [sa1128,sa1129,sa1130,sa1131] (by decide +kernel) (cons ca1128 (cons ca1129 (cons ca1130 (cons ca1131 (by simp)))))

private def sa1185 : State := ⟨[524287,24481,18013,8191,2971,191],83,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1185 : ¬ Counterexample sa1185 :=
  plan [0] sa1185 (by decide +kernel)

private def sa1188 : State := ⟨[524287,131071,95071,24481,18013,8191,191],105,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1188 : ¬ Counterexample sa1188 :=
  plan [5,0,6,6,0,5,0,5,0,0,4,0,4,0,0,0,0,0,0,0,0,0] sa1188 (by decide +kernel)

private def sa1210 : State := ⟨[262111,131071,95071,24481,18013,191],91,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1210 : ¬ Counterexample sa1210 :=
  plan [6,5,0,0,5,0,0,5,4,4,0,4,0,0,6,0,0,0,0,0,4,0,3,0,4,0,0,0,3,0] sa1210 (by decide +kernel)

private def sa1240 : State := ⟨[1048447,131071,95071,24481,18013,191],93,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1240 : ¬ Counterexample sa1240 :=
  plan [0] sa1240 (by decide +kernel)

private def sa1241 : State := ⟨[144103,131071,95071,24481,8191,191],89,144104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1241 : ¬ Counterexample sa1241 :=
  plan [6,3,2,4,0,3,0,3,0,5,0,6,3,3,0,0,6,4,5,0,3,0,0,0,4,3,0,0,3,0,0,0,4,3,0,0] sa1241 (by decide +kernel)

private def sa1277 : State := ⟨[760567,131071,24481,18013,8191,191],89,760568⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1277 : ¬ Counterexample sa1277 :=
  plan [0] sa1277 (by decide +kernel)

private def sa1187 : State := ⟨[131071,95071,24481,18013,8191,191],86,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1187 : ¬ Counterexample sa1187 :=
  step sa1187 [sa1188,sa1210,sa1240,sa1241,sa1277] (by decide +kernel) (cons ca1188 (cons ca1210 (cons ca1240 (cons ca1241 (cons ca1277 (by simp))))))

private def sa1278 : State := ⟨[524287,95071,24481,18013,8191,191],88,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1278 : ¬ Counterexample sa1278 :=
  plan [0] sa1278 (by decide +kernel)

private def sa1279 : State := ⟨[262111,95071,24481,18013,191],74,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1279 : ¬ Counterexample sa1279 :=
  plan [5,0,0,0] sa1279 (by decide +kernel)

private def sa1284 : State := ⟨[524287,144103,95071,24481,8191,191],91,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1284 : ¬ Counterexample sa1284 :=
  plan [5,0,5,5,4,0,0,0,0,0,0,0] sa1284 (by decide +kernel)

private def sa1297 : State := ⟨[524287,262111,144103,95071,24481,191],96,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1297 : ¬ Counterexample sa1297 :=
  plan [4,6,0,0,0,4,3,0,0,3,0] sa1297 (by decide +kernel)

private def sa1308 : State := ⟨[760567,262111,144103,24481,191],80,760568⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1308 : ¬ Counterexample sa1308 :=
  plan [0] sa1308 (by decide +kernel)

private def sa1311 : State := ⟨[12534271,524287,524221,144103,95071,191],106,12534272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1311 : ¬ Counterexample sa1311 :=
  plan [4,4,0,0,0] sa1311 (by decide +kernel)

private def sa1316 : State := ⟨[48676351,524287,524221,144103,24481,191],106,48676352⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1316 : ¬ Counterexample sa1316 :=
  plan [3,0] sa1316 (by decide +kernel)

private def sa1318 : State := ⟨[18445183,524287,524221,95071,24481,191],104,18445184⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1318 : ¬ Counterexample sa1318 :=
  plan [5,0,6,4,0,4,0,0,0,0,0,0] sa1318 (by decide +kernel)

private def sa1330 : State := ⟨[16777183,524221,144103,95071,24481,191],102,16777184⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1330 : ¬ Counterexample sa1330 :=
  plan [6,0,7,6,0,4,0,0,0,5,0,2,4,3,0,0,0,6,0,0,0,6,0,3,0,5,0,0,4,2,0,4,0,4,0,0,0,5,0,0,0,0,0] sa1330 (by decide +kernel)

private def sa1310 : State := ⟨[524287,524221,144103,95071,24481,191],97,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1310 : ¬ Counterexample sa1310 :=
  step sa1310 [sa1311,sa1316,sa1318,sa1330] (by decide +kernel) (cons ca1311 (cons ca1316 (cons ca1318 (cons ca1330 (by simp)))))

private def sa1373 : State := ⟨[760567,524221,144103,24481,191],81,760568⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1373 : ¬ Counterexample sa1373 :=
  plan [5,0,0,5,0,0,0] sa1373 (by decide +kernel)

private def sa1309 : State := ⟨[524221,144103,95071,24481,191],78,524222⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1309 : ¬ Counterexample sa1309 :=
  step sa1309 [sa1310,sa1373] (by decide +kernel) (cons ca1310 (cons ca1373 (by simp)))

private def sa1296 : State := ⟨[262111,144103,95071,24481,191],77,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1296 : ¬ Counterexample sa1296 :=
  step sa1296 [sa1297,sa1308,sa1309] (by decide +kernel) (cons ca1297 (cons ca1308 (cons ca1309 (by simp))))

private def sa1380 : State := ⟨[1048447,144103,95071,24481,191],79,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1380 : ¬ Counterexample sa1380 :=
  plan [0] sa1380 (by decide +kernel)

private def sa1381 : State := ⟨[760567,144103,24481,8191,191],75,760568⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1381 : ¬ Counterexample sa1381 :=
  plan [0] sa1381 (by decide +kernel)

private def sa1283 : State := ⟨[144103,95071,24481,8191,191],72,144104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1283 : ¬ Counterexample sa1283 :=
  step sa1283 [sa1284,sa1296,sa1380,sa1381] (by decide +kernel) (cons ca1284 (cons ca1296 (cons ca1380 (cons ca1381 (by simp)))))

private def sa1382 : State := ⟨[760567,24481,18013,8191,191],72,760568⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1382 : ¬ Counterexample sa1382 :=
  plan [0] sa1382 (by decide +kernel)

private def sa1186 : State := ⟨[95071,24481,18013,8191,191],69,95072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1186 : ¬ Counterexample sa1186 :=
  step sa1186 [sa1187,sa1278,sa1279,sa1283,sa1382] (by decide +kernel) (cons ca1187 (cons ca1278 (cons ca1279 (cons ca1283 (cons ca1382 (by simp))))))

private def sa1383 : State := ⟨[380287,24481,18013,8191,191],71,380288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1383 : ¬ Counterexample sa1383 :=
  plan [0] sa1383 (by decide +kernel)

private def sa1384 : State := ⟨[262111,24481,18013,2971,191],69,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1384 : ¬ Counterexample sa1384 :=
  plan [0] sa1384 (by decide +kernel)

private def sa1385 : State := ⟨[144103,24481,8191,2971,191],67,144104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1385 : ¬ Counterexample sa1385 :=
  plan [5,0,0,0] sa1385 (by decide +kernel)

private def sa1126 : State := ⟨[24481,18013,8191,2971,191],64,24482⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1126 : ¬ Counterexample sa1126 :=
  step sa1126 [sa1127,sa1185,sa1186,sa1383,sa1384,sa1385] (by decide +kernel) (cons ca1127 (cons ca1185 (cons ca1186 (cons ca1383 (cons ca1384 (cons ca1385 (by simp)))))))

private def sa1389 : State := ⟨[97927,18013,8191,2971,191],66,97928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1389 : ¬ Counterexample sa1389 :=
  plan [0] sa1389 (by decide +kernel)

private def sa1390 : State := ⟨[144103,12241,8191,2971,191],66,144104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1390 : ¬ Counterexample sa1390 :=
  plan [0] sa1390 (by decide +kernel)

private def sa990 : State := ⟨[18013,12241,8191,2971,191],63,18014⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca990 : ¬ Counterexample sa990 :=
  step sa990 [sa991,sa992,sa1125,sa1126,sa1389,sa1390] (by decide +kernel) (cons ca991 (cons ca992 (cons ca1125 (cons ca1126 (cons ca1389 (cons ca1390 (by simp)))))))

private def sa1391 : State := ⟨[24481,9007,8191,2971,191],63,24482⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1391 : ¬ Counterexample sa1391 :=
  plan [0] sa1391 (by decide +kernel)

private def sa1392 : State := ⟨[97927,9007,8191,2971,191],65,97928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1392 : ¬ Counterexample sa1392 :=
  plan [0] sa1392 (by decide +kernel)

private def sa881 : State := ⟨[12241,9007,8191,2971,191],62,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca881 : ¬ Counterexample sa881 :=
  step sa881 [sa882,sa903,sa904,sa990,sa1391,sa1392] (by decide +kernel) (cons ca882 (cons ca903 (cons ca904 (cons ca990 (cons ca1391 (cons ca1392 (by simp)))))))

private def sa1393 : State := ⟨[16381,9007,6121,2971,191],62,16382⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1393 : ¬ Counterexample sa1393 :=
  plan [5,0,0,6,0,5,0,0,5,5,0,0,4,0,0,0,0,0,0] sa1393 (by decide +kernel)

private def sa1412 : State := ⟨[18013,8191,6121,2971,191],62,18014⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1412 : ¬ Counterexample sa1412 :=
  plan [0] sa1412 (by decide +kernel)

private def sa879 : State := ⟨[9007,8191,6121,2971,191],61,9008⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca879 : ¬ Counterexample sa879 :=
  step sa879 [sa880,sa881,sa1393,sa1412] (by decide +kernel) (cons ca880 (cons ca881 (cons ca1393 (cons ca1412 (by simp)))))

private def sa1413 : State := ⟨[23767,8191,6121,563,191],60,23768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1413 : ¬ Counterexample sa1413 :=
  plan [0] sa1413 (by decide +kernel)

private def sa1414 : State := ⟨[12241,8191,2971,563,191],58,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1414 : ¬ Counterexample sa1414 :=
  plan [0] sa1414 (by decide +kernel)

private def sa1415 : State := ⟨[16381,6121,2971,563,191],58,16382⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1415 : ¬ Counterexample sa1415 :=
  plan [0] sa1415 (by decide +kernel)

private def sa878 : State := ⟨[8191,6121,2971,563,191],57,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca878 : ¬ Counterexample sa878 :=
  step sa878 [sa879,sa1413,sa1414,sa1415] (by decide +kernel) (cons ca879 (cons ca1413 (cons ca1414 (cons ca1415 (by simp)))))

private def sa1416 : State := ⟨[9007,6121,2971,191],48,9008⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1416 : ¬ Counterexample sa1416 :=
  plan [5,0,0,0] sa1416 (by decide +kernel)

private def sa1420 : State := ⟨[23767,6121,563,191],47,23768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1420 : ¬ Counterexample sa1420 :=
  plan [0] sa1420 (by decide +kernel)

private def sa1421 : State := ⟨[12241,2971,563,191],45,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1421 : ¬ Counterexample sa1421 :=
  plan [0] sa1421 (by decide +kernel)

private def sa877 : State := ⟨[6121,2971,563,191],44,6122⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca877 : ¬ Counterexample sa877 :=
  step sa877 [sa878,sa1416,sa1420,sa1421] (by decide +kernel) (cons ca878 (cons ca1416 (cons ca1420 (cons ca1421 (by simp)))))

private def sa874 : State := ⟨[3061,2971,563,191],43,3062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca874 : ¬ Counterexample sa874 :=
  step sa874 [sa875,sa876,sa877] (by decide +kernel) (cons ca875 (cons ca876 (cons ca877 (by simp))))

private def sa871 : State := ⟨[2971,1531,563,191],42,2972⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca871 : ¬ Counterexample sa871 :=
  step sa871 [sa872,sa873,sa874] (by decide +kernel) (cons ca872 (cons ca873 (cons ca874 (by simp))))

private def sa1422 : State := ⟨[3061,743,563,191],41,3062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1422 : ¬ Counterexample sa1422 :=
  plan [6,0,0,0,6,0,0,0,0] sa1422 (by decide +kernel)

private def sa268 : State := ⟨[1531,743,563,191],40,1532⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca268 : ¬ Counterexample sa268 :=
  step sa268 [sa269,sa270,sa870,sa871,sa1422] (by decide +kernel) (cons ca269 (cons ca270 (cons ca870 (cons ca871 (cons ca1422 (by simp))))))

private def sa1431 : State := ⟨[2251,743,383,191],40,2252⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1431 : ¬ Counterexample sa1431 :=
  plan [0] sa1431 (by decide +kernel)

private def sa1432 : State := ⟨[2971,563,383,191],40,2972⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1432 : ¬ Counterexample sa1432 :=
  plan [0] sa1432 (by decide +kernel)

private def sa267 : State := ⟨[743,563,383,191],38,744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca267 : ¬ Counterexample sa267 :=
  step sa267 [sa268,sa1431,sa1432] (by decide +kernel) (cons ca268 (cons ca1431 (cons ca1432 (by simp))))

private def sa1433 : State := ⟨[1487,563,383,191],39,1488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1433 : ¬ Counterexample sa1433 :=
  plan [0] sa1433 (by decide +kernel)

private def sa1434 : State := ⟨[1531,563,191,3,31],37,1532⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1434 : ¬ Counterexample sa1434 :=
  plan [6,0,0,6,0,0,0,0,0] sa1434 (by decide +kernel)

private def sa1443 : State := ⟨[2297,563,191,31],36,2298⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1443 : ¬ Counterexample sa1443 :=
  plan [0] sa1443 (by decide +kernel)

private def sa1444 : State := ⟨[2251,383,191,3,31],37,2252⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1444 : ¬ Counterexample sa1444 :=
  plan [0] sa1444 (by decide +kernel)

private def sa107 : State := ⟨[563,383,191,3,31],35,564⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca107 : ¬ Counterexample sa107 :=
  step sa107 [sa108,sa266,sa267,sa1433,sa1434,sa1443,sa1444] (by decide +kernel) (cons ca108 (cons ca266 (cons ca267 (cons ca1433 (cons ca1434 (cons ca1443 (cons ca1444 (by simp))))))))

private def sa1447 : State := ⟨[4583,751,743,383],43,4584⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1447 : ¬ Counterexample sa1447 :=
  plan [0] sa1447 (by decide +kernel)

private def sa1449 : State := ⟨[8191,1531,751,743,191,3],55,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1449 : ¬ Counterexample sa1449 :=
  plan [0] sa1449 (by decide +kernel)

private def sa1450 : State := ⟨[6143,1531,751,743,191],53,6144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1450 : ¬ Counterexample sa1450 :=
  plan [0] sa1450 (by decide +kernel)

private def sa1451 : State := ⟨[4583,1531,751,743],45,4584⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1451 : ¬ Counterexample sa1451 :=
  plan [0] sa1451 (by decide +kernel)

private def sa1452 : State := ⟨[2971,1531,751,191,3],44,2972⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1452 : ¬ Counterexample sa1452 :=
  plan [8,0,0,0,0,0,8,0,0,5,0,4,0,5,0,0,0,0,5,0,0,5,5,0,0,0,6,0,0,0,0,0,0,6,0,0,0,0] sa1452 (by decide +kernel)

private def sa1490 : State := ⟨[4457,1531,751,191],43,4458⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1490 : ¬ Counterexample sa1490 :=
  plan [0] sa1490 (by decide +kernel)

private def sa1491 : State := ⟨[6007,1531,743,191,3],45,6008⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1491 : ¬ Counterexample sa1491 :=
  plan [0] sa1491 (by decide +kernel)

private def sa1492 : State := ⟨[3061,751,743,191,3],43,3062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1492 : ¬ Counterexample sa1492 :=
  plan [9,0,0,0,0,0,0,0] sa1492 (by decide +kernel)

private def sa1448 : State := ⟨[1531,751,743,191,3],42,1532⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1448 : ¬ Counterexample sa1448 :=
  step sa1448 [sa1449,sa1450,sa1451,sa1452,sa1490,sa1491,sa1492] (by decide +kernel) (cons ca1449 (cons ca1450 (cons ca1451 (cons ca1452 (cons ca1490 (cons ca1491 (cons ca1492 (by simp))))))))

private def sa1500 : State := ⟨[2297,751,743,191],41,2298⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1500 : ¬ Counterexample sa1500 :=
  plan [0] sa1500 (by decide +kernel)

private def sa1501 : State := ⟨[2971,751,383,191,3],42,2972⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1501 : ¬ Counterexample sa1501 :=
  plan [0] sa1501 (by decide +kernel)

private def sa1502 : State := ⟨[4457,751,383,191],41,4458⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1502 : ¬ Counterexample sa1502 :=
  plan [0] sa1502 (by decide +kernel)

private def sa1446 : State := ⟨[751,743,383,191,3],40,752⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1446 : ¬ Counterexample sa1446 :=
  step sa1446 [sa1447,sa1448,sa1500,sa1501,sa1502] (by decide +kernel) (cons ca1447 (cons ca1448 (cons ca1500 (cons ca1501 (cons ca1502 (by simp))))))

private def sa1503 : State := ⟨[1531,743,191,3,47],38,1532⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1503 : ¬ Counterexample sa1503 :=
  plan [6,0,0,0,0] sa1503 (by decide +kernel)

private def sa1508 : State := ⟨[2297,743,191,47],37,2298⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1508 : ¬ Counterexample sa1508 :=
  plan [0] sa1508 (by decide +kernel)

private def sa1509 : State := ⟨[2971,383,191,3,47],38,2972⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1509 : ¬ Counterexample sa1509 :=
  plan [0] sa1509 (by decide +kernel)

private def sa1445 : State := ⟨[743,383,191,3,47],36,744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1445 : ¬ Counterexample sa1445 :=
  step sa1445 [sa1446,sa1503,sa1508,sa1509] (by decide +kernel) (cons ca1446 (cons ca1503 (cons ca1508 (cons ca1509 (by simp)))))

private def sa1510 : State := ⟨[1487,383,191,3,47],37,1488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1510 : ¬ Counterexample sa1510 :=
  plan [0] sa1510 (by decide +kernel)

private def sa1511 : State := ⟨[1151,383,191,31,47],40,1152⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1511 : ¬ Counterexample sa1511 :=
  plan [0] sa1511 (by decide +kernel)

private def sa1512 : State := ⟨[557,383,191,47],34,558⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1512 : ¬ Counterexample sa1512 :=
  plan [4,0,0] sa1512 (by decide +kernel)

private def sa1515 : State := ⟨[1531,191,3,3,31,47],35,1532⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1515 : ¬ Counterexample sa1515 :=
  plan [0] sa1515 (by decide +kernel)

private def sa1516 : State := ⟨[2297,191,3,31,47],34,2298⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1516 : ¬ Counterexample sa1516 :=
  plan [0] sa1516 (by decide +kernel)

private def sa10 : State := ⟨[383,191,3,3,31,47],33,384⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca10 : ¬ Counterexample sa10 :=
  step sa10 [sa11,sa101,sa107,sa1445,sa1510,sa1511,sa1512,sa1515,sa1516] (by decide +kernel) (cons ca11 (cons ca101 (cons ca107 (cons ca1445 (cons ca1510 (cons ca1511 (cons ca1512 (cons ca1515 (cons ca1516 (by simp))))))))))

private def sa1518 : State := ⟨[991,281,191,3,3],32,992⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1518 : ¬ Counterexample sa1518 :=
  plan [5,0,5,0,0,0,0] sa1518 (by decide +kernel)

private def sa1526 : State := ⟨[8191,383,281,191,3,31],47,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1526 : ¬ Counterexample sa1526 :=
  plan [0] sa1526 (by decide +kernel)

private def sa1528 : State := ⟨[8191,991,383,281,191,3],52,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1528 : ¬ Counterexample sa1528 :=
  plan [6,0,0,0,5,0,0,0] sa1528 (by decide +kernel)

private def sa1537 : State := ⟨[8191,6143,991,383,281,191],63,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1537 : ¬ Counterexample sa1537 :=
  plan [0] sa1537 (by decide +kernel)

private def sa1540 : State := ⟨[131071,8191,7927,6143,383,281,191],83,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1540 : ¬ Counterexample sa1540 :=
  plan [0] sa1540 (by decide +kernel)

private def sa1541 : State := ⟨[98047,8191,7927,6143,281,191],74,98048⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1541 : ¬ Counterexample sa1541 :=
  plan [0] sa1541 (by decide +kernel)

private def sa1543 : State := ⟨[131071,24571,8191,7927,383,281,191],85,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1543 : ¬ Counterexample sa1543 :=
  plan [7,0,0,7,0,6,0,0,0,5,0,0,0,0,0,5,5,0,0,0,0,0,0,0] sa1543 (by decide +kernel)

private def sa1567 : State := ⟨[524287,24571,8191,7927,383,281,191],87,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1567 : ¬ Counterexample sa1567 :=
  plan [0] sa1567 (by decide +kernel)

private def sa1568 : State := ⟨[429367,24571,8191,7927,383],71,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1568 : ¬ Counterexample sa1568 :=
  plan [0] sa1568 (by decide +kernel)

private def sa1571 : State := ⟨[524287,131071,98047,24571,8191,7927,281,191],112,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1571 : ¬ Counterexample sa1571 :=
  plan [6,5,0,4,2,3,3,0,3,0,5,5,4,0,0,0,4,5,0,6,0,0,0,5,0,0,3,0,4,0,2,0,0,3,3,0,0,3,0] sa1571 (by decide +kernel)

private def sa1610 : State := ⟨[429367,131071,98047,24571,8191,7927],96,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1610 : ¬ Counterexample sa1610 :=
  plan [6,4,0,0,0,4,3,0,0,0] sa1610 (by decide +kernel)

private def sa1620 : State := ⟨[262111,131071,98047,24571,7927,281,191],98,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1620 : ¬ Counterexample sa1620 :=
  plan [3,2] sa1620 (by decide +kernel)

private def sa1622 : State := ⟨[1048447,131071,98047,24571,7927,281,191],100,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1622 : ¬ Counterexample sa1622 :=
  plan [0] sa1622 (by decide +kernel)

private def sa1623 : State := ⟨[786271,131071,98047,8191,7927,281,191],98,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1623 : ¬ Counterexample sa1623 :=
  plan [4,4,0,0,0] sa1623 (by decide +kernel)

private def sa1570 : State := ⟨[131071,98047,24571,8191,7927,281,191],93,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1570 : ¬ Counterexample sa1570 :=
  step sa1570 [sa1571,sa1610,sa1620,sa1622,sa1623] (by decide +kernel) (cons ca1571 (cons ca1610 (cons ca1620 (cons ca1622 (cons ca1623 (by simp))))))

private def sa1628 : State := ⟨[524287,98047,24571,8191,7927,281,191],95,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1628 : ¬ Counterexample sa1628 :=
  plan [0] sa1628 (by decide +kernel)

private def sa1629 : State := ⟨[429367,98047,24571,8191,7927],79,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1629 : ¬ Counterexample sa1629 :=
  plan [0] sa1629 (by decide +kernel)

private def sa1630 : State := ⟨[262111,98047,24571,7927,281,191],81,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1630 : ¬ Counterexample sa1630 :=
  plan [6,4,0,0,5,0,0,4,4,0,0,0,0,4,4,3,0,0,0] sa1630 (by decide +kernel)

private def sa1649 : State := ⟨[1048447,98047,24571,7927,281,191],83,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1649 : ¬ Counterexample sa1649 :=
  plan [0] sa1649 (by decide +kernel)

private def sa1650 : State := ⟨[786271,98047,8191,7927,281,191],81,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1650 : ¬ Counterexample sa1650 :=
  plan [0] sa1650 (by decide +kernel)

private def sa1569 : State := ⟨[98047,24571,8191,7927,281,191],76,98048⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1569 : ¬ Counterexample sa1569 :=
  step sa1569 [sa1570,sa1628,sa1629,sa1630,sa1649,sa1650] (by decide +kernel) (cons ca1570 (cons ca1628 (cons ca1629 (cons ca1630 (cons ca1649 (cons ca1650 (by simp)))))))

private def sa1651 : State := ⟨[262111,24571,7927,383,281,191],73,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1651 : ¬ Counterexample sa1651 :=
  plan [6,0,0,0,0] sa1651 (by decide +kernel)

private def sa1542 : State := ⟨[24571,8191,7927,383,281,191],68,24572⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1542 : ¬ Counterexample sa1542 :=
  step sa1542 [sa1543,sa1567,sa1568,sa1569,sa1651] (by decide +kernel) (cons ca1543 (cons ca1567 (cons ca1568 (cons ca1569 (cons ca1651 (by simp))))))

private def sa1656 : State := ⟨[16381,7927,6143,383,281,191],67,16382⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1656 : ¬ Counterexample sa1656 :=
  plan [7,7,0,0,4,0,3,0,0,0,7,5,0,2,3,2,4,2,0,0,3,0,0,3,2,2,0] sa1656 (by decide +kernel)

private def sa1539 : State := ⟨[8191,7927,6143,383,281,191],66,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1539 : ¬ Counterexample sa1539 :=
  step sa1539 [sa1540,sa1541,sa1542,sa1656] (by decide +kernel) (cons ca1540 (cons ca1541 (cons ca1542 (cons ca1656 (by simp)))))

private def sa1683 : State := ⟨[24571,7927,383,281,191],55,24572⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1683 : ¬ Counterexample sa1683 :=
  plan [0] sa1683 (by decide +kernel)

private def sa1538 : State := ⟨[7927,6143,383,281,191],53,7928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1538 : ¬ Counterexample sa1538 :=
  step sa1538 [sa1539,sa1683] (by decide +kernel) (cons ca1539 (cons ca1683 (by simp)))

private def sa1684 : State := ⟨[24571,991,383,281,191],52,24572⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1684 : ¬ Counterexample sa1684 :=
  plan [0] sa1684 (by decide +kernel)

private def sa1536 : State := ⟨[6143,991,383,281,191],50,6144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1536 : ¬ Counterexample sa1536 :=
  step sa1536 [sa1537,sa1538,sa1684] (by decide +kernel) (cons ca1537 (cons ca1538 (cons ca1684 (by simp))))

private def sa1686 : State := ⟨[8191,4583,991,383,281],55,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1686 : ¬ Counterexample sa1686 :=
  plan [0] sa1686 (by decide +kernel)

private def sa1689 : State := ⟨[131071,8191,7927,4583,383,281],75,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1689 : ¬ Counterexample sa1689 :=
  plan [6,0,0,0,7,4,4,0,0,0,4,5,0,4,0,3,0,0,3,0,5,5,0,3,0,0,0,4,0,0,0,0] sa1689 (by decide +kernel)

private def sa1721 : State := ⟨[524287,8191,7927,4583,383,281],77,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1721 : ¬ Counterexample sa1721 :=
  plan [5,0,0,0] sa1721 (by decide +kernel)

private def sa1725 : State := ⟨[1568767,8191,7927,4583,281],70,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1725 : ¬ Counterexample sa1725 :=
  plan [0] sa1725 (by decide +kernel)

private def sa1726 : State := ⟨[293311,8191,7927,383,281],64,293312⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1726 : ¬ Counterexample sa1726 :=
  plan [5,5,0,5,3,3,0,4,3,0,3,0,0,3,0,0,0] sa1726 (by decide +kernel)

private def sa1743 : State := ⟨[262111,7927,4583,383,281],63,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1743 : ¬ Counterexample sa1743 :=
  plan [6,4,0,4,4,0,0,0,0,3,3,0,4,6,0,0,0,0,0] sa1743 (by decide +kernel)

private def sa1762 : State := ⟨[1048447,7927,4583,383,281],65,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1762 : ¬ Counterexample sa1762 :=
  plan [0] sa1762 (by decide +kernel)

private def sa1688 : State := ⟨[8191,7927,4583,383,281],58,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1688 : ¬ Counterexample sa1688 :=
  step sa1688 [sa1689,sa1721,sa1725,sa1726,sa1743,sa1762] (by decide +kernel) (cons ca1689 (cons ca1721 (cons ca1725 (cons ca1726 (cons ca1743 (cons ca1762 (by simp)))))))

private def sa1763 : State := ⟨[73327,7927,383,281],49,73328⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1763 : ¬ Counterexample sa1763 :=
  plan [0] sa1763 (by decide +kernel)

private def sa1687 : State := ⟨[7927,4583,383,281],45,7928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1687 : ¬ Counterexample sa1687 :=
  step sa1687 [sa1688,sa1763] (by decide +kernel) (cons ca1688 (cons ca1763 (by simp)))

private def sa1685 : State := ⟨[4583,991,383,281],42,4584⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1685 : ¬ Counterexample sa1685 :=
  step sa1685 [sa1686,sa1687] (by decide +kernel) (cons ca1686 (cons ca1687 (by simp)))

private def sa1764 : State := ⟨[3371,991,383,191],41,3372⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1764 : ¬ Counterexample sa1764 :=
  plan [4,4,0,0,4,0,0] sa1764 (by decide +kernel)

private def sa1771 : State := ⟨[13487,991,383,191],43,13488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1771 : ¬ Counterexample sa1771 :=
  plan [0] sa1771 (by decide +kernel)

private def sa1772 : State := ⟨[2297,991,281,191],40,2298⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1772 : ¬ Counterexample sa1772 :=
  plan [3,0] sa1772 (by decide +kernel)

private def sa1774 : State := ⟨[7927,383,281,191,3],42,7928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1774 : ¬ Counterexample sa1774 :=
  plan [6,7,0,0,0,0,5,0,0,0,0,0,0] sa1774 (by decide +kernel)

private def sa1527 : State := ⟨[991,383,281,191,3],39,992⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1527 : ¬ Counterexample sa1527 :=
  step sa1527 [sa1528,sa1536,sa1685,sa1764,sa1771,sa1772,sa1774] (by decide +kernel) (cons ca1528 (cons ca1536 (cons ca1685 (cons ca1764 (cons ca1771 (cons ca1772 (cons ca1774 (by simp))))))))

private def sa1787 : State := ⟨[3967,383,281,191,3],41,3968⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1787 : ¬ Counterexample sa1787 :=
  plan [6,0,0,0,0] sa1787 (by decide +kernel)

private def sa1792 : State := ⟨[6143,383,281,191,31],45,6144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1792 : ¬ Counterexample sa1792 :=
  plan [0] sa1792 (by decide +kernel)

private def sa1796 : State := ⟨[524287,131071,8191,743,383,281,191],86,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1796 : ¬ Counterexample sa1796 :=
  plan [7,0,5,6,0,5,0,4,0,0,0,0,0,0,0,0,6,0,0,5,0,0,0,0,0] sa1796 (by decide +kernel)

private def sa1821 : State := ⟨[429367,131071,8191,743,383],70,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1821 : ¬ Counterexample sa1821 :=
  plan [7,7,0,6,6,0,3,0,5,0,0,3,0,0,0,4,0,0,0,0,7,0,0,0,6,4,0,0,0,0,0,0,0,0,0,0,0] sa1821 (by decide +kernel)

private def sa1858 : State := ⟨[1568767,131071,8191,743,281,191],79,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1858 : ¬ Counterexample sa1858 :=
  plan [0] sa1858 (by decide +kernel)

private def sa1861 : State := ⟨[1568767,524287,190207,131071,8191,281,191],106,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1861 : ¬ Counterexample sa1861 :=
  plan [5,6,5,4,2,3,5,0,0,0,0,3,2,4,0,0,0,0,4,0,0,0] sa1861 (by decide +kernel)

private def sa1883 : State := ⟨[1048447,524287,190207,131071,383,281,191],101,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1883 : ¬ Counterexample sa1883 :=
  plan [6,0,0,5,0,5,0,0,0,0,5,5,0,0,0,0,0] sa1883 (by decide +kernel)

private def sa1900 : State := ⟨[4194271,524287,190207,8191,383,281,191],99,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1900 : ¬ Counterexample sa1900 :=
  plan [4,3,0,0] sa1900 (by decide +kernel)

private def sa1904 : State := ⟨[6086623,524287,131071,8191,383,281,191],99,6086624⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1904 : ¬ Counterexample sa1904 :=
  plan [0] sa1904 (by decide +kernel)

private def sa1905 : State := ⟨[1048573,190207,131071,8191,383,281,191],95,1048574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1905 : ¬ Counterexample sa1905 :=
  plan [5,5,0,0,0,0,6,0,0,5,0,0,0,0] sa1905 (by decide +kernel)

private def sa1860 : State := ⟨[524287,190207,131071,8191,383,281,191],94,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1860 : ¬ Counterexample sa1860 :=
  step sa1860 [sa1861,sa1883,sa1900,sa1904,sa1905] (by decide +kernel) (cons ca1861 (cons ca1883 (cons ca1900 (cons ca1904 (cons ca1905 (by simp))))))

private def sa1919 : State := ⟨[429367,190207,131071,8191,383],78,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1919 : ¬ Counterexample sa1919 :=
  plan [5,5,0,0,0,4,0,4,0,0,0] sa1919 (by decide +kernel)

private def sa1930 : State := ⟨[1568767,190207,131071,8191,281,191],87,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1930 : ¬ Counterexample sa1930 :=
  plan [0] sa1930 (by decide +kernel)

private def sa1931 : State := ⟨[1048447,190207,131071,383,281,191],82,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1931 : ¬ Counterexample sa1931 :=
  plan [6,5,0,0,4,0,0,0,0,4,0,0] sa1931 (by decide +kernel)

private def sa1943 : State := ⟨[4194271,190207,8191,383,281,191],80,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1943 : ¬ Counterexample sa1943 :=
  plan [0] sa1943 (by decide +kernel)

private def sa1859 : State := ⟨[190207,131071,8191,383,281,191],75,190208⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1859 : ¬ Counterexample sa1859 :=
  step sa1859 [sa1860,sa1919,sa1930,sa1931,sa1943] (by decide +kernel) (cons ca1860 (cons ca1919 (cons ca1930 (cons ca1931 (cons ca1943 (by simp))))))

private def sa1944 : State := ⟨[569137,131071,8191,281,191],68,569138⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1944 : ¬ Counterexample sa1944 :=
  plan [4,0,0] sa1944 (by decide +kernel)

private def sa1948 : State := ⟨[524287,262111,131071,743,383,281,191],91,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1948 : ¬ Counterexample sa1948 :=
  plan [7,3,0,4,3,0,0,0,0,5,3,2,0,0] sa1948 (by decide +kernel)

private def sa1962 : State := ⟨[429367,262111,131071,743,383],75,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1962 : ¬ Counterexample sa1962 :=
  plan [8,6,0,0,5,0,0,6,3,4,5,0,2,0,0,3,3,0,2,5,0,0,0,0,0,3,0,0,0,5,0,0,4,0,5,3,2,3,3,2,0] sa1962 (by decide +kernel)

private def sa2003 : State := ⟨[1568767,262111,131071,743,281,191],84,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2003 : ¬ Counterexample sa2003 :=
  plan [0] sa2003 (by decide +kernel)

private def sa2004 : State := ⟨[569137,262111,131071,281,191],73,569138⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2004 : ¬ Counterexample sa2004 :=
  plan [4,0,3,0] sa2004 (by decide +kernel)

private def sa2008 : State := ⟨[2276551,262111,131071,281,191],75,2276552⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2008 : ¬ Counterexample sa2008 :=
  plan [0] sa2008 (by decide +kernel)

private def sa2009 : State := ⟨[524221,131071,743,383,281,191],73,524222⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2009 : ¬ Counterexample sa2009 :=
  plan [7,7,4,3,0,4,6,0,0,0,0,0,0,4,4,0,0,0,6,0,0,0,0,0,3,0,3,0,0,0] sa2009 (by decide +kernel)

private def sa1947 : State := ⟨[262111,131071,743,383,281,191],72,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1947 : ¬ Counterexample sa1947 :=
  step sa1947 [sa1948,sa1962,sa2003,sa2004,sa2008,sa2009] (by decide +kernel) (cons ca1948 (cons ca1962 (cons ca2003 (cons ca2004 (cons ca2008 (cons ca2009 (by simp)))))))

private def sa2039 : State := ⟨[1048447,131071,743,383,281,191],74,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2039 : ¬ Counterexample sa2039 :=
  plan [0] sa2039 (by decide +kernel)

private def sa1795 : State := ⟨[131071,8191,743,383,281,191],67,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1795 : ¬ Counterexample sa1795 :=
  step sa1795 [sa1796,sa1821,sa1858,sa1859,sa1944,sa1947,sa2039] (by decide +kernel) (cons ca1796 (cons ca1821 (cons ca1858 (cons ca1859 (cons ca1944 (cons ca1947 (cons ca2039 (by simp))))))))

private def sa2040 : State := ⟨[524287,8191,743,383,281,191],69,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2040 : ¬ Counterexample sa2040 :=
  plan [0] sa2040 (by decide +kernel)

private def sa2041 : State := ⟨[429367,8191,743,383],53,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2041 : ¬ Counterexample sa2041 :=
  plan [0] sa2041 (by decide +kernel)

private def sa2042 : State := ⟨[98047,8191,743,281,191],58,98048⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2042 : ¬ Counterexample sa2042 :=
  plan [7,4,4,3,2,0,2,4,4,4,0,3,2,2,0,3,2,4,3,3,0,4,2,0,0] sa2042 (by decide +kernel)

private def sa2067 : State := ⟨[190207,8191,383,281,191],58,190208⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2067 : ¬ Counterexample sa2067 :=
  plan [6,5,0,0,0,0,6,4,0,0,5,4,0,0,0,4,5,5,0,0,0,0,0,0,0,4,4,0,4,3,0,0,0,0] sa2067 (by decide +kernel)

private def sa2101 : State := ⟨[569137,8191,281,191],51,569138⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2101 : ¬ Counterexample sa2101 :=
  plan [0] sa2101 (by decide +kernel)

private def sa2102 : State := ⟨[262111,743,383,281,191],55,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2102 : ¬ Counterexample sa2102 :=
  plan [6,0,5,0,0,0,0,4,5,0,0,0,0] sa2102 (by decide +kernel)

private def sa1794 : State := ⟨[8191,743,383,281,191],50,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1794 : ¬ Counterexample sa1794 :=
  step sa1794 [sa1795,sa2040,sa2041,sa2042,sa2067,sa2101,sa2102] (by decide +kernel) (cons ca1795 (cons ca2040 (cons ca2041 (cons ca2042 (cons ca2067 (cons ca2101 (cons ca2102 (by simp))))))))

private def sa2115 : State := ⟨[11887,383,281,191],41,11888⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2115 : ¬ Counterexample sa2115 :=
  plan [5,0,0,6,6,6,4,0,0,0,0,5,4,3,4,0,0,3,0,3,0,0,5,0,0,0,0,0,0,0,3,0] sa2115 (by decide +kernel)

private def sa1793 : State := ⟨[743,383,281,191],37,744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1793 : ¬ Counterexample sa1793 :=
  step sa1793 [sa1794,sa2115] (by decide +kernel) (cons ca1794 (cons ca2115 (by simp)))

private def sa2148 : State := ⟨[8191,1487,383,281,191],51,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2148 : ¬ Counterexample sa2148 :=
  plan [0] sa2148 (by decide +kernel)

private def sa2151 : State := ⟨[131071,8191,1531,1487,281,191],70,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2151 : ¬ Counterexample sa2151 :=
  plan [7,0,0,0,6,0,0,0,0,0] sa2151 (by decide +kernel)

private def sa2163 : State := ⟨[524287,131071,48991,8191,1487,281,191],94,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2163 : ¬ Counterexample sa2163 :=
  plan [5,4,5,0,0,0,0,4,0,0,0] sa2163 (by decide +kernel)

private def sa2174 : State := ⟨[429367,131071,48991,8191,1487],78,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2174 : ¬ Counterexample sa2174 :=
  plan [4,5,0,0,0,0] sa2174 (by decide +kernel)

private def sa2180 : State := ⟨[568033,131071,48991,8191,281],76,568034⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2180 : ¬ Counterexample sa2180 :=
  plan [0] sa2180 (by decide +kernel)

private def sa2182 : State := ⟨[524287,262111,131071,48991,1487,281,191],99,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2182 : ¬ Counterexample sa2182 :=
  plan [7,0,5,0,0,0,0,0,6,0,0,0,5,0,0,0] sa2182 (by decide +kernel)

private def sa2198 : State := ⟨[429367,262111,131071,48991,1487],83,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2198 : ¬ Counterexample sa2198 :=
  plan [4,0,0] sa2198 (by decide +kernel)

private def sa2201 : State := ⟨[568033,262111,131071,48991,281],81,568034⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2201 : ¬ Counterexample sa2201 :=
  plan [3,0] sa2201 (by decide +kernel)

private def sa2203 : State := ⟨[524221,131071,48991,1487,281,191],81,524222⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2203 : ¬ Counterexample sa2203 :=
  plan [6,6,3,0,6,0,5,0,4,2,5,0,0,0,3,3,0,4,0,3,0,3,0,5,3,0,5,0,3,0,4,3,0,3,0,0,6,5,0,0,0,0,0,0,0,4,0,0,0] sa2203 (by decide +kernel)

private def sa2181 : State := ⟨[262111,131071,48991,1487,281,191],80,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2181 : ¬ Counterexample sa2181 :=
  step sa2181 [sa2182,sa2198,sa2201,sa2203] (by decide +kernel) (cons ca2182 (cons ca2198 (cons ca2201 (cons ca2203 (by simp)))))

private def sa2252 : State := ⟨[1048447,131071,48991,1487,281,191],82,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2252 : ¬ Counterexample sa2252 :=
  plan [0] sa2252 (by decide +kernel)

private def sa2162 : State := ⟨[131071,48991,8191,1487,281,191],75,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2162 : ¬ Counterexample sa2162 :=
  step sa2162 [sa2163,sa2174,sa2180,sa2181,sa2252] (by decide +kernel) (cons ca2163 (cons ca2174 (cons ca2180 (cons ca2181 (cons ca2252 (by simp))))))

private def sa2253 : State := ⟨[524287,48991,8191,1487,281,191],77,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2253 : ¬ Counterexample sa2253 :=
  plan [0] sa2253 (by decide +kernel)

private def sa2254 : State := ⟨[429367,48991,8191,1487],61,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2254 : ¬ Counterexample sa2254 :=
  plan [0] sa2254 (by decide +kernel)

private def sa2255 : State := ⟨[568033,48991,8191,281],59,568034⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2255 : ¬ Counterexample sa2255 :=
  plan [0] sa2255 (by decide +kernel)

private def sa2256 : State := ⟨[262111,48991,1487,281,191],63,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2256 : ¬ Counterexample sa2256 :=
  plan [6,0,0,0,0] sa2256 (by decide +kernel)

private def sa2161 : State := ⟨[48991,8191,1487,281,191],58,48992⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2161 : ¬ Counterexample sa2161 :=
  step sa2161 [sa2162,sa2253,sa2254,sa2255,sa2256] (by decide +kernel) (cons ca2162 (cons ca2253 (cons ca2254 (cons ca2255 (cons ca2256 (by simp))))))

private def sa2261 : State := ⟨[195967,8191,1487,281,191],60,195968⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2261 : ¬ Counterexample sa2261 :=
  plan [0] sa2261 (by decide +kernel)

private def sa2262 : State := ⟨[262111,1531,1487,281,191],58,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2262 : ¬ Counterexample sa2262 :=
  plan [0] sa2262 (by decide +kernel)

private def sa2150 : State := ⟨[8191,1531,1487,281,191],53,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2150 : ¬ Counterexample sa2150 :=
  step sa2150 [sa2151,sa2161,sa2261,sa2262] (by decide +kernel) (cons ca2151 (cons ca2161 (cons ca2261 (cons ca2262 (by simp)))))

private def sa2263 : State := ⟨[48991,1487,281,191],45,48992⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2263 : ¬ Counterexample sa2263 :=
  plan [0] sa2263 (by decide +kernel)

private def sa2149 : State := ⟨[1531,1487,281,191],40,1532⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2149 : ¬ Counterexample sa2149 :=
  step sa2149 [sa2150,sa2263] (by decide +kernel) (cons ca2150 (cons ca2263 (by simp)))

private def sa2147 : State := ⟨[1487,383,281,191],38,1488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2147 : ¬ Counterexample sa2147 :=
  step sa2147 [sa2148,sa2149] (by decide +kernel) (cons ca2148 (cons ca2149 (by simp)))

private def sa2264 : State := ⟨[4583,383,281,31],37,4584⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2264 : ¬ Counterexample sa2264 :=
  plan [0] sa2264 (by decide +kernel)

private def sa2266 : State := ⟨[8191,1123,383,191,3,31],49,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2266 : ¬ Counterexample sa2266 :=
  plan [5,0,0,0] sa2266 (by decide +kernel)

private def sa2271 : State := ⟨[8191,3967,1123,383,191,3],56,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2271 : ¬ Counterexample sa2271 :=
  plan [7,0,0,0,0,7,0,0,0,0,0] sa2271 (by decide +kernel)

private def sa2284 : State := ⟨[131071,8191,6143,3967,1123,383,191],84,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2284 : ¬ Counterexample sa2284 :=
  plan [0] sa2284 (by decide +kernel)

private def sa2285 : State := ⟨[98047,8191,6143,3967,1123,191],75,98048⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2285 : ¬ Counterexample sa2285 :=
  plan [6,0,0,0,0] sa2285 (by decide +kernel)

private def sa2290 : State := ⟨[143743,8191,6143,3967,383,191],74,143744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2290 : ¬ Counterexample sa2290 :=
  plan [0] sa2290 (by decide +kernel)

private def sa2291 : State := ⟨[126943,8191,6143,1123,383,191],72,126944⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2291 : ¬ Counterexample sa2291 :=
  plan [0] sa2291 (by decide +kernel)

private def sa2294 : State := ⟨[524287,131071,24571,8191,3967,1123,383,191],105,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2294 : ¬ Counterexample sa2294 :=
  plan [7,0,0,6,0,0,6,0,0,0,0,0,7,0,0,7,5,0,0,0,0,0,6,6,4,0,4,0,0,0,0,5,0,0,0,4,0,3,0,0,4,0,0,0,0,5,0,0,0,0] sa2294 (by decide +kernel)

private def sa2344 : State := ⟨[1568767,131071,24571,8191,3967,1123,191],98,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2344 : ¬ Counterexample sa2344 :=
  plan [0] sa2344 (by decide +kernel)

private def sa2345 : State := ⟨[143743,131071,24571,8191,3967,383,191],93,143744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2345 : ¬ Counterexample sa2345 :=
  plan [6,6,4,0,3,4,0,3,0,0,0,4,0,0,6,0,4,0,3,0,0,4,4,0,0,0,0,5,0,0,0] sa2345 (by decide +kernel)

private def sa2376 : State := ⟨[2031103,131071,24571,8191,1123,383,191],95,2031104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2376 : ¬ Counterexample sa2376 :=
  plan [0] sa2376 (by decide +kernel)

private def sa2379 : State := ⟨[1568767,524287,262111,131071,24571,3967,1123,191],122,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2379 : ¬ Counterexample sa2379 :=
  plan [6,5,4,0,0,0,0,0,0,0] sa2379 (by decide +kernel)

private def sa2389 : State := ⟨[2031103,524287,262111,131071,24571,1123,383,191],119,2031104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2389 : ¬ Counterexample sa2389 :=
  plan [3,0] sa2389 (by decide +kernel)

private def sa2391 : State := ⟨[8909881,524287,262111,131071,24571,383,191],111,8909882⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2391 : ¬ Counterexample sa2391 :=
  plan [0] sa2391 (by decide +kernel)

private def sa2394 : State := ⟨[219640831,1568767,786271,524287,262111,131071,3967],137,219640832⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2394 : ¬ Counterexample sa2394 :=
  plan [0] sa2394 (by decide +kernel)

private def sa2395 : State := ⟨[12123151,1568767,786271,524287,262111,131071,1123],131,12123152⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2395 : ¬ Counterexample sa2395 :=
  plan [6,4,0,0,8,6,0,0,3,0,4,0,0,0,0,7,0,0,0,6,0,0,0,0,0,0,0,5,6,0,0,0,0,0,0,0] sa2395 (by decide +kernel)

private def sa2431 : State := ⟨[67108351,1568767,786271,524287,262111,3967,1123,191],136,67108352⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2431 : ¬ Counterexample sa2431 :=
  plan [0] sa2431 (by decide +kernel)

private def sa2433 : State := ⟨[588775423,16777183,1568767,786271,262111,131071,3967,191],151,588775424⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2433 : ¬ Counterexample sa2433 :=
  plan [0] sa2433 (by decide +kernel)

private def sa2434 : State := ⟨[219640831,16777183,1568767,786271,262111,131071,3967],142,219640832⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2434 : ¬ Counterexample sa2434 :=
  plan [0] sa2434 (by decide +kernel)

private def sa2435 : State := ⟨[519962623,16777183,1568767,786271,262111,131071,1123,191],149,519962624⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2435 : ¬ Counterexample sa2435 :=
  plan [0] sa2435 (by decide +kernel)

private def sa2436 : State := ⟨[775881727,16777183,1568767,786271,262111,131071,1123],142,775881728⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2436 : ¬ Counterexample sa2436 :=
  plan [0] sa2436 (by decide +kernel)

private def sa2437 : State := ⟨[67108351,16777183,1568767,786271,262111,3967,1123,191],141,67108352⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2437 : ¬ Counterexample sa2437 :=
  plan [8,5,0,0,0,6,0,6,0,0,6,0,5,4,0,3,0,0,0,0,0,0,0,4,0,0,6,0,4,0,0,0,5,0,5,0,0,0,0,0,0,6,0,6,0,0,0,0,0,0] sa2437 (by decide +kernel)

private def sa2487 : State := ⟨[50200543,16777183,786271,262111,131071,3967,1123,191],137,50200544⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2487 : ¬ Counterexample sa2487 :=
  plan [10,0,7,3,0,0,0,4,2,3,2,4,3,0,0,5,0,0,0,6,3,0,5,3,2,3,3,0,2,4,3,0,0,0,4,0,0,0,4,0,0,0] sa2487 (by decide +kernel)

private def sa2432 : State := ⟨[16777183,1568767,786271,262111,131071,3967,1123,191],132,16777184⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2432 : ¬ Counterexample sa2432 :=
  step sa2432 [sa2433,sa2434,sa2435,sa2436,sa2437,sa2487] (by decide +kernel) (cons ca2433 (cons ca2434 (cons ca2435 (cons ca2436 (cons ca2437 (cons ca2487 (by simp)))))))

private def sa2529 : State := ⟨[50200543,786271,524287,262111,131071,3967,1123,191],132,50200544⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2529 : ¬ Counterexample sa2529 :=
  plan [4,0,3,0] sa2529 (by decide +kernel)

private def sa2393 : State := ⟨[1568767,786271,524287,262111,131071,3967,1123,191],127,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2393 : ¬ Counterexample sa2393 :=
  step sa2393 [sa2394,sa2395,sa2431,sa2432,sa2529] (by decide +kernel) (cons ca2394 (cons ca2395 (cons ca2431 (cons ca2432 (cons ca2529 (by simp))))))

private def sa2533 : State := ⟨[25100287,786271,524287,262111,131071,3967,1123,191],131,25100288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2533 : ¬ Counterexample sa2533 :=
  plan [0] sa2533 (by decide +kernel)

private def sa2534 : State := ⟨[2031103,786271,524287,262111,131071,1123,383,191],124,2031104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2534 : ¬ Counterexample sa2534 :=
  plan [6,0,0,5,4,0,0,0,0,6,4,0,0,0,0,5,5,0,0,4,0,5,0,0,0,0,0] sa2534 (by decide +kernel)

private def sa2561 : State := ⟨[12123151,786271,524287,262111,131071,1123,383],119,12123152⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2561 : ¬ Counterexample sa2561 :=
  plan [0] sa2561 (by decide +kernel)

private def sa2562 : State := ⟨[8909881,786271,524287,262111,131071,383,191],116,8909882⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2562 : ¬ Counterexample sa2562 :=
  plan [0] sa2562 (by decide +kernel)

private def sa2563 : State := ⟨[4194271,786271,524287,262111,3967,1123,383,191],120,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2563 : ¬ Counterexample sa2563 :=
  plan [7,0,0,0,0,0] sa2563 (by decide +kernel)

private def sa2569 : State := ⟨[16777183,786271,262111,131071,3967,1123,383,191],120,16777184⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2569 : ¬ Counterexample sa2569 :=
  plan [0] sa2569 (by decide +kernel)

private def sa2392 : State := ⟨[786271,524287,262111,131071,3967,1123,383,191],115,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2392 : ¬ Counterexample sa2392 :=
  step sa2392 [sa2393,sa2533,sa2534,sa2561,sa2562,sa2563,sa2569] (by decide +kernel) (cons ca2393 (cons ca2533 (cons ca2534 (cons ca2561 (cons ca2562 (cons ca2563 (cons ca2569 (by simp))))))))

private def sa2570 : State := ⟨[4194271,524287,262111,24571,3967,1123,383,191],115,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2570 : ¬ Counterexample sa2570 :=
  plan [0] sa2570 (by decide +kernel)

private def sa2571 : State := ⟨[1048573,262111,131071,24571,3967,1123,383,191],111,1048574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2571 : ¬ Counterexample sa2571 :=
  plan [7,5,0,0,6,4,0,3,2,4,2,3,6,3,0,3,2,0,5,3,2,3,2,0,0,3,0,5,0,5,0,4,0,0,0,0,0,0,4,0,0] sa2571 (by decide +kernel)

private def sa2378 : State := ⟨[524287,262111,131071,24571,3967,1123,383,191],110,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2378 : ¬ Counterexample sa2378 :=
  step sa2378 [sa2379,sa2389,sa2391,sa2392,sa2570,sa2571] (by decide +kernel) (cons ca2379 (cons ca2389 (cons ca2391 (cons ca2392 (cons ca2570 (cons ca2571 (by simp)))))))

private def sa2612 : State := ⟨[1568767,262111,131071,24571,3967,1123,191],103,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2612 : ¬ Counterexample sa2612 :=
  plan [0] sa2612 (by decide +kernel)

private def sa2613 : State := ⟨[2031103,262111,131071,24571,1123,383,191],100,2031104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2613 : ¬ Counterexample sa2613 :=
  plan [0] sa2613 (by decide +kernel)

private def sa2614 : State := ⟨[786271,262111,131071,3967,1123,383,191],96,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2614 : ¬ Counterexample sa2614 :=
  plan [5,5,0,0,0,0,0] sa2614 (by decide +kernel)

private def sa2621 : State := ⟨[4194271,262111,24571,3967,1123,383,191],96,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2621 : ¬ Counterexample sa2621 :=
  plan [0] sa2621 (by decide +kernel)

private def sa2625 : State := ⟨[219640831,25100287,524287,524221,131071,24571,3967],137,219640832⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2625 : ¬ Counterexample sa2625 :=
  plan [0] sa2625 (by decide +kernel)

private def sa2626 : State := ⟨[194946313,25100287,524287,524221,131071,1123,191],128,194946314⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2626 : ¬ Counterexample sa2626 :=
  plan [0] sa2626 (by decide +kernel)

private def sa2627 : State := ⟨[67108351,25100287,524287,524221,24571,3967,1123,191],136,67108352⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2627 : ¬ Counterexample sa2627 :=
  plan [8,0,0,0,0,0,0] sa2627 (by decide +kernel)

private def sa2634 : State := ⟨[400504843,25100287,524287,131071,24571,3967,1123],129,400504844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2634 : ¬ Counterexample sa2634 :=
  plan [0] sa2634 (by decide +kernel)

private def sa2636 : State := ⟨[588775423,50200573,524287,524221,131071,24571,3967,191],147,588775424⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2636 : ¬ Counterexample sa2636 :=
  plan [0] sa2636 (by decide +kernel)

private def sa2637 : State := ⟨[219640831,50200573,524287,524221,131071,24571,3967],138,219640832⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2637 : ¬ Counterexample sa2637 :=
  plan [0] sa2637 (by decide +kernel)

private def sa2638 : State := ⟨[519962623,50200573,524287,524221,131071,24571,1123,191],145,519962624⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2638 : ¬ Counterexample sa2638 :=
  plan [0] sa2638 (by decide +kernel)

private def sa2639 : State := ⟨[194946313,50200573,524287,524221,131071,1123,191],129,194946314⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2639 : ¬ Counterexample sa2639 :=
  plan [5,0,0,0] sa2639 (by decide +kernel)

private def sa2643 : State := ⟨[67108351,50200573,524287,524221,24571,3967,1123,191],137,67108352⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2643 : ¬ Counterexample sa2643 :=
  plan [9,0,5,0,0,3,0,5,0,3,0,4,0,3,0,0,7,0,3,0,4,0,0,5,0,0,4,0,2,4,0,3,0,5,0,5,0,0,4,0,0,4,0,0,4,4,0,0,0] sa2643 (by decide +kernel)

private def sa2692 : State := ⟨[400504843,50200573,524287,131071,24571,3967,1123],130,400504844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2692 : ¬ Counterexample sa2692 :=
  plan [0] sa2692 (by decide +kernel)

private def sa2635 : State := ⟨[50200573,524287,524221,131071,24571,3967,1123,191],128,50200574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2635 : ¬ Counterexample sa2635 :=
  step sa2635 [sa2636,sa2637,sa2638,sa2639,sa2643,sa2692] (by decide +kernel) (cons ca2636 (cons ca2637 (cons ca2638 (cons ca2639 (cons ca2643 (cons ca2692 (by simp)))))))

private def sa2624 : State := ⟨[25100287,524287,524221,131071,24571,3967,1123,191],127,25100288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2624 : ¬ Counterexample sa2624 :=
  step sa2624 [sa2625,sa2626,sa2627,sa2634,sa2635] (by decide +kernel) (cons ca2625 (cons ca2626 (cons ca2627 (cons ca2634 (cons ca2635 (by simp))))))

private def sa2693 : State := ⟨[219640831,524287,524221,131071,24571,3967,383],121,219640832⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2693 : ¬ Counterexample sa2693 :=
  plan [0] sa2693 (by decide +kernel)

private def sa2694 : State := ⟨[110107903,524287,524221,131071,24571,3967,191],119,110107904⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2694 : ¬ Counterexample sa2694 :=
  plan [0] sa2694 (by decide +kernel)

private def sa2695 : State := ⟨[12123151,524287,524221,131071,24571,1123,383],115,12123152⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2695 : ¬ Counterexample sa2695 :=
  plan [4,0,4,4,0,0,0] sa2695 (by decide +kernel)

private def sa2702 : State := ⟨[194946313,524287,524221,131071,1123,383,191],112,194946314⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2702 : ¬ Counterexample sa2702 :=
  plan [0] sa2702 (by decide +kernel)

private def sa2703 : State := ⟨[67108351,524287,524221,24571,3967,1123,383,191],120,67108352⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2703 : ¬ Counterexample sa2703 :=
  plan [5,0,0,0] sa2703 (by decide +kernel)

private def sa2707 : State := ⟨[200800771,524287,524221,24571,3967,1123,191],113,200800772⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2707 : ¬ Counterexample sa2707 :=
  plan [0] sa2707 (by decide +kernel)

private def sa2709 : State := ⟨[588775423,16777183,524221,131071,24571,3967,383,191],135,588775424⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2709 : ¬ Counterexample sa2709 :=
  plan [0] sa2709 (by decide +kernel)

private def sa2710 : State := ⟨[219640831,16777183,524221,131071,24571,3967,383],126,219640832⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2710 : ¬ Counterexample sa2710 :=
  plan [0] sa2710 (by decide +kernel)

private def sa2711 : State := ⟨[110107903,16777183,524221,131071,24571,3967,191],124,110107904⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2711 : ¬ Counterexample sa2711 :=
  plan [7,0,0,3,0,0,0] sa2711 (by decide +kernel)

private def sa2718 : State := ⟨[519962623,16777183,524221,131071,24571,1123,383,191],133,519962624⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2718 : ¬ Counterexample sa2718 :=
  plan [0] sa2718 (by decide +kernel)

private def sa2719 : State := ⟨[580395901,16777183,524221,131071,24571,1123],117,580395902⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2719 : ¬ Counterexample sa2719 :=
  plan [0] sa2719 (by decide +kernel)

private def sa2720 : State := ⟨[194946313,16777183,524221,131071,1123,383,191],117,194946314⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2720 : ¬ Counterexample sa2720 :=
  plan [6,0,0,0,0] sa2720 (by decide +kernel)

private def sa2726 : State := ⟨[588775423,67108351,16777183,524221,24571,3967,383,191],144,588775424⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2726 : ¬ Counterexample sa2726 :=
  plan [0] sa2726 (by decide +kernel)

private def sa2727 : State := ⟨[219640831,67108351,16777183,524221,24571,3967,383],135,219640832⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2727 : ¬ Counterexample sa2727 :=
  plan [5,0,4,0,4,0,0,3,0] sa2727 (by decide +kernel)

private def sa2736 : State := ⟨[110107903,67108351,16777183,524221,24571,3967,191],133,110107904⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2736 : ¬ Counterexample sa2736 :=
  plan [7,3,0,3,3,0,3,3,0,0,3,2] sa2736 (by decide +kernel)

private def sa2748 : State := ⟨[519962623,67108351,16777183,524221,24571,1123,383,191],142,519962624⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2748 : ¬ Counterexample sa2748 :=
  plan [4,0,4,0,3,0] sa2748 (by decide +kernel)

private def sa2754 : State := ⟨[775881727,67108351,16777183,524221,24571,1123,383],135,775881728⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2754 : ¬ Counterexample sa2754 :=
  plan [0] sa2754 (by decide +kernel)

private def sa2755 : State := ⟨[580395901,67108351,16777183,524221,24571,1123],126,580395902⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2755 : ¬ Counterexample sa2755 :=
  plan [0] sa2755 (by decide +kernel)

private def sa2756 : State := ⟨[194946313,67108351,16777183,524221,1123,383,191],126,194946314⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2756 : ¬ Counterexample sa2756 :=
  plan [7,0,3,0,4,0,0,5,0,3,0,4,0,2,4,0,3,0] sa2756 (by decide +kernel)

private def sa2774 : State := ⟨[400504843,67108351,16777183,24571,3967,1123,383],127,400504844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2774 : ¬ Counterexample sa2774 :=
  plan [5,0,5,0,0,4,0,4,0,0,4,0,3,0] sa2774 (by decide +kernel)

private def sa2788 : State := ⟨[536866807,16777183,524221,24571,3967,1123,383,191],128,536866808⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2788 : ¬ Counterexample sa2788 :=
  plan [5,4,0,0,0,0] sa2788 (by decide +kernel)

private def sa2725 : State := ⟨[67108351,16777183,524221,24571,3967,1123,383,191],125,67108352⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2725 : ¬ Counterexample sa2725 :=
  step sa2725 [sa2726,sa2727,sa2736,sa2748,sa2754,sa2755,sa2756,sa2774,sa2788] (by decide +kernel) (cons ca2726 (cons ca2727 (cons ca2736 (cons ca2748 (cons ca2754 (cons ca2755 (cons ca2756 (cons ca2774 (cons ca2788 (by simp))))))))))

private def sa2794 : State := ⟨[200800771,16777183,524221,24571,3967,1123,191],118,200800772⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2794 : ¬ Counterexample sa2794 :=
  plan [7,0,0,0,0,0] sa2794 (by decide +kernel)

private def sa2800 : State := ⟨[400504843,16777183,131071,24571,3967,1123,383],118,400504844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2800 : ¬ Counterexample sa2800 :=
  plan [0] sa2800 (by decide +kernel)

private def sa2708 : State := ⟨[16777183,524221,131071,24571,3967,1123,383,191],116,16777184⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2708 : ¬ Counterexample sa2708 :=
  step sa2708 [sa2709,sa2710,sa2711,sa2718,sa2719,sa2720,sa2725,sa2794,sa2800] (by decide +kernel) (cons ca2709 (cons ca2710 (cons ca2711 (cons ca2718 (cons ca2719 (cons ca2720 (cons ca2725 (cons ca2794 (cons ca2800 (by simp))))))))))

private def sa2623 : State := ⟨[524287,524221,131071,24571,3967,1123,383,191],111,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2623 : ¬ Counterexample sa2623 :=
  step sa2623 [sa2624,sa2693,sa2694,sa2695,sa2702,sa2703,sa2707,sa2708] (by decide +kernel) (cons ca2624 (cons ca2693 (cons ca2694 (cons ca2695 (cons ca2702 (cons ca2703 (cons ca2707 (cons ca2708 (by simp)))))))))

private def sa2801 : State := ⟨[1568767,524221,131071,24571,3967,1123,191],104,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2801 : ¬ Counterexample sa2801 :=
  plan [6,4,3,0,0,0,0,0] sa2801 (by decide +kernel)

private def sa2809 : State := ⟨[2031103,524221,131071,24571,1123,383,191],101,2031104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2809 : ¬ Counterexample sa2809 :=
  plan [3,0] sa2809 (by decide +kernel)

private def sa2811 : State := ⟨[8909881,524221,131071,24571,383,191],93,8909882⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2811 : ¬ Counterexample sa2811 :=
  plan [0] sa2811 (by decide +kernel)

private def sa2812 : State := ⟨[786271,524221,131071,3967,1123,383,191],97,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2812 : ¬ Counterexample sa2812 :=
  plan [7,5,5,4,0,0,5,6,0,0,0,0,0,0,0,0,4,0,3,0,5,0,0,4,4,0,0,0,0,0,6,0,0,0,0] sa2812 (by decide +kernel)

private def sa2847 : State := ⟨[4194271,524221,24571,3967,1123,383,191],97,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2847 : ¬ Counterexample sa2847 :=
  plan [0] sa2847 (by decide +kernel)

private def sa2622 : State := ⟨[524221,131071,24571,3967,1123,383,191],92,524222⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2622 : ¬ Counterexample sa2622 :=
  step sa2622 [sa2623,sa2801,sa2809,sa2811,sa2812,sa2847] (by decide +kernel) (cons ca2623 (cons ca2801 (cons ca2809 (cons ca2811 (cons ca2812 (cons ca2847 (by simp)))))))

private def sa2377 : State := ⟨[262111,131071,24571,3967,1123,383,191],91,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2377 : ¬ Counterexample sa2377 :=
  step sa2377 [sa2378,sa2612,sa2613,sa2614,sa2621,sa2622] (by decide +kernel) (cons ca2378 (cons ca2612 (cons ca2613 (cons ca2614 (cons ca2621 (cons ca2622 (by simp)))))))

private def sa2848 : State := ⟨[1048447,131071,24571,3967,1123,383,191],93,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2848 : ¬ Counterexample sa2848 :=
  plan [0] sa2848 (by decide +kernel)

private def sa2849 : State := ⟨[786271,131071,8191,3967,1123,383,191],91,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2849 : ¬ Counterexample sa2849 :=
  plan [5,0,0,0] sa2849 (by decide +kernel)

private def sa2293 : State := ⟨[131071,24571,8191,3967,1123,383,191],86,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2293 : ¬ Counterexample sa2293 :=
  step sa2293 [sa2294,sa2344,sa2345,sa2376,sa2377,sa2848,sa2849] (by decide +kernel) (cons ca2294 (cons ca2344 (cons ca2345 (cons ca2376 (cons ca2377 (cons ca2848 (cons ca2849 (by simp))))))))

private def sa2853 : State := ⟨[524287,24571,8191,3967,1123,383,191],88,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2853 : ¬ Counterexample sa2853 :=
  plan [0] sa2853 (by decide +kernel)

private def sa2855 : State := ⟨[524287,98047,24571,8191,3967,1123,191],96,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2855 : ¬ Counterexample sa2855 :=
  plan [6,0,5,3,0,6,4,3,0,0,0,0,4,0,0,0,6,2,0,8,5,0,4,0,0,0,0,0,4,0,0,0,5,0,0,0,5,3,0,0,0,3,0] sa2855 (by decide +kernel)

private def sa2898 : State := ⟨[2031103,98047,24571,8191,1123,191],86,2031104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2898 : ¬ Counterexample sa2898 :=
  plan [0] sa2898 (by decide +kernel)

private def sa2899 : State := ⟨[262111,98047,24571,3967,1123,191],82,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2899 : ¬ Counterexample sa2899 :=
  plan [5,3,0,0,4,0,0] sa2899 (by decide +kernel)

private def sa2906 : State := ⟨[1048447,98047,24571,3967,1123,191],84,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2906 : ¬ Counterexample sa2906 :=
  plan [0] sa2906 (by decide +kernel)

private def sa2907 : State := ⟨[786271,98047,8191,3967,1123,191],82,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2907 : ¬ Counterexample sa2907 :=
  plan [4,0,4,0,0] sa2907 (by decide +kernel)

private def sa2854 : State := ⟨[98047,24571,8191,3967,1123,191],77,98048⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2854 : ¬ Counterexample sa2854 :=
  step sa2854 [sa2855,sa2898,sa2899,sa2906,sa2907] (by decide +kernel) (cons ca2855 (cons ca2898 (cons ca2899 (cons ca2906 (cons ca2907 (by simp))))))

private def sa2913 : State := ⟨[524287,143743,24571,8191,3967,383,191],95,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2913 : ¬ Counterexample sa2913 :=
  plan [8,0,0,7,0,0,0,0,0,7,0,0,7,0,0,0,6,0,0,5,5,4,0,0,0,0,0,0,0,0,0,0,0,0] sa2913 (by decide +kernel)

private def sa2947 : State := ⟨[1568767,143743,24571,8191,3967,191],88,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2947 : ¬ Counterexample sa2947 :=
  plan [0] sa2947 (by decide +kernel)

private def sa2950 : State := ⟨[1568767,524287,262111,143743,24571,3967,191],112,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2950 : ¬ Counterexample sa2950 :=
  plan [0] sa2950 (by decide +kernel)

private def sa2951 : State := ⟨[2031103,524287,262111,143743,24571,383,191],109,2031104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2951 : ¬ Counterexample sa2951 :=
  plan [0] sa2951 (by decide +kernel)

private def sa2952 : State := ⟨[786271,524287,262111,143743,3967,383,191],105,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2952 : ¬ Counterexample sa2952 :=
  plan [7,5,5,0,0,0,0,0,4,0,0,0,7,0,3,0,0,0,5,0,0,0,4,0,0] sa2952 (by decide +kernel)

private def sa2977 : State := ⟨[1149943,524287,262111,24571,3967,383,191],103,1149944⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2977 : ¬ Counterexample sa2977 :=
  plan [5,5,5,0,0,0,0,0,3,0,0] sa2977 (by decide +kernel)

private def sa2988 : State := ⟨[1048573,262111,143743,24571,3967,383,191],101,1048574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2988 : ¬ Counterexample sa2988 :=
  plan [5,4,3,0,0,0,6,5,0,4,2,0,0,5,0,4,0,3,0,0,0,0] sa2988 (by decide +kernel)

private def sa2949 : State := ⟨[524287,262111,143743,24571,3967,383,191],100,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2949 : ¬ Counterexample sa2949 :=
  step sa2949 [sa2950,sa2951,sa2952,sa2977,sa2988] (by decide +kernel) (cons ca2950 (cons ca2951 (cons ca2952 (cons ca2977 (cons ca2988 (by simp))))))

private def sa3010 : State := ⟨[1568767,262111,143743,24571,3967,191],93,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3010 : ¬ Counterexample sa3010 :=
  plan [0] sa3010 (by decide +kernel)

private def sa3011 : State := ⟨[2031103,262111,143743,24571,383,191],90,2031104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3011 : ¬ Counterexample sa3011 :=
  plan [0] sa3011 (by decide +kernel)

private def sa3012 : State := ⟨[786271,262111,143743,3967,383,191],86,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3012 : ¬ Counterexample sa3012 :=
  plan [5,0,0,4,0,0] sa3012 (by decide +kernel)

private def sa3018 : State := ⟨[1149943,262111,24571,3967,383,191],84,1149944⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3018 : ¬ Counterexample sa3018 :=
  plan [0] sa3018 (by decide +kernel)

private def sa3020 : State := ⟨[524287,524221,143743,24571,3967,383,191],101,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3020 : ¬ Counterexample sa3020 :=
  plan [6,6,3,0,0,5,0,0,5,0,0,0,0,5,0,3,0,4,0,4,4,0,0,0,0,0] sa3020 (by decide +kernel)

private def sa3046 : State := ⟨[1568767,524221,143743,24571,3967,191],94,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3046 : ¬ Counterexample sa3046 :=
  plan [0] sa3046 (by decide +kernel)

private def sa3047 : State := ⟨[2031103,524221,143743,24571,383,191],91,2031104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3047 : ¬ Counterexample sa3047 :=
  plan [0] sa3047 (by decide +kernel)

private def sa3048 : State := ⟨[786271,524221,143743,3967,383,191],87,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3048 : ¬ Counterexample sa3048 :=
  plan [5,4,4,0,0,0,3,0,6,0,3,0,0,0] sa3048 (by decide +kernel)

private def sa3062 : State := ⟨[1149943,524221,24571,3967,383,191],85,1149944⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3062 : ¬ Counterexample sa3062 :=
  plan [4,5,4,0,0,0,0,3,0] sa3062 (by decide +kernel)

private def sa3019 : State := ⟨[524221,143743,24571,3967,383,191],82,524222⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3019 : ¬ Counterexample sa3019 :=
  step sa3019 [sa3020,sa3046,sa3047,sa3048,sa3062] (by decide +kernel) (cons ca3020 (cons ca3046 (cons ca3047 (cons ca3048 (cons ca3062 (by simp))))))

private def sa2948 : State := ⟨[262111,143743,24571,3967,383,191],81,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2948 : ¬ Counterexample sa2948 :=
  step sa2948 [sa2949,sa3010,sa3011,sa3012,sa3018,sa3019] (by decide +kernel) (cons ca2949 (cons ca3010 (cons ca3011 (cons ca3012 (cons ca3018 (cons ca3019 (by simp)))))))

private def sa3071 : State := ⟨[1048447,143743,24571,3967,383,191],83,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3071 : ¬ Counterexample sa3071 :=
  plan [0] sa3071 (by decide +kernel)

private def sa3072 : State := ⟨[786271,143743,8191,3967,383,191],81,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3072 : ¬ Counterexample sa3072 :=
  plan [0] sa3072 (by decide +kernel)

private def sa3073 : State := ⟨[1149943,24571,8191,3967,383,191],79,1149944⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3073 : ¬ Counterexample sa3073 :=
  plan [0] sa3073 (by decide +kernel)

private def sa2912 : State := ⟨[143743,24571,8191,3967,383,191],76,143744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2912 : ¬ Counterexample sa2912 :=
  step sa2912 [sa2913,sa2947,sa2948,sa3071,sa3072,sa3073] (by decide +kernel) (cons ca2913 (cons ca2947 (cons ca2948 (cons ca3071 (cons ca3072 (cons ca3073 (by simp)))))))

private def sa3074 : State := ⟨[126943,24571,8191,1123,383,191],74,126944⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3074 : ¬ Counterexample sa3074 :=
  plan [8,6,0,5,0,4,0,0,0,5,0,5,0,4,3,0,0,0,0,0,0,4,0,0,6,5,2,5,0,0,0,4,4,3,3,0,0,0,0,3,0,4,2,4,0,0,0,0] sa3074 (by decide +kernel)

private def sa3122 : State := ⟨[262111,24571,3967,1123,383,191],74,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3122 : ¬ Counterexample sa3122 :=
  plan [5,0,0,5,6,0,0,0,0,0,0] sa3122 (by decide +kernel)

private def sa3133 : State := ⟨[786271,8191,3967,1123,383,191],74,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3133 : ¬ Counterexample sa3133 :=
  plan [0] sa3133 (by decide +kernel)

private def sa2292 : State := ⟨[24571,8191,3967,1123,383,191],69,24572⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2292 : ¬ Counterexample sa2292 :=
  step sa2292 [sa2293,sa2853,sa2854,sa2912,sa3074,sa3122,sa3133] (by decide +kernel) (cons ca2293 (cons ca2853 (cons ca2854 (cons ca2912 (cons ca3074 (cons ca3122 (cons ca3133 (by simp))))))))

private def sa3134 : State := ⟨[262111,6143,3967,1123,383,191],72,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3134 : ¬ Counterexample sa3134 :=
  plan [0] sa3134 (by decide +kernel)

private def sa2283 : State := ⟨[8191,6143,3967,1123,383,191],67,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2283 : ¬ Counterexample sa2283 :=
  step sa2283 [sa2284,sa2285,sa2290,sa2291,sa2292,sa3134] (by decide +kernel) (cons ca2284 (cons ca2285 (cons ca2290 (cons ca2291 (cons ca2292 (cons ca3134 (by simp)))))))

private def sa3136 : State := ⟨[131071,7933,6143,1123,383,191],72,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3136 : ¬ Counterexample sa3136 :=
  plan [0] sa3136 (by decide +kernel)

private def sa3137 : State := ⟨[98047,7933,6143,1123,191],63,98048⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3137 : ¬ Counterexample sa3137 :=
  plan [0] sa3137 (by decide +kernel)

private def sa3138 : State := ⟨[143743,7933,6143,383,191],62,143744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3138 : ¬ Counterexample sa3138 :=
  plan [0] sa3138 (by decide +kernel)

private def sa3142 : State := ⟨[1568767,524287,131071,24571,7933,1123,191],105,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3142 : ¬ Counterexample sa3142 :=
  plan [3,3,0] sa3142 (by decide +kernel)

private def sa3145 : State := ⟨[1015423,524287,131071,24571,1123,383,191],100,1015424⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3145 : ¬ Counterexample sa3145 :=
  plan [6,6,0,4,0,0,5,0,5,0,5,0,0,0,4,0,0,4,0,0,0,5,0,0,5,0,0,0,0,0] sa3145 (by decide +kernel)

private def sa3175 : State := ⟨[786271,524287,131071,7933,1123,383,191],98,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3175 : ¬ Counterexample sa3175 :=
  plan [5,0,5,0,4,0,0,0,0] sa3175 (by decide +kernel)

private def sa3184 : State := ⟨[4194271,524287,24571,7933,1123,383,191],98,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3184 : ¬ Counterexample sa3184 :=
  plan [0] sa3184 (by decide +kernel)

private def sa3185 : State := ⟨[1048573,131071,24571,7933,1123,383,191],94,1048574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3185 : ¬ Counterexample sa3185 :=
  plan [4,5,4,4,0,0,4,0,0,0,0,3,0] sa3185 (by decide +kernel)

private def sa3141 : State := ⟨[524287,131071,24571,7933,1123,383,191],93,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3141 : ¬ Counterexample sa3141 :=
  step sa3141 [sa3142,sa3145,sa3175,sa3184,sa3185] (by decide +kernel) (cons ca3142 (cons ca3145 (cons ca3175 (cons ca3184 (cons ca3185 (by simp))))))

private def sa3198 : State := ⟨[1568767,131071,24571,7933,1123,191],86,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3198 : ¬ Counterexample sa3198 :=
  plan [0] sa3198 (by decide +kernel)

private def sa3199 : State := ⟨[1015423,131071,24571,1123,383,191],81,1015424⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3199 : ¬ Counterexample sa3199 :=
  plan [4,0,0] sa3199 (by decide +kernel)

private def sa3202 : State := ⟨[786271,131071,7933,1123,383,191],79,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3202 : ¬ Counterexample sa3202 :=
  plan [5,3,0,5,4,3,0,0,0,0,0] sa3202 (by decide +kernel)

private def sa3213 : State := ⟨[4194271,24571,7933,1123,383,191],79,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3213 : ¬ Counterexample sa3213 :=
  plan [0] sa3213 (by decide +kernel)

private def sa3140 : State := ⟨[131071,24571,7933,1123,383,191],74,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3140 : ¬ Counterexample sa3140 :=
  step sa3140 [sa3141,sa3198,sa3199,sa3202,sa3213] (by decide +kernel) (cons ca3141 (cons ca3198 (cons ca3199 (cons ca3202 (cons ca3213 (by simp))))))

private def sa3214 : State := ⟨[524287,24571,7933,1123,383,191],76,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3214 : ¬ Counterexample sa3214 :=
  plan [6,0,0,0,0] sa3214 (by decide +kernel)

private def sa3219 : State := ⟨[98047,24571,7933,1123,191],65,98048⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3219 : ¬ Counterexample sa3219 :=
  plan [3,3,3,0] sa3219 (by decide +kernel)

private def sa3225 : State := ⟨[1568767,524287,143743,24571,7933,191],95,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3225 : ¬ Counterexample sa3225 :=
  plan [0] sa3225 (by decide +kernel)

private def sa3226 : State := ⟨[1015423,524287,143743,24571,383,191],90,1015424⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3226 : ¬ Counterexample sa3226 :=
  plan [6,4,0,0,6,3,0,0,5,0,0,0,0,4,0,0,0] sa3226 (by decide +kernel)

private def sa3243 : State := ⟨[786271,524287,143743,7933,383,191],88,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3243 : ¬ Counterexample sa3243 :=
  plan [6,3,0,5,0,0,5,0,0,4,4,0,3,0,0,5,0,0,4,0,3,0,3,0] sa3243 (by decide +kernel)

private def sa3267 : State := ⟨[1149943,524287,24571,7933,383,191],86,1149944⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3267 : ¬ Counterexample sa3267 :=
  plan [4,3,0,0] sa3267 (by decide +kernel)

private def sa3271 : State := ⟨[1048573,143743,24571,7933,383,191],84,1048574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3271 : ¬ Counterexample sa3271 :=
  plan [4,2,4,3,2,0] sa3271 (by decide +kernel)

private def sa3224 : State := ⟨[524287,143743,24571,7933,383,191],83,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3224 : ¬ Counterexample sa3224 :=
  step sa3224 [sa3225,sa3226,sa3243,sa3267,sa3271] (by decide +kernel) (cons ca3225 (cons ca3226 (cons ca3243 (cons ca3267 (cons ca3271 (by simp))))))

private def sa3277 : State := ⟨[1568767,143743,24571,7933,191],76,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3277 : ¬ Counterexample sa3277 :=
  plan [0] sa3277 (by decide +kernel)

private def sa3278 : State := ⟨[1015423,143743,24571,383,191],71,1015424⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3278 : ¬ Counterexample sa3278 :=
  plan [0] sa3278 (by decide +kernel)

private def sa3279 : State := ⟨[786271,143743,7933,383,191],69,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3279 : ¬ Counterexample sa3279 :=
  plan [5,0,4,0,5,4,0,0,0,0,0] sa3279 (by decide +kernel)

private def sa3290 : State := ⟨[1149943,24571,7933,383,191],67,1149944⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3290 : ¬ Counterexample sa3290 :=
  plan [0] sa3290 (by decide +kernel)

private def sa3223 : State := ⟨[143743,24571,7933,383,191],64,143744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3223 : ¬ Counterexample sa3223 :=
  step sa3223 [sa3224,sa3277,sa3278,sa3279,sa3290] (by decide +kernel) (cons ca3224 (cons ca3277 (cons ca3278 (cons ca3279 (cons ca3290 (by simp))))))

private def sa3291 : State := ⟨[1015423,24571,1123,383,191],64,1015424⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3291 : ¬ Counterexample sa3291 :=
  plan [0] sa3291 (by decide +kernel)

private def sa3292 : State := ⟨[786271,7933,1123,383,191],62,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3292 : ¬ Counterexample sa3292 :=
  plan [0] sa3292 (by decide +kernel)

private def sa3139 : State := ⟨[24571,7933,1123,383,191],57,24572⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3139 : ¬ Counterexample sa3139 :=
  step sa3139 [sa3140,sa3214,sa3219,sa3223,sa3291,sa3292] (by decide +kernel) (cons ca3140 (cons ca3214 (cons ca3219 (cons ca3223 (cons ca3291 (cons ca3292 (by simp)))))))

private def sa3293 : State := ⟨[63463,6143,1123,383,191],58,63464⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3293 : ¬ Counterexample sa3293 :=
  plan [5,0,5,4,0,4,0,0,0,0,0] sa3293 (by decide +kernel)

private def sa3135 : State := ⟨[7933,6143,1123,383,191],55,7934⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3135 : ¬ Counterexample sa3135 :=
  step sa3135 [sa3136,sa3137,sa3138,sa3139,sa3293] (by decide +kernel) (cons ca3136 (cons ca3137 (cons ca3138 (cons ca3139 (cons ca3293 (by simp))))))

private def sa3304 : State := ⟨[24571,3967,1123,383,191],56,24572⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3304 : ¬ Counterexample sa3304 :=
  plan [0] sa3304 (by decide +kernel)

private def sa2282 : State := ⟨[6143,3967,1123,383,191],54,6144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2282 : ¬ Counterexample sa2282 :=
  step sa2282 [sa2283,sa3135,sa3304] (by decide +kernel) (cons ca2283 (cons ca3135 (cons ca3304 (by simp))))

private def sa3305 : State := ⟨[4583,3967,1123,383],46,4584⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3305 : ¬ Counterexample sa3305 :=
  plan [4,6,6,0,4,0,3,0,6,0,6,4,0,0,0,3,0,0,5,0,0,0,0,3,0,6,3,0,4,3,2,0,0,7,4,0,3,0,0,4,0,0,0,0,0,0,0] sa3305 (by decide +kernel)

private def sa3352 : State := ⟨[36671,3967,1123,383],49,36672⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3352 : ¬ Counterexample sa3352 :=
  plan [0] sa3352 (by decide +kernel)

private def sa3353 : State := ⟨[36767,3967,1123,191],48,36768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3353 : ¬ Counterexample sa3353 :=
  plan [0] sa3353 (by decide +kernel)

private def sa3356 : State := ⟨[131071,8191,6737,3967,383,191],74,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3356 : ¬ Counterexample sa3356 :=
  plan [0] sa3356 (by decide +kernel)

private def sa3357 : State := ⟨[98047,8191,6737,3967,191],65,98048⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3357 : ¬ Counterexample sa3357 :=
  plan [0] sa3357 (by decide +kernel)

private def sa3358 : State := ⟨[126943,8191,6737,383,191],62,126944⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3358 : ¬ Counterexample sa3358 :=
  plan [0] sa3358 (by decide +kernel)

private def sa3359 : State := ⟨[26947,8191,3967,383,191],59,26948⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3359 : ¬ Counterexample sa3359 :=
  plan [6,4,0,0,6,4,0,0,0,5,5,0,5,4,0,5,0,0,0,0,3,0,0,0,0,0,5,4,0,4,0,0,0,0,0] sa3359 (by decide +kernel)

private def sa3394 : State := ⟨[107791,8191,3967,383,191],61,107792⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3394 : ¬ Counterexample sa3394 :=
  plan [0] sa3394 (by decide +kernel)

private def sa3395 : State := ⟨[16381,6737,3967,383,191],58,16382⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3395 : ¬ Counterexample sa3395 :=
  plan [6,6,6,5,6,0,0,0,0,6,0,0,0,0,0,0,0,3,0,4,0,0,0,0,0,4,4,0,0,0,5,5,6,0,3,2,0,0,0,5,0,0,4,0,0,3,0,0] sa3395 (by decide +kernel)

private def sa3355 : State := ⟨[8191,6737,3967,383,191],57,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3355 : ¬ Counterexample sa3355 :=
  step sa3355 [sa3356,sa3357,sa3358,sa3359,sa3394,sa3395] (by decide +kernel) (cons ca3356 (cons ca3357 (cons ca3358 (cons ca3359 (cons ca3394 (cons ca3395 (by simp)))))))

private def sa3443 : State := ⟨[7933,6737,383,191],45,7934⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3443 : ¬ Counterexample sa3443 :=
  plan [7,0,0,5,0,4,4,0,0,0,5,4,4,0,0,0,0,3,3,3,0,0,0] sa3443 (by decide +kernel)

private def sa3466 : State := ⟨[26947,3967,383,191],46,26948⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3466 : ¬ Counterexample sa3466 :=
  plan [0] sa3466 (by decide +kernel)

private def sa3354 : State := ⟨[6737,3967,383,191],44,6738⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3354 : ¬ Counterexample sa3354 :=
  step sa3354 [sa3355,sa3443,sa3466] (by decide +kernel) (cons ca3355 (cons ca3443 (cons ca3466 (by simp))))

private def sa3467 : State := ⟨[26951,3967,383,191],46,26952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3467 : ¬ Counterexample sa3467 :=
  plan [0] sa3467 (by decide +kernel)

private def sa3470 : State := ⟨[131071,8191,7933,1123,383,191,3],74,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3470 : ¬ Counterexample sa3470 :=
  plan [0] sa3470 (by decide +kernel)

private def sa3471 : State := ⟨[36671,8191,7933,1123,383],63,36672⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3471 : ¬ Counterexample sa3471 :=
  plan [7,0,0,0,0,0] sa3471 (by decide +kernel)

private def sa3477 : State := ⟨[98047,8191,7933,1123,191,3],65,98048⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3477 : ¬ Counterexample sa3477 :=
  plan [0] sa3477 (by decide +kernel)

private def sa3478 : State := ⟨[36767,8191,7933,1123,191],62,36768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3478 : ¬ Counterexample sa3478 :=
  plan [0] sa3478 (by decide +kernel)

private def sa3479 : State := ⟨[143743,8191,7933,383,191,3],64,143744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3479 : ¬ Counterexample sa3479 :=
  plan [0] sa3479 (by decide +kernel)

private def sa3480 : State := ⟨[26951,8191,7933,383,191],60,26952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3480 : ¬ Counterexample sa3480 :=
  plan [5,0,0,5,0,4,0,0,0] sa3480 (by decide +kernel)

private def sa3489 : State := ⟨[63463,8191,1123,383,191,3],60,63464⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3489 : ¬ Counterexample sa3489 :=
  plan [6,0,0,0,0] sa3489 (by decide +kernel)

private def sa3495 : State := ⟨[131071,16381,7933,1123,383,191,3],75,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3495 : ¬ Counterexample sa3495 :=
  plan [6,0,8,0,0,0,4,0,0,0,0,0,0] sa3495 (by decide +kernel)

private def sa3508 : State := ⟨[36671,16381,7933,1123,383],64,36672⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3508 : ¬ Counterexample sa3508 :=
  plan [5,5,0,5,0,4,0,0,0,3,0,0,0] sa3508 (by decide +kernel)

private def sa3523 : State := ⟨[524287,131071,98047,16381,7933,1123,191,3],102,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3523 : ¬ Counterexample sa3523 :=
  plan [6,0,0,0,0] sa3523 (by decide +kernel)

private def sa3528 : State := ⟨[786431,131071,98047,16381,7933,1123,191],101,786432⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3528 : ¬ Counterexample sa3528 :=
  plan [0] sa3528 (by decide +kernel)

private def sa3530 : State := ⟨[524287,143743,131071,98047,16381,7933,191,3],109,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3530 : ¬ Counterexample sa3530 :=
  plan [8,6,5,0,0,5,0,5,4,0,0,0,0,0,0,0,4,0,0,6,0,4,0,0,5,0,6,0,0,0,0,0,0,5,0,0,0,4,0,0,4,0,3,0,0] sa3530 (by decide +kernel)

private def sa3575 : State := ⟨[786431,143743,131071,98047,16381,7933,191],108,786432⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3575 : ¬ Counterexample sa3575 :=
  plan [0] sa3575 (by decide +kernel)

private def sa3576 : State := ⟨[1015423,143743,131071,98047,16381,191,3],97,1015424⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3576 : ¬ Counterexample sa3576 :=
  plan [3,0] sa3576 (by decide +kernel)

private def sa3578 : State := ⟨[190391,143743,131071,98047,16381,191],93,190392⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3578 : ¬ Counterexample sa3578 :=
  plan [4,0,4,3,0,0] sa3578 (by decide +kernel)

private def sa3584 : State := ⟨[761567,143743,131071,98047,16381,191],95,761568⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3584 : ¬ Counterexample sa3584 :=
  plan [0] sa3584 (by decide +kernel)

private def sa3585 : State := ⟨[393143,143743,131071,98047,7933,191],93,393144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3585 : ¬ Counterexample sa3585 :=
  plan [5,6,6,0,6,6,0,5,0,5,0,4,0,0,0,0,0,0,0,0,0,4,4,4,0,0,0,0,0,0,4,0,0,4,0,4,4,0,0,0,0,0] sa3585 (by decide +kernel)

private def sa3627 : State := ⟨[1149943,131071,98047,16381,7933,191,3],93,1149944⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3627 : ¬ Counterexample sa3627 :=
  plan [0] sa3627 (by decide +kernel)

private def sa3529 : State := ⟨[143743,131071,98047,16381,7933,191,3],90,143744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3529 : ¬ Counterexample sa3529 :=
  step sa3529 [sa3530,sa3575,sa3576,sa3578,sa3584,sa3585,sa3627] (by decide +kernel) (cons ca3530 (cons ca3575 (cons ca3576 (cons ca3578 (cons ca3584 (cons ca3585 (cons ca3627 (by simp))))))))

private def sa3628 : State := ⟨[1015423,131071,98047,16381,1123,191,3],90,1015424⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3628 : ¬ Counterexample sa3628 :=
  plan [0] sa3628 (by decide +kernel)

private def sa3629 : State := ⟨[190391,131071,98047,16381,1123,191],86,190392⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3629 : ¬ Counterexample sa3629 :=
  plan [3,0] sa3629 (by decide +kernel)

private def sa3631 : State := ⟨[761567,131071,98047,16381,1123,191],88,761568⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3631 : ¬ Counterexample sa3631 :=
  plan [0] sa3631 (by decide +kernel)

private def sa3632 : State := ⟨[393143,131071,98047,7933,1123,191],86,393144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3632 : ¬ Counterexample sa3632 :=
  plan [0] sa3632 (by decide +kernel)

private def sa3522 : State := ⟨[131071,98047,16381,7933,1123,191,3],83,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3522 : ¬ Counterexample sa3522 :=
  step sa3522 [sa3523,sa3528,sa3529,sa3628,sa3629,sa3631,sa3632] (by decide +kernel) (cons ca3523 (cons ca3528 (cons ca3529 (cons ca3628 (cons ca3629 (cons ca3631 (cons ca3632 (by simp))))))))

private def sa3633 : State := ⟨[524287,98047,16381,7933,1123,191,3],85,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3633 : ¬ Counterexample sa3633 :=
  plan [0] sa3633 (by decide +kernel)

private def sa3634 : State := ⟨[143743,98047,16381,7933,191,3],73,143744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3634 : ¬ Counterexample sa3634 :=
  plan [8,0,0,0,4,0,0,0,0] sa3634 (by decide +kernel)

private def sa3643 : State := ⟨[190391,98047,16381,1123,191],69,190392⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3643 : ¬ Counterexample sa3643 :=
  plan [0] sa3643 (by decide +kernel)

private def sa3644 : State := ⟨[393143,98047,7933,1123,191],69,393144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3644 : ¬ Counterexample sa3644 :=
  plan [0] sa3644 (by decide +kernel)

private def sa3521 : State := ⟨[98047,16381,7933,1123,191,3],66,98048⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3521 : ¬ Counterexample sa3521 :=
  step sa3521 [sa3522,sa3633,sa3634,sa3643,sa3644] (by decide +kernel) (cons ca3522 (cons ca3633 (cons ca3634 (cons ca3643 (cons ca3644 (by simp))))))

private def sa3645 : State := ⟨[36767,16381,7933,1123,191],63,36768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3645 : ¬ Counterexample sa3645 :=
  plan [4,4,4,3,0,0,2,0] sa3645 (by decide +kernel)

private def sa3653 : State := ⟨[143743,16381,7933,383,191,3],65,143744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3653 : ¬ Counterexample sa3653 :=
  plan [5,0,0,0] sa3653 (by decide +kernel)

private def sa3659 : State := ⟨[524287,131071,63463,16381,1123,383,191,3],97,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3659 : ¬ Counterexample sa3659 :=
  plan [7,4,0,0,0,0,0,5,0,0,0] sa3659 (by decide +kernel)

private def sa3670 : State := ⟨[786431,131071,63463,16381,1123,383,191],96,786432⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3670 : ¬ Counterexample sa3670 :=
  plan [0] sa3670 (by decide +kernel)

private def sa3671 : State := ⟨[1568767,131071,63463,16381,1123,191,3],90,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3671 : ¬ Counterexample sa3671 :=
  plan [0] sa3671 (by decide +kernel)

private def sa3673 : State := ⟨[786431,143743,131071,63463,16381,383,191],103,786432⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3673 : ¬ Counterexample sa3673 :=
  plan [7,6,5,4,0,0,0,4,5,0,0,4,0,0,0,3,0,0,4,3,0,0,5,3,0,0,0,0,0,0] sa3673 (by decide +kernel)

private def sa3703 : State := ⟨[9388031,143743,131071,63463,16381,383],99,9388032⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3703 : ¬ Counterexample sa3703 :=
  plan [0] sa3703 (by decide +kernel)

private def sa3704 : State := ⟨[1568767,143743,131071,63463,16381,191,3],97,1568768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3704 : ¬ Counterexample sa3704 :=
  plan [5,0,6,0,0,4,0,0,0,0] sa3704 (by decide +kernel)

private def sa3714 : State := ⟨[4194271,143743,63463,16381,383,191,3],90,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3714 : ¬ Counterexample sa3714 :=
  plan [4,0,0] sa3714 (by decide +kernel)

private def sa3718 : State := ⟨[9388031,1149943,131071,63463,16381,383],102,9388032⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3718 : ¬ Counterexample sa3718 :=
  plan [0] sa3718 (by decide +kernel)

private def sa3719 : State := ⟨[25100287,1149943,131071,63463,16381,191,3],104,25100288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3719 : ¬ Counterexample sa3719 :=
  plan [0] sa3719 (by decide +kernel)

private def sa3720 : State := ⟨[33548287,1149943,131071,63463,383,191,3],99,33548288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3720 : ¬ Counterexample sa3720 :=
  plan [0] sa3720 (by decide +kernel)

private def sa3722 : State := ⟨[9388031,4194271,1149943,63463,16381,383],107,9388032⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3722 : ¬ Counterexample sa3722 :=
  plan [5,0,0,0] sa3722 (by decide +kernel)

private def sa3726 : State := ⟨[25100287,4194271,1149943,63463,16381,191,3],109,25100288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3726 : ¬ Counterexample sa3726 :=
  plan [7,0,0,0,0,0] sa3726 (by decide +kernel)

private def sa3732 : State := ⟨[33548287,4194271,1149943,63463,383,191,3],104,33548288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3732 : ¬ Counterexample sa3732 :=
  plan [0] sa3732 (by decide +kernel)

private def sa3734 : State := ⟨[9388031,9199543,4194271,63463,16381,383],110,9388032⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3734 : ¬ Counterexample sa3734 :=
  plan [6,2,2,0,3,0] sa3734 (by decide +kernel)

private def sa3740 : State := ⟨[25100287,9199543,4194271,63463,16381,191,3],112,25100288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3740 : ¬ Counterexample sa3740 :=
  plan [8,6,0,7,0,0,0,7,0,0,2,0,0,0,0,5,0,0,0,0,0,6,0,0,0,7,0,0,0,0,0,0,5,0,0,0] sa3740 (by decide +kernel)

private def sa3776 : State := ⟨[33548287,9199543,4194271,63463,383,191,3],107,33548288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3776 : ¬ Counterexample sa3776 :=
  plan [5,0,4,0,0,0] sa3776 (by decide +kernel)

private def sa3782 : State := ⟨[75090503,9199543,4194271,63463,383],99,75090504⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3782 : ¬ Counterexample sa3782 :=
  plan [0] sa3782 (by decide +kernel)

private def sa3783 : State := ⟨[100382767,9199543,4194271,63463,191,3],100,100382768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3783 : ¬ Counterexample sa3783 :=
  plan [0] sa3783 (by decide +kernel)

private def sa3784 : State := ⟨[72728597,9199543,4194271,16381,383],97,72728598⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3784 : ¬ Counterexample sa3784 :=
  plan [0] sa3784 (by decide +kernel)

private def sa3785 : State := ⟨[33554167,9199543,63463,16381,383,191,3],99,33554168⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3785 : ¬ Counterexample sa3785 :=
  plan [6,0,0,0,0] sa3785 (by decide +kernel)

private def sa3790 : State := ⟨[55197257,4194271,63463,16381,383,191],97,55197258⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3790 : ¬ Counterexample sa3790 :=
  plan [0] sa3790 (by decide +kernel)

private def sa3733 : State := ⟨[9199543,4194271,63463,16381,383,191,3],96,9199544⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3733 : ¬ Counterexample sa3733 :=
  step sa3733 [sa3734,sa3740,sa3776,sa3782,sa3783,sa3784,sa3785,sa3790] (by decide +kernel) (cons ca3734 (cons ca3740 (cons ca3776 (cons ca3782 (cons ca3783 (cons ca3784 (cons ca3785 (cons ca3790 (by simp)))))))))

private def sa3791 : State := ⟨[6899657,4194271,63463,16381,383,191],94,6899658⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3791 : ¬ Counterexample sa3791 :=
  plan [7,6,5,4,3,0,3,0,0,3,0,4,0,3,3,0,0,3,0,4,3,0,0,0,4,0,0,0] sa3791 (by decide +kernel)

private def sa3819 : State := ⟨[33554167,1149943,63463,16381,383,191,3],96,33554168⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3819 : ¬ Counterexample sa3819 :=
  plan [0] sa3819 (by decide +kernel)

private def sa3721 : State := ⟨[4194271,1149943,63463,16381,383,191,3],93,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3721 : ¬ Counterexample sa3721 :=
  step sa3721 [sa3722,sa3726,sa3732,sa3733,sa3791,sa3819] (by decide +kernel) (cons ca3722 (cons ca3726 (cons ca3732 (cons ca3733 (cons ca3791 (cons ca3819 (by simp)))))))

private def sa3820 : State := ⟨[9199543,131071,63463,16381,383,191,3],91,9199544⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3820 : ¬ Counterexample sa3820 :=
  plan [5,0,0,0] sa3820 (by decide +kernel)

private def sa3824 : State := ⟨[6899657,131071,63463,16381,383,191],89,6899658⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3824 : ¬ Counterexample sa3824 :=
  plan [4,0,0] sa3824 (by decide +kernel)

private def sa3717 : State := ⟨[1149943,131071,63463,16381,383,191,3],88,1149944⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3717 : ¬ Counterexample sa3717 :=
  step sa3717 [sa3718,sa3719,sa3720,sa3721,sa3820,sa3824] (by decide +kernel) (cons ca3718 (cons ca3719 (cons ca3720 (cons ca3721 (cons ca3820 (cons ca3824 (by simp)))))))

private def sa3827 : State := ⟨[6899663,131071,63463,16381,383,191],89,6899664⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3827 : ¬ Counterexample sa3827 :=
  plan [0] sa3827 (by decide +kernel)

private def sa3672 : State := ⟨[143743,131071,63463,16381,383,191,3],85,143744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3672 : ¬ Counterexample sa3672 :=
  step sa3672 [sa3673,sa3703,sa3704,sa3714,sa3717,sa3827] (by decide +kernel) (cons ca3673 (cons ca3703 (cons ca3704 (cons ca3714 (cons ca3717 (cons ca3827 (by simp)))))))

private def sa3828 : State := ⟨[1724927,131071,63463,16381,383,191],87,1724928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3828 : ¬ Counterexample sa3828 :=
  plan [0] sa3828 (by decide +kernel)

private def sa3829 : State := ⟨[393143,131071,63463,1123,383,191],81,393144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3829 : ¬ Counterexample sa3829 :=
  plan [4,5,0,0,4,0,0,0] sa3829 (by decide +kernel)

private def sa3837 : State := ⟨[380777,131071,16381,1123,383,191],79,380778⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3837 : ¬ Counterexample sa3837 :=
  plan [5,6,0,0,0,5,0,0,4,3,0,0,0,0] sa3837 (by decide +kernel)

private def sa3658 : State := ⟨[131071,63463,16381,1123,383,191,3],78,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3658 : ¬ Counterexample sa3658 :=
  step sa3658 [sa3659,sa3670,sa3671,sa3672,sa3828,sa3829,sa3837] (by decide +kernel) (cons ca3659 (cons ca3670 (cons ca3671 (cons ca3672 (cons ca3828 (cons ca3829 (cons ca3837 (by simp))))))))

private def sa3851 : State := ⟨[524287,63463,16381,1123,383,191,3],80,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3851 : ¬ Counterexample sa3851 :=
  plan [0] sa3851 (by decide +kernel)

private def sa3852 : State := ⟨[786431,63463,16381,1123,383,191],79,786432⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3852 : ¬ Counterexample sa3852 :=
  plan [0] sa3852 (by decide +kernel)

private def sa3853 : State := ⟨[98047,63463,16381,1123,191,3],69,98048⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3853 : ¬ Counterexample sa3853 :=
  plan [7,6,3,2,0,3,0,0,0,0,3,3,2,4,4,3,0,4,0,0,0] sa3853 (by decide +kernel)

private def sa3874 : State := ⟨[143743,63463,16381,383,191,3],68,143744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3874 : ¬ Counterexample sa3874 :=
  plan [8,6,0,0,0,0,0,0,5,5,0,0,0,0,0,6,6,0,0,0,5,0,4,0,0,0,0,0,0,0] sa3874 (by decide +kernel)

private def sa3904 : State := ⟨[393143,63463,1123,383,191],64,393144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3904 : ¬ Counterexample sa3904 :=
  plan [0] sa3904 (by decide +kernel)

private def sa3905 : State := ⟨[380777,16381,1123,383,191],62,380778⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3905 : ¬ Counterexample sa3905 :=
  plan [0] sa3905 (by decide +kernel)

private def sa3657 : State := ⟨[63463,16381,1123,383,191,3],61,63464⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3657 : ¬ Counterexample sa3657 :=
  step sa3657 [sa3658,sa3851,sa3852,sa3853,sa3874,sa3904,sa3905] (by decide +kernel) (cons ca3658 (cons ca3851 (cons ca3852 (cons ca3853 (cons ca3874 (cons ca3904 (cons ca3905 (by simp))))))))

private def sa3906 : State := ⟨[190391,16381,1123,383,191],61,190392⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3906 : ¬ Counterexample sa3906 :=
  plan [0] sa3906 (by decide +kernel)

private def sa3907 : State := ⟨[393143,7933,1123,383,191],61,393144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3907 : ¬ Counterexample sa3907 :=
  plan [0] sa3907 (by decide +kernel)

private def sa3494 : State := ⟨[16381,7933,1123,383,191,3],58,16382⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3494 : ¬ Counterexample sa3494 :=
  step sa3494 [sa3495,sa3508,sa3521,sa3645,sa3653,sa3657,sa3906,sa3907] (by decide +kernel) (cons ca3495 (cons ca3508 (cons ca3521 (cons ca3645 (cons ca3653 (cons ca3657 (cons ca3906 (cons ca3907 (by simp)))))))))

private def sa3469 : State := ⟨[8191,7933,1123,383,191,3],57,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3469 : ¬ Counterexample sa3469 :=
  step sa3469 [sa3470,sa3471,sa3477,sa3478,sa3479,sa3480,sa3489,sa3494] (by decide +kernel) (cons ca3470 (cons ca3471 (cons ca3477 (cons ca3478 (cons ca3479 (cons ca3480 (cons ca3489 (cons ca3494 (by simp)))))))))

private def sa3908 : State := ⟨[36671,7933,1123,383],50,36672⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3908 : ¬ Counterexample sa3908 :=
  plan [0] sa3908 (by decide +kernel)

private def sa3909 : State := ⟨[36767,7933,1123,191],49,36768⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3909 : ¬ Counterexample sa3909 :=
  plan [0] sa3909 (by decide +kernel)

private def sa3910 : State := ⟨[26951,7933,383,191],47,26952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3910 : ¬ Counterexample sa3910 :=
  plan [0] sa3910 (by decide +kernel)

private def sa3911 : State := ⟨[63463,1123,383,191,3],47,63464⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3911 : ¬ Counterexample sa3911 :=
  plan [0] sa3911 (by decide +kernel)

private def sa3468 : State := ⟨[7933,1123,383,191,3],44,7934⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3468 : ¬ Counterexample sa3468 :=
  step sa3468 [sa3469,sa3908,sa3909,sa3910,sa3911] (by decide +kernel) (cons ca3469 (cons ca3908 (cons ca3909 (cons ca3910 (cons ca3911 (by simp))))))

private def sa3912 : State := ⟨[23801,1123,383,191],44,23802⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3912 : ¬ Counterexample sa3912 :=
  plan [0] sa3912 (by decide +kernel)

private def sa2270 : State := ⟨[3967,1123,383,191,3],43,3968⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2270 : ¬ Counterexample sa2270 :=
  step sa2270 [sa2271,sa2282,sa3305,sa3352,sa3353,sa3354,sa3467,sa3468,sa3912] (by decide +kernel) (cons ca2271 (cons ca2282 (cons ca3305 (cons ca3352 (cons ca3353 (cons ca3354 (cons ca3467 (cons ca3468 (cons ca3912 (by simp))))))))))

private def sa3913 : State := ⟨[6143,1123,383,191,31],47,6144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3913 : ¬ Counterexample sa3913 :=
  plan [4,5,0,0,0,0] sa3913 (by decide +kernel)

private def sa3919 : State := ⟨[11903,1123,383,191],43,11904⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3919 : ¬ Counterexample sa3919 :=
  plan [0] sa3919 (by decide +kernel)

private def sa3920 : State := ⟨[4583,1123,383,31],39,4584⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3920 : ¬ Counterexample sa3920 :=
  plan [3,4,0,0] sa3920 (by decide +kernel)

private def sa3926 : State := ⟨[131071,8191,2297,1123,191,31],67,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3926 : ¬ Counterexample sa3926 :=
  plan [7,0,0,5,0,5,0,6,0,0,0,0,0,4,0,0,0,0] sa3926 (by decide +kernel)

private def sa3946 : State := ⟨[524287,131071,63487,8191,2297,1123,191],97,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3946 : ¬ Counterexample sa3946 :=
  plan [0] sa3946 (by decide +kernel)

private def sa3949 : State := ⟨[1048447,524287,143743,131071,63487,2297,191],111,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3949 : ¬ Counterexample sa3949 :=
  plan [6,0,5,0,5,0,0,0,0,5,0,5,4,3,0,0,4,0,7,6,0,4,0,0,0,0,7,3,0,3,0,0,0,0,6,6,0,3,0,0,0,0,0,0,0,0,0,3,0,0] sa3949 (by decide +kernel)

private def sa3999 : State := ⟨[4194271,524287,143743,63487,8191,2297,191],109,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3999 : ¬ Counterexample sa3999 :=
  plan [0] sa3999 (by decide +kernel)

private def sa4000 : State := ⟨[1149943,524287,131071,63487,8191,2297,191],107,1149944⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4000 : ¬ Counterexample sa4000 :=
  plan [3,0] sa4000 (by decide +kernel)

private def sa4002 : State := ⟨[1048573,143743,131071,63487,8191,2297,191],105,1048574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4002 : ¬ Counterexample sa4002 :=
  plan [4,0,4,0,0] sa4002 (by decide +kernel)

private def sa3948 : State := ⟨[524287,143743,131071,63487,8191,2297,191],104,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3948 : ¬ Counterexample sa3948 :=
  step sa3948 [sa3949,sa3999,sa4000,sa4002] (by decide +kernel) (cons ca3949 (cons ca3999 (cons ca4000 (cons ca4002 (by simp)))))

private def sa4007 : State := ⟨[262111,143743,131071,63487,2297,191],90,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4007 : ¬ Counterexample sa4007 :=
  plan [4,0,4,4,3,0,0,0] sa4007 (by decide +kernel)

private def sa4015 : State := ⟨[1048447,143743,131071,63487,2297,191],92,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4015 : ¬ Counterexample sa4015 :=
  plan [0] sa4015 (by decide +kernel)

private def sa4016 : State := ⟨[1149943,131071,63487,8191,2297,191],88,1149944⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4016 : ¬ Counterexample sa4016 :=
  plan [0] sa4016 (by decide +kernel)

private def sa3947 : State := ⟨[143743,131071,63487,8191,2297,191],85,143744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3947 : ¬ Counterexample sa3947 :=
  step sa3947 [sa3948,sa4007,sa4015,sa4016] (by decide +kernel) (cons ca3948 (cons ca4007 (cons ca4015 (cons ca4016 (by simp)))))

private def sa4017 : State := ⟨[262111,131071,63487,2297,1123,191],83,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4017 : ¬ Counterexample sa4017 :=
  plan [4,3,0,3,3,0] sa4017 (by decide +kernel)

private def sa4023 : State := ⟨[1048447,131071,63487,2297,1123,191],85,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4023 : ¬ Counterexample sa4023 :=
  plan [0] sa4023 (by decide +kernel)

private def sa3945 : State := ⟨[131071,63487,8191,2297,1123,191],78,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3945 : ¬ Counterexample sa3945 :=
  step sa3945 [sa3946,sa3947,sa4017,sa4023] (by decide +kernel) (cons ca3946 (cons ca3947 (cons ca4017 (cons ca4023 (by simp)))))

private def sa4024 : State := ⟨[524287,63487,8191,2297,1123,191],80,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4024 : ¬ Counterexample sa4024 :=
  plan [0] sa4024 (by decide +kernel)

private def sa4025 : State := ⟨[143743,63487,8191,2297,191],68,143744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4025 : ¬ Counterexample sa4025 :=
  plan [5,0,5,0,0,4,4,0,0,0,0] sa4025 (by decide +kernel)

private def sa4036 : State := ⟨[262111,63487,2297,1123,191],66,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4036 : ¬ Counterexample sa4036 :=
  plan [0] sa4036 (by decide +kernel)

private def sa3944 : State := ⟨[63487,8191,2297,1123,191],61,63488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3944 : ¬ Counterexample sa3944 :=
  step sa3944 [sa3945,sa4024,sa4025,sa4036] (by decide +kernel) (cons ca3945 (cons ca4024 (cons ca4025 (cons ca4036 (by simp)))))

private def sa4037 : State := ⟨[253951,8191,2297,1123,191],63,253952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4037 : ¬ Counterexample sa4037 :=
  plan [0] sa4037 (by decide +kernel)

private def sa4038 : State := ⟨[143743,8191,2297,191,31],57,143744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4038 : ¬ Counterexample sa4038 :=
  plan [4,0,0] sa4038 (by decide +kernel)

private def sa4041 : State := ⟨[278503,8191,2297,191],53,278504⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4041 : ¬ Counterexample sa4041 :=
  plan [0] sa4041 (by decide +kernel)

private def sa4042 : State := ⟨[262111,2297,1123,191,31],55,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4042 : ¬ Counterexample sa4042 :=
  plan [0] sa4042 (by decide +kernel)

private def sa3925 : State := ⟨[8191,2297,1123,191,31],50,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3925 : ¬ Counterexample sa3925 :=
  step sa3925 [sa3926,sa3944,sa4037,sa4038,sa4041,sa4042] (by decide +kernel) (cons ca3926 (cons ca3944 (cons ca4037 (cons ca4038 (cons ca4041 (cons ca4042 (by simp)))))))

private def sa4043 : State := ⟨[63487,2297,1123,191],48,63488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4043 : ¬ Counterexample sa4043 :=
  plan [0] sa4043 (by decide +kernel)

private def sa4044 : State := ⟨[9187,1123,191,31],39,9188⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4044 : ¬ Counterexample sa4044 :=
  plan [5,0,5,0,0,0,0] sa4044 (by decide +kernel)

private def sa3924 : State := ⟨[2297,1123,191,31],37,2298⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3924 : ¬ Counterexample sa3924 :=
  step sa3924 [sa3925,sa4043,sa4044] (by decide +kernel) (cons ca3925 (cons ca4043 (cons ca4044 (by simp))))

private def sa4051 : State := ⟨[6737,383,191,31],37,6738⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4051 : ¬ Counterexample sa4051 :=
  plan [4,4,0,0,0] sa4051 (by decide +kernel)

private def sa2265 : State := ⟨[1123,383,191,3,31],36,1124⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca2265 : ¬ Counterexample sa2265 :=
  step sa2265 [sa2266,sa2270,sa3913,sa3919,sa3920,sa3924,sa4051] (by decide +kernel) (cons ca2266 (cons ca2270 (cons ca3913 (cons ca3919 (cons ca3920 (cons ca3924 (cons ca4051 (by simp))))))))

private def sa4056 : State := ⟨[3371,383,191,31],36,3372⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4056 : ¬ Counterexample sa4056 :=
  plan [0] sa4056 (by decide +kernel)

private def sa4058 : State := ⟨[8191,1531,281,191,3,31],49,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4058 : ¬ Counterexample sa4058 :=
  plan [0] sa4058 (by decide +kernel)

private def sa4060 : State := ⟨[8191,3967,1531,281,191,3],56,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4060 : ¬ Counterexample sa4060 :=
  plan [6,0,0,0,0] sa4060 (by decide +kernel)

private def sa4065 : State := ⟨[6143,3967,1531,281,191],54,6144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4065 : ¬ Counterexample sa4065 :=
  plan [5,0,4,6,0,0,0,6,0,0,6,0,4,0,5,0,0,0,0,0,0,0,0] sa4065 (by decide +kernel)

private def sa4088 : State := ⟨[4583,3967,1531,281],46,4584⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4088 : ¬ Counterexample sa4088 :=
  plan [4,0,4,6,0,0,0,7,0,6,0,4,4,0,0,0,0,6,4,0,4,4,0,4,0,5,0,0,0,0,0,2,0,0,0,6,0,0,5,4,0,3,0,0,0,0,0] sa4088 (by decide +kernel)

private def sa4135 : State := ⟨[13487,3967,1531,191],47,13488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4135 : ¬ Counterexample sa4135 :=
  plan [0] sa4135 (by decide +kernel)

private def sa4136 : State := ⟨[18371,3967,281,191],45,18372⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4136 : ¬ Counterexample sa4136 :=
  plan [0] sa4136 (by decide +kernel)

private def sa4137 : State := ⟨[7933,1531,281,191,3],44,7934⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4137 : ¬ Counterexample sa4137 :=
  plan [5,6,0,0,0,6,0,0,0,0,0,0] sa4137 (by decide +kernel)

private def sa4149 : State := ⟨[23801,1531,281,191],44,23802⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4149 : ¬ Counterexample sa4149 :=
  plan [0] sa4149 (by decide +kernel)

private def sa4059 : State := ⟨[3967,1531,281,191,3],43,3968⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4059 : ¬ Counterexample sa4059 :=
  step sa4059 [sa4060,sa4065,sa4088,sa4135,sa4136,sa4137,sa4149] (by decide +kernel) (cons ca4060 (cons ca4065 (cons ca4088 (cons ca4135 (cons ca4136 (cons ca4137 (cons ca4149 (by simp))))))))

private def sa4150 : State := ⟨[6143,1531,281,191,31],47,6144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4150 : ¬ Counterexample sa4150 :=
  plan [0] sa4150 (by decide +kernel)

private def sa4151 : State := ⟨[11903,1531,281,191],43,11904⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4151 : ¬ Counterexample sa4151 :=
  plan [0] sa4151 (by decide +kernel)

private def sa4152 : State := ⟨[4583,1531,281,31],39,4584⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4152 : ¬ Counterexample sa4152 :=
  plan [0] sa4152 (by decide +kernel)

private def sa4154 : State := ⟨[8191,3371,1531,191,31],51,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4154 : ¬ Counterexample sa4154 :=
  plan [0] sa4154 (by decide +kernel)

private def sa4156 : State := ⟨[8191,3967,3371,1531,191],58,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4156 : ¬ Counterexample sa4156 :=
  plan [0] sa4156 (by decide +kernel)

private def sa4159 : State := ⟨[131071,8191,7933,3371,1531,191],76,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4159 : ¬ Counterexample sa4159 :=
  plan [5,0,0,0] sa4159 (by decide +kernel)

private def sa4165 : State := ⟨[524287,131071,48991,8191,7933,3371,191],100,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4165 : ¬ Counterexample sa4165 :=
  plan [6,5,6,0,6,0,0,6,0,0,5,3,4,0,0,0,3,2,0,4,0,0,0,5,5,0,0,0,0,0,0,4,0,0,5,0,4,0,3,3,0,0,0,3,0] sa4165 (by decide +kernel)

private def sa4210 : State := ⟨[1015423,131071,48991,8191,3371,191],88,1015424⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4210 : ¬ Counterexample sa4210 :=
  plan [0] sa4210 (by decide +kernel)

private def sa4211 : State := ⟨[262111,131071,48991,7933,3371,191],86,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4211 : ¬ Counterexample sa4211 :=
  plan [4,5,0,6,0,0,5,3,4,0,0,0,3,2,0,4,0,0,0] sa4211 (by decide +kernel)

private def sa4230 : State := ⟨[1048447,131071,48991,7933,3371,191],88,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4230 : ¬ Counterexample sa4230 :=
  plan [0] sa4230 (by decide +kernel)

private def sa4164 : State := ⟨[131071,48991,8191,7933,3371,191],81,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4164 : ¬ Counterexample sa4164 :=
  step sa4164 [sa4165,sa4210,sa4211,sa4230] (by decide +kernel) (cons ca4165 (cons ca4210 (cons ca4211 (cons ca4230 (by simp)))))

private def sa4231 : State := ⟨[524287,48991,8191,7933,3371,191],83,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4231 : ¬ Counterexample sa4231 :=
  plan [0] sa4231 (by decide +kernel)

private def sa4232 : State := ⟨[1015423,48991,8191,3371,191],71,1015424⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4232 : ¬ Counterexample sa4232 :=
  plan [0] sa4232 (by decide +kernel)

private def sa4233 : State := ⟨[262111,48991,7933,3371,191],69,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4233 : ¬ Counterexample sa4233 :=
  plan [5,0,0,4,4,0,0,0] sa4233 (by decide +kernel)

private def sa4241 : State := ⟨[1048447,48991,7933,3371,191],71,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4241 : ¬ Counterexample sa4241 :=
  plan [0] sa4241 (by decide +kernel)

private def sa4163 : State := ⟨[48991,8191,7933,3371,191],64,48992⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4163 : ¬ Counterexample sa4163 :=
  step sa4163 [sa4164,sa4231,sa4232,sa4233,sa4241] (by decide +kernel) (cons ca4164 (cons ca4231 (cons ca4232 (cons ca4233 (cons ca4241 (by simp))))))

private def sa4242 : State := ⟨[195967,8191,7933,3371,191],66,195968⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4242 : ¬ Counterexample sa4242 :=
  plan [0] sa4242 (by decide +kernel)

private def sa4243 : State := ⟨[63463,8191,3371,1531,191],62,63464⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4243 : ¬ Counterexample sa4243 :=
  plan [6,7,0,5,5,5,0,4,0,3,3,0,0,0,3,0,3,0,0,0,5,6,0,0,0,0,0,5,6,0,0,0,5,0,0,0,0,0,0,0,5,0,4,0,0,0,0] sa4243 (by decide +kernel)

private def sa4290 : State := ⟨[262111,7933,3371,1531,191],64,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4290 : ¬ Counterexample sa4290 :=
  plan [0] sa4290 (by decide +kernel)

private def sa4158 : State := ⟨[8191,7933,3371,1531,191],59,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4158 : ¬ Counterexample sa4158 :=
  step sa4158 [sa4159,sa4163,sa4242,sa4243,sa4290] (by decide +kernel) (cons ca4159 (cons ca4163 (cons ca4242 (cons ca4243 (cons ca4290 (by simp))))))

private def sa4291 : State := ⟨[48991,7933,3371,191],51,48992⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4291 : ¬ Counterexample sa4291 :=
  plan [0] sa4291 (by decide +kernel)

private def sa4292 : State := ⟨[63463,3371,1531,191],49,63464⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4292 : ¬ Counterexample sa4292 :=
  plan [0] sa4292 (by decide +kernel)

private def sa4157 : State := ⟨[7933,3371,1531,191],46,7934⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4157 : ¬ Counterexample sa4157 :=
  step sa4157 [sa4158,sa4291,sa4292] (by decide +kernel) (cons ca4158 (cons ca4291 (cons ca4292 (by simp))))

private def sa4155 : State := ⟨[3967,3371,1531,191],45,3968⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4155 : ¬ Counterexample sa4155 :=
  step sa4155 [sa4156,sa4157] (by decide +kernel) (cons ca4156 (cons ca4157 (by simp)))

private def sa4153 : State := ⟨[3371,1531,191,31],38,3372⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4153 : ¬ Counterexample sa4153 :=
  step sa4153 [sa4154,sa4155] (by decide +kernel) (cons ca4154 (cons ca4155 (by simp)))

private def sa4293 : State := ⟨[13487,1531,191,31],40,13488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4293 : ¬ Counterexample sa4293 :=
  plan [0] sa4293 (by decide +kernel)

private def sa4295 : State := ⟨[8191,3061,281,191,3,31],50,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4295 : ¬ Counterexample sa4295 :=
  plan [7,0,0,0,0,4,0,0] sa4295 (by decide +kernel)

private def sa4304 : State := ⟨[8191,3967,3061,281,191,3],57,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4304 : ¬ Counterexample sa4304 :=
  plan [8,0,4,0,0,0,0,0,8,0,0,0,0,0,6,4,0,0,0,0,6,5,5,0,4,0,0,0,0,0,0,0,0] sa4304 (by decide +kernel)

private def sa4337 : State := ⟨[6143,3967,3061,281,191],55,6144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4337 : ¬ Counterexample sa4337 :=
  plan [5,0,0,0] sa4337 (by decide +kernel)

private def sa4341 : State := ⟨[4583,3967,3061,281],47,4584⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4341 : ¬ Counterexample sa4341 :=
  plan [6,0,0,5,0,0,4,3,4,0,3,0,0,0] sa4341 (by decide +kernel)

private def sa4355 : State := ⟨[36671,3967,3061,281],50,36672⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4355 : ¬ Counterexample sa4355 :=
  plan [0] sa4355 (by decide +kernel)

private def sa4356 : State := ⟨[13487,3967,3061,191],48,13488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4356 : ¬ Counterexample sa4356 :=
  plan [0] sa4356 (by decide +kernel)

private def sa4357 : State := ⟨[53951,3967,3061,191],50,53952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4357 : ¬ Counterexample sa4357 :=
  plan [0] sa4357 (by decide +kernel)

private def sa4359 : State := ⟨[131071,6121,3967,281,191,3],62,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4359 : ¬ Counterexample sa4359 :=
  plan [0] sa4359 (by decide +kernel)

private def sa4360 : State := ⟨[36671,6121,3967,281],51,36672⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4360 : ¬ Counterexample sa4360 :=
  plan [0] sa4360 (by decide +kernel)

private def sa4361 : State := ⟨[13487,6121,3967,191],49,13488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4361 : ¬ Counterexample sa4361 :=
  plan [6,5,6,0,6,0,0,0,5,0,0,0,0,0,0,0,0,4,4,4,0,0,0,0,0] sa4361 (by decide +kernel)

private def sa4386 : State := ⟨[53951,6121,3967,191],51,53952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4386 : ¬ Counterexample sa4386 :=
  plan [0] sa4386 (by decide +kernel)

private def sa4387 : State := ⟨[107903,6121,3967,191],52,107904⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4387 : ¬ Counterexample sa4387 :=
  plan [0] sa4387 (by decide +kernel)

private def sa4388 : State := ⟨[126943,6121,281,191,3],50,126944⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4388 : ¬ Counterexample sa4388 :=
  plan [0] sa4388 (by decide +kernel)

private def sa4389 : State := ⟨[23801,6121,281,191],46,23802⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4389 : ¬ Counterexample sa4389 :=
  plan [4,0,0] sa4389 (by decide +kernel)

private def sa4393 : State := ⟨[524287,12241,3967,281,191,3],65,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4393 : ¬ Counterexample sa4393 :=
  plan [10,5,0,0,4,0,3,0,6,0,0,5,0,0,0,0,0,0,0,0,5,0,0,0,0] sa4393 (by decide +kernel)

private def sa4418 : State := ⟨[786431,12241,3967,281,191],64,786432⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4418 : ¬ Counterexample sa4418 :=
  plan [0] sa4418 (by decide +kernel)

private def sa4419 : State := ⟨[863231,12241,3967,191],56,863232⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4419 : ¬ Counterexample sa4419 :=
  plan [0] sa4419 (by decide +kernel)

private def sa4420 : State := ⟨[429367,12241,3967,3],49,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4420 : ¬ Counterexample sa4420 :=
  plan [6,8,5,0,3,0,0,4,0,0,5,5,0,0,0,0,0,0,7,6,0,0,0,0,7,3,0,0,0,0,0,0,0,0,0,0,0,0] sa4420 (by decide +kernel)

private def sa4458 : State := ⟨[644051,12241,3967],48,644052⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4458 : ¬ Counterexample sa4458 :=
  plan [0] sa4458 (by decide +kernel)

private def sa4459 : State := ⟨[1288103,12241,3967],49,1288104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4459 : ¬ Counterexample sa4459 :=
  plan [0] sa4459 (by decide +kernel)

private def sa4460 : State := ⟨[2031103,12241,281,191,3],55,2031104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4460 : ¬ Counterexample sa4460 :=
  plan [0] sa4460 (by decide +kernel)

private def sa4463 : State := ⟨[786431,524287,391711,3967,281,191],88,786432⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4463 : ¬ Counterexample sa4463 :=
  plan [5,4,2,2,0,0] sa4463 (by decide +kernel)

private def sa4469 : State := ⟨[863231,524287,391711,3967,191],80,863232⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4469 : ¬ Counterexample sa4469 :=
  plan [6,5,0,0,4,0,0,0,0,4,0,0] sa4469 (by decide +kernel)

private def sa4481 : State := ⟨[644051,524287,391711,3967],72,644052⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4481 : ¬ Counterexample sa4481 :=
  plan [3,0] sa4481 (by decide +kernel)

private def sa4483 : State := ⟨[1288103,524287,391711,3967],73,1288104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4483 : ¬ Counterexample sa4483 :=
  plan [0] sa4483 (by decide +kernel)

private def sa4484 : State := ⟨[2031103,524287,391711,281,191,3],79,2031104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4484 : ¬ Counterexample sa4484 :=
  plan [4,0,0] sa4484 (by decide +kernel)

private def sa4487 : State := ⟨[783421,524287,3967,281,191,3],71,783422⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4487 : ¬ Counterexample sa4487 :=
  plan [9,0,6,6,0,2,0,0,0,0,5,0,3,0,0,0,0,0,4,0,3,4,0,0,6,0,0,0,0] sa4487 (by decide +kernel)

private def sa4516 : State := ⟨[1048573,391711,3967,281,191,3],71,1048574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4516 : ¬ Counterexample sa4516 :=
  plan [7,0,3,0,5,0,3,0,0,0,0] sa4516 (by decide +kernel)

private def sa4527 : State := ⟨[3145721,391711,3967,281,191],71,3145722⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4527 : ¬ Counterexample sa4527 :=
  plan [0] sa4527 (by decide +kernel)

private def sa4462 : State := ⟨[524287,391711,3967,281,191,3],70,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4462 : ¬ Counterexample sa4462 :=
  step sa4462 [sa4463,sa4469,sa4481,sa4483,sa4484,sa4487,sa4516,sa4527] (by decide +kernel) (cons ca4463 (cons ca4469 (cons ca4481 (cons ca4483 (cons ca4484 (cons ca4487 (cons ca4516 (cons ca4527 (by simp)))))))))

private def sa4528 : State := ⟨[786431,391711,3967,281,191],69,786432⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4528 : ¬ Counterexample sa4528 :=
  plan [3,0] sa4528 (by decide +kernel)

private def sa4530 : State := ⟨[863231,391711,3967,191],61,863232⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4530 : ¬ Counterexample sa4530 :=
  plan [0] sa4530 (by decide +kernel)

private def sa4531 : State := ⟨[429367,391711,3967,3],54,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4531 : ¬ Counterexample sa4531 :=
  plan [6,2,4,0,0,6,0,0,4,0,4,4,0,0,0,0,0] sa4531 (by decide +kernel)

private def sa4548 : State := ⟨[644051,391711,3967],53,644052⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4548 : ¬ Counterexample sa4548 :=
  plan [0] sa4548 (by decide +kernel)

private def sa4549 : State := ⟨[1288103,391711,3967],54,1288104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4549 : ¬ Counterexample sa4549 :=
  plan [0] sa4549 (by decide +kernel)

private def sa4550 : State := ⟨[2031103,391711,281,191,3],60,2031104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4550 : ¬ Counterexample sa4550 :=
  plan [0] sa4550 (by decide +kernel)

private def sa4551 : State := ⟨[783421,3967,281,191,3],52,783422⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4551 : ¬ Counterexample sa4551 :=
  plan [6,4,4,0,0,0,5,4,0,4,0,0,0,0,0,0] sa4551 (by decide +kernel)

private def sa4461 : State := ⟨[391711,3967,281,191,3],51,391712⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4461 : ¬ Counterexample sa4461 :=
  step sa4461 [sa4462,sa4528,sa4530,sa4531,sa4548,sa4549,sa4550,sa4551] (by decide +kernel) (cons ca4462 (cons ca4528 (cons ca4530 (cons ca4531 (cons ca4548 (cons ca4549 (cons ca4550 (cons ca4551 (by simp)))))))))

private def sa4567 : State := ⟨[1566847,3967,281,191,3],53,1566848⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4567 : ¬ Counterexample sa4567 :=
  plan [0] sa4567 (by decide +kernel)

private def sa4392 : State := ⟨[12241,3967,281,191,3],46,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4392 : ¬ Counterexample sa4392 :=
  step sa4392 [sa4393,sa4418,sa4419,sa4420,sa4458,sa4459,sa4460,sa4461,sa4567] (by decide +kernel) (cons ca4393 (cons ca4418 (cons ca4419 (cons ca4420 (cons ca4458 (cons ca4459 (cons ca4460 (cons ca4461 (cons ca4567 (by simp))))))))))

private def sa4358 : State := ⟨[6121,3967,281,191,3],45,6122⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4358 : ¬ Counterexample sa4358 :=
  step sa4358 [sa4359,sa4360,sa4361,sa4386,sa4387,sa4388,sa4389,sa4392] (by decide +kernel) (cons ca4359 (cons ca4360 (cons ca4361 (cons ca4386 (cons ca4387 (cons ca4388 (cons ca4389 (cons ca4392 (by simp)))))))))

private def sa4571 : State := ⟨[786431,524287,8191,7933,3061,281,191],95,786432⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4571 : ¬ Counterexample sa4571 :=
  plan [5,2,0,3,2] sa4571 (by decide +kernel)

private def sa4576 : State := ⟨[9388031,524287,8191,7933,3061,281],91,9388032⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4576 : ¬ Counterexample sa4576 :=
  plan [0] sa4576 (by decide +kernel)

private def sa4577 : State := ⟨[863231,524287,8191,7933,3061,191],87,863232⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4577 : ¬ Counterexample sa4577 :=
  plan [5,0,4,0,0,0] sa4577 (by decide +kernel)

private def sa4583 : State := ⟨[1288103,524287,8191,7933,3061],80,1288104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4583 : ¬ Counterexample sa4583 :=
  plan [0] sa4583 (by decide +kernel)

private def sa4584 : State := ⟨[2350847,524287,8191,7933,281,191],85,2350848⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4584 : ¬ Counterexample sa4584 :=
  plan [3,0] sa4584 (by decide +kernel)

private def sa4586 : State := ⟨[2338603,524287,8191,7933,281,3],79,2338604⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4586 : ¬ Counterexample sa4586 :=
  plan [4,0,2] sa4586 (by decide +kernel)

private def sa4589 : State := ⟨[10321691,524287,8191,7933,191],79,10321692⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4589 : ¬ Counterexample sa4589 :=
  plan [0] sa4589 (by decide +kernel)

private def sa4590 : State := ⟨[1015423,524287,8191,3061,281,191,3],84,1015424⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4590 : ¬ Counterexample sa4590 :=
  plan [9,4,0,0,3,0,0,0,5,0,0,0,5,4,4,0,0,0,0,0,8,4,0,4,0,0,3,2,0,0,0,6,0,0,0,0] sa4590 (by decide +kernel)

private def sa4626 : State := ⟨[761567,524287,8191,3061,281,191],82,761568⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4626 : ¬ Counterexample sa4626 :=
  plan [5,4,0,4,0,0,0,5,3,0,0,5,4,2,0,2,0] sa4626 (by decide +kernel)

private def sa4643 : State := ⟨[1048447,524287,7933,3061,281,191,3],84,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4643 : ¬ Counterexample sa4643 :=
  plan [7,3,0,0,2,3,0,3,2] sa4643 (by decide +kernel)

private def sa4652 : State := ⟨[1048573,8191,7933,3061,281,191,3],78,1048574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4652 : ¬ Counterexample sa4652 :=
  plan [7,3,0,0,0,0,3,0] sa4652 (by decide +kernel)

private def sa4660 : State := ⟨[3145721,8191,7933,3061,281,191],78,3145722⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4660 : ¬ Counterexample sa4660 :=
  plan [2] sa4660 (by decide +kernel)

private def sa4570 : State := ⟨[524287,8191,7933,3061,281,191,3],77,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4570 : ¬ Counterexample sa4570 :=
  step sa4570 [sa4571,sa4576,sa4577,sa4583,sa4584,sa4586,sa4589,sa4590,sa4626,sa4643,sa4652,sa4660] (by decide +kernel) (cons ca4571 (cons ca4576 (cons ca4577 (cons ca4583 (cons ca4584 (cons ca4586 (cons ca4589 (cons ca4590 (cons ca4626 (cons ca4643 (cons ca4652 (cons ca4660 (by simp)))))))))))))

private def sa4661 : State := ⟨[786431,8191,7933,3061,281,191],76,786432⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4661 : ¬ Counterexample sa4661 :=
  plan [5,0,5,3,0,2,0,4,2,3,2] sa4661 (by decide +kernel)

private def sa4672 : State := ⟨[863231,8191,7933,3061,191],68,863232⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4672 : ¬ Counterexample sa4672 :=
  plan [6,0,6,0,4,0,4,2,0,3,0,0,5,0,2,4,2,2,0] sa4672 (by decide +kernel)

private def sa4691 : State := ⟨[429367,8191,7933,3061,3],61,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4691 : ¬ Counterexample sa4691 :=
  plan [5,0,0,0] sa4691 (by decide +kernel)

private def sa4695 : State := ⟨[644051,8191,7933,3061],60,644052⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4695 : ¬ Counterexample sa4695 :=
  plan [4,3,0,0] sa4695 (by decide +kernel)

private def sa4699 : State := ⟨[1288103,8191,7933,3061],61,1288104⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4699 : ¬ Counterexample sa4699 :=
  plan [0] sa4699 (by decide +kernel)

private def sa4700 : State := ⟨[587711,8191,7933,281,191],64,587712⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4700 : ¬ Counterexample sa4700 :=
  plan [4,3,0,3,2] sa4700 (by decide +kernel)

private def sa4705 : State := ⟨[2350847,8191,7933,281,191],66,2350848⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4705 : ¬ Counterexample sa4705 :=
  plan [0] sa4705 (by decide +kernel)

private def sa4706 : State := ⟨[2338603,8191,7933,281,3],60,2338604⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4706 : ¬ Counterexample sa4706 :=
  plan [0] sa4706 (by decide +kernel)

private def sa4707 : State := ⟨[1015423,8191,3061,281,191,3],65,1015424⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4707 : ¬ Counterexample sa4707 :=
  plan [6,0,0,0,10,0,4,0,3,0,3,0,4,0,0,0,0,8,0,3,0,4,3,0,0,0,0,0,0] sa4707 (by decide +kernel)

private def sa4736 : State := ⟨[761567,8191,3061,281,191],63,761568⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4736 : ¬ Counterexample sa4736 :=
  plan [4,0,4,0,3,3,0] sa4736 (by decide +kernel)

private def sa4743 : State := ⟨[1048447,7933,3061,281,191,3],65,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4743 : ¬ Counterexample sa4743 :=
  plan [7,0,0,0,4,0,2,0] sa4743 (by decide +kernel)

private def sa4569 : State := ⟨[8191,7933,3061,281,191,3],58,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4569 : ¬ Counterexample sa4569 :=
  step sa4569 [sa4570,sa4661,sa4672,sa4691,sa4695,sa4699,sa4700,sa4705,sa4706,sa4707,sa4736,sa4743] (by decide +kernel) (cons ca4570 (cons ca4661 (cons ca4672 (cons ca4691 (cons ca4695 (cons ca4699 (cons ca4700 (cons ca4705 (cons ca4706 (cons ca4707 (cons ca4736 (cons ca4743 (by simp)))))))))))))

private def sa4751 : State := ⟨[36671,7933,3061,281],51,36672⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4751 : ¬ Counterexample sa4751 :=
  plan [0] sa4751 (by decide +kernel)

private def sa4752 : State := ⟨[13487,7933,3061,191],49,13488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4752 : ¬ Counterexample sa4752 :=
  plan [0] sa4752 (by decide +kernel)

private def sa4753 : State := ⟨[53951,7933,3061,191],51,53952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4753 : ¬ Counterexample sa4753 :=
  plan [0] sa4753 (by decide +kernel)

private def sa4754 : State := ⟨[107903,7933,3061,191],52,107904⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4754 : ¬ Counterexample sa4754 :=
  plan [0] sa4754 (by decide +kernel)

private def sa4755 : State := ⟨[63463,3061,281,191,3],48,63464⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4755 : ¬ Counterexample sa4755 :=
  plan [0] sa4755 (by decide +kernel)

private def sa4568 : State := ⟨[7933,3061,281,191,3],45,7934⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4568 : ¬ Counterexample sa4568 :=
  step sa4568 [sa4569,sa4751,sa4752,sa4753,sa4754,sa4755] (by decide +kernel) (cons ca4569 (cons ca4751 (cons ca4752 (cons ca4753 (cons ca4754 (cons ca4755 (by simp)))))))

private def sa4756 : State := ⟨[23801,3061,281,191],45,23802⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4756 : ¬ Counterexample sa4756 :=
  plan [0] sa4756 (by decide +kernel)

private def sa4303 : State := ⟨[3967,3061,281,191,3],44,3968⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4303 : ¬ Counterexample sa4303 :=
  step sa4303 [sa4304,sa4337,sa4341,sa4355,sa4356,sa4357,sa4358,sa4568,sa4756] (by decide +kernel) (cons ca4304 (cons ca4337 (cons ca4341 (cons ca4355 (cons ca4356 (cons ca4357 (cons ca4358 (cons ca4568 (cons ca4756 (by simp))))))))))

private def sa4757 : State := ⟨[6143,3061,281,191,31],48,6144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4757 : ¬ Counterexample sa4757 :=
  plan [5,6,0,0,0,5,0,0,5,0,0,0,0,0] sa4757 (by decide +kernel)

private def sa4771 : State := ⟨[11903,3061,281,191],44,11904⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4771 : ¬ Counterexample sa4771 :=
  plan [0] sa4771 (by decide +kernel)

private def sa4773 : State := ⟨[8191,4583,3061,281,31],53,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4773 : ¬ Counterexample sa4773 :=
  plan [6,0,0,0,6,0,0,0,0] sa4773 (by decide +kernel)

private def sa4782 : State := ⟨[34843,4583,3061],42,34844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4782 : ¬ Counterexample sa4782 :=
  plan [0] sa4782 (by decide +kernel)

private def sa4784 : State := ⟨[63487,6121,4583,281],52,63488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4784 : ¬ Counterexample sa4784 :=
  plan [0] sa4784 (by decide +kernel)

private def sa4785 : State := ⟨[34843,6121,4583],43,34844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4785 : ¬ Counterexample sa4785 :=
  plan [0] sa4785 (by decide +kernel)

private def sa4786 : State := ⟨[73327,6121,281,31],45,73328⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4786 : ¬ Counterexample sa4786 :=
  plan [0] sa4786 (by decide +kernel)

private def sa4788 : State := ⟨[131071,12241,4583,281,31],59,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4788 : ¬ Counterexample sa4788 :=
  plan [0] sa4788 (by decide +kernel)

private def sa4789 : State := ⟨[63487,12241,4583,281],53,63488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4789 : ¬ Counterexample sa4789 :=
  plan [7,5,0,0,0,6,6,5,4,4,0,0,0,0,3,4,0,3,0,3,0,0,0,0,2,0,0,5,4,0,4,4,0,3,5,0,0,4,0,0,0,0,0,0] sa4789 (by decide +kernel)

private def sa4833 : State := ⟨[253951,12241,4583,281],55,253952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4833 : ¬ Counterexample sa4833 :=
  plan [0] sa4833 (by decide +kernel)

private def sa4834 : State := ⟨[34843,12241,4583],44,34844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4834 : ¬ Counterexample sa4834 :=
  plan [8,7,5,0,0,4,0,0,3,0,4,0,3,0,0,4,0,5,0,0,4,3,0,0,0,4,0,0,2,0,5,0,5,0,5,3,0,0,4,0,0,0,4,0,0] sa4834 (by decide +kernel)

private def sa4879 : State := ⟨[73327,12241,281,31],46,73328⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4879 : ¬ Counterexample sa4879 :=
  plan [6,5,0,5,0,0,0,0,0,5,4,0,4,4,0,0,4,4,0,0,0,0,0,0] sa4879 (by decide +kernel)

private def sa4903 : State := ⟨[293311,12241,281,31],48,293312⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4903 : ¬ Counterexample sa4903 :=
  plan [0] sa4903 (by decide +kernel)

private def sa4904 : State := ⟨[97927,4583,281,31],45,97928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4904 : ¬ Counterexample sa4904 :=
  plan [5,5,0,0,0,0,0] sa4904 (by decide +kernel)

private def sa4787 : State := ⟨[12241,4583,281,31],42,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4787 : ¬ Counterexample sa4787 :=
  step sa4787 [sa4788,sa4789,sa4833,sa4834,sa4879,sa4903,sa4904] (by decide +kernel) (cons ca4788 (cons ca4789 (cons ca4833 (cons ca4834 (cons ca4879 (cons ca4903 (cons ca4904 (by simp))))))))

private def sa4783 : State := ⟨[6121,4583,281,31],41,6122⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4783 : ¬ Counterexample sa4783 :=
  step sa4783 [sa4784,sa4785,sa4786,sa4787] (by decide +kernel) (cons ca4784 (cons ca4785 (cons ca4786 (cons ca4787 (by simp)))))

private def sa4772 : State := ⟨[4583,3061,281,31],40,4584⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4772 : ¬ Counterexample sa4772 :=
  step sa4772 [sa4773,sa4782,sa4783] (by decide +kernel) (cons ca4773 (cons ca4782 (cons ca4783 (by simp))))

private def sa4911 : State := ⟨[3371,3061,191,31],39,3372⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4911 : ¬ Counterexample sa4911 :=
  plan [4,5,0,0,6,4,0,0,0,4,5,0,0,5,2,4,2,2,3,2,0,0,5,0,3,0,0] sa4911 (by decide +kernel)

private def sa4938 : State := ⟨[13487,3061,191,31],41,13488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4938 : ¬ Counterexample sa4938 :=
  plan [0] sa4938 (by decide +kernel)

private def sa4941 : State := ⟨[63487,8191,6121,281,191,3],62,63488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4941 : ¬ Counterexample sa4941 :=
  plan [0] sa4941 (by decide +kernel)

private def sa4944 : State := ⟨[131071,12241,11903,8191,281,191],76,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4944 : ¬ Counterexample sa4944 :=
  plan [0] sa4944 (by decide +kernel)

private def sa4945 : State := ⟨[262111,12241,11903,281,191],64,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4945 : ¬ Counterexample sa4945 :=
  plan [0] sa4945 (by decide +kernel)

private def sa4950 : State := ⟨[3047167,1048447,524287,131071,24481,281,191],111,3047168⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4950 : ¬ Counterexample sa4950 :=
  plan [5,0,5,0,0,0,0] sa4950 (by decide +kernel)

private def sa4957 : State := ⟨[18187783,1048447,524287,131071,24481,281],106,18187784⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4957 : ¬ Counterexample sa4957 :=
  plan [0] sa4957 (by decide +kernel)

private def sa4958 : State := ⟨[12534271,1048447,524287,131071,11903,281,191],112,12534272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4958 : ¬ Counterexample sa4958 :=
  plan [0] sa4958 (by decide +kernel)

private def sa4959 : State := ⟨[4194271,1048447,524287,24481,11903,281,191],108,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4959 : ¬ Counterexample sa4959 :=
  plan [5,0,0,0] sa4959 (by decide +kernel)

private def sa4964 : State := ⟨[40886138431,1048573,1048447,131071,24481],110,40886138432⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4964 : ¬ Counterexample sa4964 :=
  plan [5,4,0,0,2,0] sa4964 (by decide +kernel)

private def sa4970 : State := ⟨[42045432031,1048573,1048447,131071,11903],109,42045432032⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4970 : ¬ Counterexample sa4970 :=
  plan [7,7,5,0,4,3,0,0,0,0,3,0,0,0,5,0,0,0,0,3,0,0] sa4970 (by decide +kernel)

private def sa4992 : State := ⟨[298390879231,1048573,1048447,131071,281,191],114,298390879232⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4992 : ¬ Counterexample sa4992 :=
  plan [0] sa4992 (by decide +kernel)

private def sa4993 : State := ⟨[68718952447,1048573,1048447,24481,11903,281,191],123,68718952448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4993 : ¬ Counterexample sa4993 :=
  plan [5,0,2,8,4,0,3,0,0,0,4,0,4,0,0,0,5,0,0,0] sa4993 (by decide +kernel)

private def sa5013 : State := ⟨[56277693127,1048573,1048447,24481,11903],107,56277693128⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5013 : ¬ Counterexample sa5013 :=
  plan [5,0,0,6,4,0,0,0,0,5,0,4,0,0,0] sa5013 (by decide +kernel)

private def sa5028 : State := ⟨[225110772511,1048573,1048447,24481,11903],109,225110772512⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5028 : ¬ Counterexample sa5028 :=
  plan [0] sa5028 (by decide +kernel)

private def sa5029 : State := ⟨[137422045183,1048573,131071,24481,11903,281,191],121,137422045184⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5029 : ¬ Counterexample sa5029 :=
  plan [5,0,0,4,0,0] sa5029 (by decide +kernel)

private def sa5035 : State := ⟨[49918658563,1048573,131071,24481,281,191],106,49918658564⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5035 : ¬ Counterexample sa5035 :=
  plan [7,0,0,3,0,0,5,0,3,0,0] sa5035 (by decide +kernel)

private def sa4963 : State := ⟨[1048573,1048447,131071,24481,11903,281,191],104,1048574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4963 : ¬ Counterexample sa4963 :=
  step sa4963 [sa4964,sa4970,sa4992,sa4993,sa5013,sa5028,sa5029,sa5035] (by decide +kernel) (cons ca4964 (cons ca4970 (cons ca4992 (cons ca4993 (cons ca5013 (cons ca5028 (cons ca5029 (cons ca5035 (by simp)))))))))

private def sa5046 : State := ⟨[16777183,1048447,131071,24481,11903,281,191],108,16777184⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5046 : ¬ Counterexample sa5046 :=
  plan [0] sa5046 (by decide +kernel)

private def sa5047 : State := ⟨[2096893,524287,131071,24481,11903,281,191],104,2096894⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5047 : ¬ Counterexample sa5047 :=
  plan [8,6,5,0,2,0,0,5,0,0,0,0,0,0,0,7,0,0,6,0,0,5,3,3,0,4,3,0,0,2,0,5,3,0,0,0,0,0] sa5047 (by decide +kernel)

private def sa4949 : State := ⟨[1048447,524287,131071,24481,11903,281,191],103,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4949 : ¬ Counterexample sa4949 :=
  step sa4949 [sa4950,sa4957,sa4958,sa4959,sa4963,sa5046,sa5047] (by decide +kernel) (cons ca4950 (cons ca4957 (cons ca4958 (cons ca4959 (cons ca4963 (cons ca5046 (cons ca5047 (by simp))))))))

private def sa5085 : State := ⟨[3047167,524287,131071,24481,8191,281,191],104,3047168⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5085 : ¬ Counterexample sa5085 :=
  plan [0] sa5085 (by decide +kernel)

private def sa5086 : State := ⟨[4194271,524287,24481,11903,8191,281,191],101,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5086 : ¬ Counterexample sa5086 :=
  plan [0] sa5086 (by decide +kernel)

private def sa5087 : State := ⟨[1048573,131071,24481,11903,8191,281,191],97,1048574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5087 : ¬ Counterexample sa5087 :=
  plan [6,4,0,4,0,0,0,0,4,0,0] sa5087 (by decide +kernel)

private def sa4948 : State := ⟨[524287,131071,24481,11903,8191,281,191],96,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4948 : ¬ Counterexample sa4948 :=
  step sa4948 [sa4949,sa5085,sa5086,sa5087] (by decide +kernel) (cons ca4949 (cons ca5085 (cons ca5086 (cons ca5087 (by simp)))))

private def sa5098 : State := ⟨[429367,131071,24481,11903,8191],80,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5098 : ¬ Counterexample sa5098 :=
  plan [5,6,4,0,0,0,0,4,0,0,0,0] sa5098 (by decide +kernel)

private def sa5110 : State := ⟨[1048447,131071,24481,11903,281,191],84,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5110 : ¬ Counterexample sa5110 :=
  plan [5,0,0,0] sa5110 (by decide +kernel)

private def sa5114 : State := ⟨[3047167,131071,24481,8191,281,191],85,3047168⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5114 : ¬ Counterexample sa5114 :=
  plan [0] sa5114 (by decide +kernel)

private def sa4947 : State := ⟨[131071,24481,11903,8191,281,191],77,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4947 : ¬ Counterexample sa4947 :=
  step sa4947 [sa4948,sa5098,sa5110,sa5114] (by decide +kernel) (cons ca4948 (cons ca5098 (cons ca5110 (cons ca5114 (by simp)))))

private def sa5115 : State := ⟨[524287,24481,11903,8191,281,191],79,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5115 : ¬ Counterexample sa5115 :=
  plan [0] sa5115 (by decide +kernel)

private def sa5116 : State := ⟨[429367,24481,11903,8191],63,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5116 : ¬ Counterexample sa5116 :=
  plan [0] sa5116 (by decide +kernel)

private def sa5117 : State := ⟨[262111,24481,11903,281,191],65,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5117 : ¬ Counterexample sa5117 :=
  plan [5,0,4,0,4,4,0,0,0,3,4,0,0] sa5117 (by decide +kernel)

private def sa5130 : State := ⟨[1048447,24481,11903,281,191],67,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5130 : ¬ Counterexample sa5130 :=
  plan [0] sa5130 (by decide +kernel)

private def sa4946 : State := ⟨[24481,11903,8191,281,191],60,24482⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4946 : ¬ Counterexample sa4946 :=
  step sa4946 [sa4947,sa5115,sa5116,sa5117,sa5130] (by decide +kernel) (cons ca4947 (cons ca5115 (cons ca5116 (cons ca5117 (cons ca5130 (by simp))))))

private def sa5131 : State := ⟨[97927,11903,8191,281,191],62,97928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5131 : ¬ Counterexample sa5131 :=
  plan [0] sa5131 (by decide +kernel)

private def sa4943 : State := ⟨[12241,11903,8191,281,191],59,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4943 : ¬ Counterexample sa4943 :=
  step sa4943 [sa4944,sa4945,sa4946,sa5131] (by decide +kernel) (cons ca4944 (cons ca4945 (cons ca4946 (cons ca5131 (by simp)))))

private def sa5132 : State := ⟨[16381,11903,6121,281,191],59,16382⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5132 : ¬ Counterexample sa5132 :=
  plan [0] sa5132 (by decide +kernel)

private def sa4942 : State := ⟨[11903,8191,6121,281,191],58,11904⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4942 : ¬ Counterexample sa4942 :=
  step sa4942 [sa4943,sa5132] (by decide +kernel) (cons ca4943 (cons ca5132 (by simp)))

private def sa5133 : State := ⟨[36671,8191,6121,281,31],57,36672⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5133 : ¬ Counterexample sa5133 :=
  plan [0] sa5133 (by decide +kernel)

private def sa5134 : State := ⟨[34843,8191,6121,191,3],53,34844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5134 : ¬ Counterexample sa5134 :=
  plan [0] sa5134 (by decide +kernel)

private def sa5135 : State := ⟨[13487,8191,6121,191,31],55,13488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5135 : ¬ Counterexample sa5135 :=
  plan [4,0,4,0,0] sa5135 (by decide +kernel)

private def sa5140 : State := ⟨[53951,8191,6121,191,31],57,53952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5140 : ¬ Counterexample sa5140 :=
  plan [0] sa5140 (by decide +kernel)

private def sa5142 : State := ⟨[63487,12241,8191,281,191,3],63,63488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5142 : ¬ Counterexample sa5142 :=
  plan [0] sa5142 (by decide +kernel)

private def sa5143 : State := ⟨[95231,12241,8191,281,191],62,95232⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5143 : ¬ Counterexample sa5143 :=
  plan [0] sa5143 (by decide +kernel)

private def sa5144 : State := ⟨[36671,12241,8191,281,31],58,36672⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5144 : ¬ Counterexample sa5144 :=
  plan [0] sa5144 (by decide +kernel)

private def sa5145 : State := ⟨[34843,12241,8191,191,3],54,34844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5145 : ¬ Counterexample sa5145 :=
  plan [4,0,0] sa5145 (by decide +kernel)

private def sa5149 : State := ⟨[131071,13487,12241,8191,191,31],73,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5149 : ¬ Counterexample sa5149 :=
  plan [0] sa5149 (by decide +kernel)

private def sa5150 : State := ⟨[63487,13487,12241,8191,191],67,63488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5150 : ¬ Counterexample sa5150 :=
  plan [0] sa5150 (by decide +kernel)

private def sa5151 : State := ⟨[16381,13487,12241,191,31],57,16382⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5151 : ¬ Counterexample sa5151 :=
  plan [4,4,4,0,0,0,3,0] sa5151 (by decide +kernel)

private def sa5161 : State := ⟨[524287,131071,24481,13487,8191,191,31],93,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5161 : ¬ Counterexample sa5161 :=
  plan [0] sa5161 (by decide +kernel)

private def sa5163 : State := ⟨[524287,253951,131071,24481,13487,8191,191],106,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5163 : ¬ Counterexample sa5163 :=
  plan [0] sa5163 (by decide +kernel)

private def sa5164 : State := ⟨[262111,253951,131071,24481,13487,191],92,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5164 : ¬ Counterexample sa5164 :=
  plan [5,5,0,0,0,5,5,0,0,5,0,0,0,0,5,5,4,0,6,0,0,0,4,0,0,0,4,0,0,0,0,4,6,0,0,0,6,5,0,4,0,0,0,0,0,0,0] sa5164 (by decide +kernel)

private def sa5211 : State := ⟨[1048447,253951,131071,24481,13487,191],94,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5211 : ¬ Counterexample sa5211 :=
  plan [0] sa5211 (by decide +kernel)

private def sa5212 : State := ⟨[507901,131071,24481,13487,8191,191],88,507902⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5212 : ¬ Counterexample sa5212 :=
  plan [4,0,0] sa5212 (by decide +kernel)

private def sa5162 : State := ⟨[253951,131071,24481,13487,8191,191],87,253952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5162 : ¬ Counterexample sa5162 :=
  step sa5162 [sa5163,sa5164,sa5211,sa5212] (by decide +kernel) (cons ca5163 (cons ca5164 (cons ca5211 (cons ca5212 (by simp)))))

private def sa5215 : State := ⟨[262111,131071,24481,13487,191,31],79,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5215 : ¬ Counterexample sa5215 :=
  plan [4,0,3,3,0] sa5215 (by decide +kernel)

private def sa5220 : State := ⟨[1048447,131071,24481,13487,191,31],81,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5220 : ¬ Counterexample sa5220 :=
  plan [0] sa5220 (by decide +kernel)

private def sa5160 : State := ⟨[131071,24481,13487,8191,191,31],74,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5160 : ¬ Counterexample sa5160 :=
  step sa5160 [sa5161,sa5162,sa5215,sa5220] (by decide +kernel) (cons ca5161 (cons ca5162 (cons ca5215 (cons ca5220 (by simp)))))

private def sa5221 : State := ⟨[524287,24481,13487,8191,191,31],76,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5221 : ¬ Counterexample sa5221 :=
  plan [0] sa5221 (by decide +kernel)

private def sa5222 : State := ⟨[63487,24481,13487,8191,191],68,63488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5222 : ¬ Counterexample sa5222 :=
  plan [5,5,5,0,4,0,0,0,0,0,3,0,0] sa5222 (by decide +kernel)

private def sa5235 : State := ⟨[253951,24481,13487,8191,191],70,253952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5235 : ¬ Counterexample sa5235 :=
  plan [5,0,0,0] sa5235 (by decide +kernel)

private def sa5239 : State := ⟨[262111,24481,13487,191,31],62,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5239 : ¬ Counterexample sa5239 :=
  plan [0] sa5239 (by decide +kernel)

private def sa5159 : State := ⟨[24481,13487,8191,191,31],57,24482⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5159 : ¬ Counterexample sa5159 :=
  step sa5159 [sa5160,sa5221,sa5222,sa5235,sa5239] (by decide +kernel) (cons ca5160 (cons ca5221 (cons ca5222 (cons ca5235 (cons ca5239 (by simp))))))

private def sa5240 : State := ⟨[97927,13487,8191,191,31],59,97928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5240 : ¬ Counterexample sa5240 :=
  plan [0] sa5240 (by decide +kernel)

private def sa5148 : State := ⟨[13487,12241,8191,191,31],56,13488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5148 : ¬ Counterexample sa5148 :=
  step sa5148 [sa5149,sa5150,sa5151,sa5159,sa5240] (by decide +kernel) (cons ca5149 (cons ca5150 (cons ca5151 (cons ca5159 (cons ca5240 (by simp))))))

private def sa5241 : State := ⟨[53951,12241,8191,191,31],58,53952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5241 : ¬ Counterexample sa5241 :=
  plan [0] sa5241 (by decide +kernel)

private def sa5242 : State := ⟨[107903,12241,8191,191,31],59,107904⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5242 : ¬ Counterexample sa5242 :=
  plan [0] sa5242 (by decide +kernel)

private def sa5244 : State := ⟨[131071,16381,12241,281,191,3,31],70,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5244 : ¬ Counterexample sa5244 :=
  plan [0] sa5244 (by decide +kernel)

private def sa5245 : State := ⟨[63487,16381,12241,281,191,3],64,63488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5245 : ¬ Counterexample sa5245 :=
  plan [6,0,0,4,0,0,0] sa5245 (by decide +kernel)

private def sa5252 : State := ⟨[95231,16381,12241,281,191],63,95232⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5252 : ¬ Counterexample sa5252 :=
  plan [0] sa5252 (by decide +kernel)

private def sa5253 : State := ⟨[36671,16381,12241,281,31],59,36672⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5253 : ¬ Counterexample sa5253 :=
  plan [7,0,6,5,0,0,0,5,4,0,4,0,0,0,0,0,0,0,5,0,0,0,0] sa5253 (by decide +kernel)

private def sa5277 : State := ⟨[131071,34843,16381,12241,191,3],72,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5277 : ¬ Counterexample sa5277 :=
  plan [6,0,0,0,0] sa5277 (by decide +kernel)

private def sa5284 : State := ⟨[524287,131071,36671,34843,16381,12241],97,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5284 : ¬ Counterexample sa5284 :=
  plan [0] sa5284 (by decide +kernel)

private def sa5285 : State := ⟨[391711,131071,36671,34843,16381],83,391712⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5285 : ¬ Counterexample sa5285 :=
  plan [0] sa5285 (by decide +kernel)

private def sa5286 : State := ⟨[278743,131071,36671,16381,12241],81,278744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5286 : ¬ Counterexample sa5286 :=
  plan [5,0,5,6,0,0,0,0,0,0,0] sa5286 (by decide +kernel)

private def sa5297 : State := ⟨[146683,131071,34843,16381,12241],80,146684⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5297 : ¬ Counterexample sa5297 :=
  plan [7,6,0,0,0,0,6,6,0,6,0,0,5,0,2,0,0,0,0,0,0,5,0,4,0,0,0,0,6,5,0,0,5,0,0,0,0,4,0,0,0,0] sa5297 (by decide +kernel)

private def sa5283 : State := ⟨[131071,36671,34843,16381,12241],78,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5283 : ¬ Counterexample sa5283 :=
  step sa5283 [sa5284,sa5285,sa5286,sa5297] (by decide +kernel) (cons ca5284 (cons ca5285 (cons ca5286 (cons ca5297 (by simp)))))

private def sa5339 : State := ⟨[524287,36671,34843,16381,12241],80,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5339 : ¬ Counterexample sa5339 :=
  plan [0] sa5339 (by decide +kernel)

private def sa5340 : State := ⟨[97927,36671,34843,16381],64,97928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5340 : ¬ Counterexample sa5340 :=
  plan [6,3,0,0,0,4,5,0,0,0,0] sa5340 (by decide +kernel)

private def sa5351 : State := ⟨[391711,36671,34843,16381],66,391712⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5351 : ¬ Counterexample sa5351 :=
  plan [0] sa5351 (by decide +kernel)

private def sa5352 : State := ⟨[278743,36671,16381,12241],64,278744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5352 : ¬ Counterexample sa5352 :=
  plan [0] sa5352 (by decide +kernel)

private def sa5353 : State := ⟨[146683,34843,16381,12241],63,146684⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5353 : ¬ Counterexample sa5353 :=
  plan [5,0,0,5,0,5,0,0,0,0] sa5353 (by decide +kernel)

private def sa5282 : State := ⟨[36671,34843,16381,12241],61,36672⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5282 : ¬ Counterexample sa5282 :=
  step sa5282 [sa5283,sa5339,sa5340,sa5351,sa5352,sa5353] (by decide +kernel) (cons ca5283 (cons ca5339 (cons ca5340 (cons ca5351 (cons ca5352 (cons ca5353 (by simp)))))))

private def sa5363 : State := ⟨[97927,34843,16381,191,3],58,97928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5363 : ¬ Counterexample sa5363 :=
  plan [4,5,0,0,0,0] sa5363 (by decide +kernel)

private def sa5369 : State := ⟨[146891,34843,16381,191],57,146892⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5369 : ¬ Counterexample sa5369 :=
  plan [0] sa5369 (by decide +kernel)

private def sa5370 : State := ⟨[278743,16381,12241,191,3],58,278744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5370 : ¬ Counterexample sa5370 :=
  plan [0] sa5370 (by decide +kernel)

private def sa5276 : State := ⟨[34843,16381,12241,191,3],55,34844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5276 : ¬ Counterexample sa5276 :=
  step sa5276 [sa5277,sa5282,sa5363,sa5369,sa5370] (by decide +kernel) (cons ca5277 (cons ca5282 (cons ca5363 (cons ca5369 (cons ca5370 (by simp))))))

private def sa5371 : State := ⟨[53951,16381,12241,191,31],59,53952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5371 : ¬ Counterexample sa5371 :=
  plan [5,0,0,0] sa5371 (by decide +kernel)

private def sa5375 : State := ⟨[107903,16381,12241,191,31],60,107904⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5375 : ¬ Counterexample sa5375 :=
  plan [0] sa5375 (by decide +kernel)

private def sa5376 : State := ⟨[209063,16381,12241,191],56,209064⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5376 : ¬ Counterexample sa5376 :=
  plan [0] sa5376 (by decide +kernel)

private def sa5378 : State := ⟨[131071,24481,16381,281,191,3,31],71,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5378 : ¬ Counterexample sa5378 :=
  plan [8,0,8,0,0,0,0,0,0,0,0,0,0] sa5378 (by decide +kernel)

private def sa5391 : State := ⟨[63487,24481,16381,281,191,3],65,63488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5391 : ¬ Counterexample sa5391 :=
  plan [9,9,7,0,0,0,0,0,0,0,4,4,0,0,0,0,0,4,0,0,0,0,5,4,5,0,0,4,0,0,0,0,0,0,0,0] sa5391 (by decide +kernel)

private def sa5427 : State := ⟨[253951,24481,16381,281,191,3],67,253952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5427 : ¬ Counterexample sa5427 :=
  plan [0] sa5427 (by decide +kernel)

private def sa5428 : State := ⟨[95231,24481,16381,281,191],64,95232⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5428 : ¬ Counterexample sa5428 :=
  plan [5,4,0,0,0,0] sa5428 (by decide +kernel)

private def sa5434 : State := ⟨[36671,24481,16381,281,31],60,36672⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5434 : ¬ Counterexample sa5434 :=
  plan [5,3,0,4,4,0,6,0,0,6,0,5,0,3,2,0,3,0,0,0,2,6,0,0,5,0,0,0,0] sa5434 (by decide +kernel)

private def sa5464 : State := ⟨[524287,34843,24481,16381,191,3],75,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5464 : ¬ Counterexample sa5464 :=
  plan [5,3,0,3,0,0] sa5464 (by decide +kernel)

private def sa5470 : State := ⟨[786431,34843,24481,16381,191],74,786432⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5470 : ¬ Counterexample sa5470 :=
  plan [0] sa5470 (by decide +kernel)

private def sa5471 : State := ⟨[393143,34843,24481,191],59,393144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5471 : ¬ Counterexample sa5471 :=
  plan [3,3,4,0,0] sa5471 (by decide +kernel)

private def sa5476 : State := ⟨[278743,24481,16381,191,3],59,278744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5476 : ¬ Counterexample sa5476 :=
  plan [7,8,5,0,2,0,0,6,3,0,0,0,6,5,0,0,0,0,0,0,4,3,0,0,0,6,5,0,0,0,0,0,0,4,0,4,0,0,0,3,0,0] sa5476 (by decide +kernel)

private def sa5463 : State := ⟨[34843,24481,16381,191,3],56,34844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5463 : ¬ Counterexample sa5463 :=
  step sa5463 [sa5464,sa5470,sa5471,sa5476] (by decide +kernel) (cons ca5464 (cons ca5470 (cons ca5471 (cons ca5476 (by simp)))))

private def sa5520 : State := ⟨[524287,131071,53951,24481,16381,191,31],96,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5520 : ¬ Counterexample sa5520 :=
  plan [3,0] sa5520 (by decide +kernel)

private def sa5523 : State := ⟨[524287,253951,131071,53951,24481,16381,191],109,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5523 : ¬ Counterexample sa5523 :=
  plan [4,0,4,0,0] sa5523 (by decide +kernel)

private def sa5528 : State := ⟨[507901,131071,53951,24481,16381,191],91,507902⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5528 : ¬ Counterexample sa5528 :=
  plan [4,6,0,0,8,0,7,5,0,0,4,0,0,0,0,6,4,3,0,0,2,0,4,4,0,3,0,0,4,0,0,0,0,6,5,0,0,5,0,0,0,0,0,4,0,0,0,0,0] sa5528 (by decide +kernel)

private def sa5522 : State := ⟨[253951,131071,53951,24481,16381,191],90,253952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5522 : ¬ Counterexample sa5522 :=
  step sa5522 [sa5523,sa5528] (by decide +kernel) (cons ca5523 (cons ca5528 (by simp)))

private def sa5519 : State := ⟨[131071,53951,24481,16381,191,31],77,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5519 : ¬ Counterexample sa5519 :=
  step sa5519 [sa5520,sa5522] (by decide +kernel) (cons ca5520 (cons ca5522 (by simp)))

private def sa5577 : State := ⟨[524287,53951,24481,16381,191,31],79,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5577 : ¬ Counterexample sa5577 :=
  plan [0] sa5577 (by decide +kernel)

private def sa5578 : State := ⟨[63487,53951,24481,16381,191],71,63488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5578 : ¬ Counterexample sa5578 :=
  plan [6,4,0,0,5,3,3,0,2,0,0,0] sa5578 (by decide +kernel)

private def sa5590 : State := ⟨[253951,53951,24481,16381,191],73,253952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5590 : ¬ Counterexample sa5590 :=
  plan [0] sa5590 (by decide +kernel)

private def sa5518 : State := ⟨[53951,24481,16381,191,31],60,53952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5518 : ¬ Counterexample sa5518 :=
  step sa5518 [sa5519,sa5577,sa5578,sa5590] (by decide +kernel) (cons ca5519 (cons ca5577 (cons ca5578 (cons ca5590 (by simp)))))

private def sa5591 : State := ⟨[107903,24481,16381,191,31],61,107904⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5591 : ¬ Counterexample sa5591 :=
  plan [6,5,0,0,0,0,0,0] sa5591 (by decide +kernel)

private def sa5599 : State := ⟨[209063,24481,16381,191],57,209064⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5599 : ¬ Counterexample sa5599 :=
  plan [0] sa5599 (by decide +kernel)

private def sa5600 : State := ⟨[429367,24481,16381,3,31],57,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5600 : ¬ Counterexample sa5600 :=
  plan [0] sa5600 (by decide +kernel)

private def sa5601 : State := ⟨[393143,24481,281,191,31],57,393144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5601 : ¬ Counterexample sa5601 :=
  plan [0] sa5601 (by decide +kernel)

private def sa5377 : State := ⟨[24481,16381,281,191,3,31],54,24482⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5377 : ¬ Counterexample sa5377 :=
  step sa5377 [sa5378,sa5391,sa5427,sa5428,sa5434,sa5463,sa5518,sa5591,sa5599,sa5600,sa5601] (by decide +kernel) (cons ca5378 (cons ca5391 (cons ca5427 (cons ca5428 (cons ca5434 (cons ca5463 (cons ca5518 (cons ca5591 (cons ca5599 (cons ca5600 (cons ca5601 (by simp))))))))))))

private def sa5602 : State := ⟨[97927,16381,281,191,3,31],56,97928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5602 : ¬ Counterexample sa5602 :=
  plan [5,0,0,0] sa5602 (by decide +kernel)

private def sa5606 : State := ⟨[146891,16381,281,191,31],55,146892⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5606 : ¬ Counterexample sa5606 :=
  plan [0] sa5606 (by decide +kernel)

private def sa5243 : State := ⟨[16381,12241,281,191,3,31],53,16382⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5243 : ¬ Counterexample sa5243 :=
  step sa5243 [sa5244,sa5245,sa5252,sa5253,sa5276,sa5371,sa5375,sa5376,sa5377,sa5602,sa5606] (by decide +kernel) (cons ca5244 (cons ca5245 (cons ca5252 (cons ca5253 (cons ca5276 (cons ca5371 (cons ca5375 (cons ca5376 (cons ca5377 (cons ca5602 (cons ca5606 (by simp))))))))))))

private def sa5607 : State := ⟨[24481,8191,281,191,3,31],53,24482⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5607 : ¬ Counterexample sa5607 :=
  plan [9,0,5,0,0,0,0,5,0,0,0,5,0,0,0,0,0] sa5607 (by decide +kernel)

private def sa5624 : State := ⟨[97927,8191,281,191,3,31],55,97928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5624 : ¬ Counterexample sa5624 :=
  plan [0] sa5624 (by decide +kernel)

private def sa5141 : State := ⟨[12241,8191,281,191,3,31],52,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5141 : ¬ Counterexample sa5141 :=
  step sa5141 [sa5142,sa5143,sa5144,sa5145,sa5148,sa5241,sa5242,sa5243,sa5607,sa5624] (by decide +kernel) (cons ca5142 (cons ca5143 (cons ca5144 (cons ca5145 (cons ca5148 (cons ca5241 (cons ca5242 (cons ca5243 (cons ca5607 (cons ca5624 (by simp)))))))))))

private def sa5625 : State := ⟨[16381,6121,281,191,3,31],52,16382⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5625 : ¬ Counterexample sa5625 :=
  plan [7,0,0,0,0,0] sa5625 (by decide +kernel)

private def sa4940 : State := ⟨[8191,6121,281,191,3,31],51,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4940 : ¬ Counterexample sa4940 :=
  step sa4940 [sa4941,sa4942,sa5133,sa5134,sa5135,sa5140,sa5141,sa5625] (by decide +kernel) (cons ca4941 (cons ca4942 (cons ca5133 (cons ca5134 (cons ca5135 (cons ca5140 (cons ca5141 (cons ca5625 (by simp)))))))))

private def sa5633 : State := ⟨[131071,8191,6143,6121,281,191,31],79,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5633 : ¬ Counterexample sa5633 :=
  plan [0] sa5633 (by decide +kernel)

private def sa5634 : State := ⟨[63487,8191,6143,6121,281,191],73,63488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5634 : ¬ Counterexample sa5634 :=
  plan [4,0,0] sa5634 (by decide +kernel)

private def sa5637 : State := ⟨[253951,8191,6143,6121,281,191],75,253952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5637 : ¬ Counterexample sa5637 :=
  plan [0] sa5637 (by decide +kernel)

private def sa5638 : State := ⟨[34843,8191,6143,6121,191],64,34844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5638 : ¬ Counterexample sa5638 :=
  plan [6,6,0,0,6,0,0,5,0,0,0,0,0,0,0,0] sa5638 (by decide +kernel)

private def sa5658 : State := ⟨[1048447,783487,524287,131071,24571,281,191,31],114,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5658 : ¬ Counterexample sa5658 :=
  plan [5,0,5,0,0,4,0,0,4,0,0] sa5658 (by decide +kernel)

private def sa5669 : State := ⟨[786271,783487,524287,131071,8191,281,191,31],112,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5669 : ¬ Counterexample sa5669 :=
  plan [6,6,0,0,5,5,0,0,0,0,6,0,0,6,0,0,0,0,4,5,0,5,0,4,0,0,0,0,0,5,3,0,0,0,0,0,4,0,0] sa5669 (by decide +kernel)

private def sa5708 : State := ⟨[4194271,783487,524287,24571,8191,281,191,31],112,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5708 : ¬ Counterexample sa5708 :=
  plan [0] sa5708 (by decide +kernel)

private def sa5709 : State := ⟨[1048573,783487,131071,24571,8191,281,191,31],108,1048574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5709 : ¬ Counterexample sa5709 :=
  plan [3,0] sa5709 (by decide +kernel)

private def sa5657 : State := ⟨[783487,524287,131071,24571,8191,281,191,31],107,783488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5657 : ¬ Counterexample sa5657 :=
  step sa5657 [sa5658,sa5669,sa5708,sa5709] (by decide +kernel) (cons ca5658 (cons ca5669 (cons ca5708 (cons ca5709 (by simp)))))

private def sa5711 : State := ⟨[1518007,524287,131071,24571,8191,281,191],103,1518008⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5711 : ¬ Counterexample sa5711 :=
  plan [0] sa5711 (by decide +kernel)

private def sa5712 : State := ⟨[1048447,524287,131071,24571,6121,281,191,31],107,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5712 : ¬ Counterexample sa5712 :=
  plan [6,0,0,5,0,0,3,0,0] sa5712 (by decide +kernel)

private def sa5721 : State := ⟨[786271,524287,131071,8191,6121,281,191,31],105,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5721 : ¬ Counterexample sa5721 :=
  plan [6,0,6,4,0,0,0,6,4,0,3,3,0,0,0,5,0,0,0,4,0,0,0,4,0,0] sa5721 (by decide +kernel)

private def sa5747 : State := ⟨[1048573,131071,24571,8191,6121,281,191,31],101,1048574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5747 : ¬ Counterexample sa5747 :=
  plan [4,0,0] sa5747 (by decide +kernel)

private def sa5656 : State := ⟨[524287,131071,24571,8191,6121,281,191,31],100,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5656 : ¬ Counterexample sa5656 :=
  step sa5656 [sa5657,sa5711,sa5712,sa5721,sa5747] (by decide +kernel) (cons ca5657 (cons ca5711 (cons ca5712 (cons ca5721 (cons ca5747 (by simp))))))

private def sa5751 : State := ⟨[524287,253951,131071,24571,8191,6121,281,191],113,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5751 : ¬ Counterexample sa5751 :=
  plan [8,0,6,3,2,2,3,2,3,4,0,0,5,0,5,0,0,0,0,0,5,3,0,2,3,3,0,0] sa5751 (by decide +kernel)

private def sa5779 : State := ⟨[429367,253951,131071,24571,8191,6121],97,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5779 : ¬ Counterexample sa5779 :=
  plan [5,0,6,0,0,0,0,0] sa5779 (by decide +kernel)

private def sa5787 : State := ⟨[783487,253951,131071,24571,8191,281,191],101,783488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5787 : ¬ Counterexample sa5787 :=
  plan [6,5,5,4,0,0,0,0,0,6,3,0,0,5,0,3,2,0,0,5,5,5,4,5,0,0,0,0,2,0,3,0,0,3,0,0,0,0] sa5787 (by decide +kernel)

private def sa5825 : State := ⟨[1048447,253951,131071,24571,6121,281,191],101,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5825 : ¬ Counterexample sa5825 :=
  plan [5,0,0,4,0,0] sa5825 (by decide +kernel)

private def sa5831 : State := ⟨[786271,253951,131071,8191,6121,281,191],99,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5831 : ¬ Counterexample sa5831 :=
  plan [5,6,0,6,0,5,0,0,0,0,0,0,7,4,0,0,4,0,0,0,6,5,4,0,0,3,3,0,0,0,3,2,0,0,0,0] sa5831 (by decide +kernel)

private def sa5867 : State := ⟨[4194271,253951,24571,8191,6121,281,191],99,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5867 : ¬ Counterexample sa5867 :=
  plan [0] sa5867 (by decide +kernel)

private def sa5868 : State := ⟨[507901,131071,24571,8191,6121,281,191],95,507902⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5868 : ¬ Counterexample sa5868 :=
  plan [5,0,3,4,0,0,3,0] sa5868 (by decide +kernel)

private def sa5750 : State := ⟨[253951,131071,24571,8191,6121,281,191],94,253952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5750 : ¬ Counterexample sa5750 :=
  step sa5750 [sa5751,sa5779,sa5787,sa5825,sa5831,sa5867,sa5868] (by decide +kernel) (cons ca5751 (cons ca5779 (cons ca5787 (cons ca5825 (cons ca5831 (cons ca5867 (cons ca5868 (by simp))))))))

private def sa5878 : State := ⟨[783487,524287,429367,131071,24571,8191,31],110,783488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5878 : ¬ Counterexample sa5878 :=
  plan [7,6,6,4,0,3,0,0,0,3,0,0,0,0,6,2,5,0,4,0,0,4,4,0,0,0,0,0,0,0,4,3,2,0] sa5878 (by decide +kernel)

private def sa5912 : State := ⟨[1518007,524287,429367,131071,24571,8191],106,1518008⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5912 : ¬ Counterexample sa5912 :=
  plan [0] sa5912 (by decide +kernel)

private def sa5913 : State := ⟨[1048447,524287,429367,131071,24571,6121,31],110,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5913 : ¬ Counterexample sa5913 :=
  plan [7,0,0,0,7,0,4,0,0,4,0,0,0,5,3,0,6,0,0,0,5,0,0,0,4,3,0,0,5,0,0,0] sa5913 (by decide +kernel)

private def sa5945 : State := ⟨[786271,524287,429367,131071,8191,6121,31],108,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5945 : ¬ Counterexample sa5945 :=
  plan [8,0,0,7,0,8,7,6,0,0,0,4,0,0,0,0,0,4,0,0,6,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,4,0,3,0,0,0,0] sa5945 (by decide +kernel)

private def sa5992 : State := ⟨[4194271,524287,429367,24571,8191,6121,31],108,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5992 : ¬ Counterexample sa5992 :=
  plan [0] sa5992 (by decide +kernel)

private def sa5993 : State := ⟨[1048573,429367,131071,24571,8191,6121,31],104,1048574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5993 : ¬ Counterexample sa5993 :=
  plan [5,0,0,0] sa5993 (by decide +kernel)

private def sa5877 : State := ⟨[524287,429367,131071,24571,8191,6121,31],103,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5877 : ¬ Counterexample sa5877 :=
  step sa5877 [sa5878,sa5912,sa5913,sa5945,sa5992,sa5993] (by decide +kernel) (cons ca5878 (cons ca5912 (cons ca5913 (cons ca5945 (cons ca5992 (cons ca5993 (by simp)))))))

private def sa5997 : State := ⟨[783487,429367,131071,24571,8191,31],91,783488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5997 : ¬ Counterexample sa5997 :=
  plan [5,4,0,0,4,5,0,0,4,3,0,0,0,0] sa5997 (by decide +kernel)

private def sa6011 : State := ⟨[1518007,429367,131071,24571,8191],87,1518008⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6011 : ¬ Counterexample sa6011 :=
  plan [0] sa6011 (by decide +kernel)

private def sa6012 : State := ⟨[1048447,429367,131071,24571,6121,31],91,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6012 : ¬ Counterexample sa6012 :=
  plan [0] sa6012 (by decide +kernel)

private def sa6013 : State := ⟨[786271,429367,131071,8191,6121,31],89,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6013 : ¬ Counterexample sa6013 :=
  plan [5,0,5,0,0,0,0] sa6013 (by decide +kernel)

private def sa5876 : State := ⟨[429367,131071,24571,8191,6121,31],84,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5876 : ¬ Counterexample sa5876 :=
  step sa5876 [sa5877,sa5997,sa6011,sa6012,sa6013] (by decide +kernel) (cons ca5877 (cons ca5997 (cons ca6011 (cons ca6012 (cons ca6013 (by simp))))))

private def sa6020 : State := ⟨[783487,131071,24571,8191,281,191,31],88,783488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6020 : ¬ Counterexample sa6020 :=
  plan [4,0,3,4,0,0] sa6020 (by decide +kernel)

private def sa6028 : State := ⟨[1048447,524287,379501,131071,24571,281,191],108,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6028 : ¬ Counterexample sa6028 :=
  plan [6,0,0,4,5,3,2,0,0,0,5,4,0,0,0,0] sa6028 (by decide +kernel)

private def sa6044 : State := ⟨[786271,524287,379501,131071,8191,281,191],106,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6044 : ¬ Counterexample sa6044 :=
  plan [6,6,0,3,4,0,0,0,4,0,3,3,0,4,0,0,0,5,0,3,3,0,0] sa6044 (by decide +kernel)

private def sa6067 : State := ⟨[4194271,524287,379501,24571,8191,281,191],106,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6067 : ¬ Counterexample sa6067 :=
  plan [0] sa6067 (by decide +kernel)

private def sa6069 : State := ⟨[1048447,759001,524287,131071,24571,281,191],109,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6069 : ¬ Counterexample sa6069 :=
  plan [4,0,3,7,6,4,4,0,4,0,0,2,2,4,2,2,0,4,0,0,0,0,0] sa6069 (by decide +kernel)

private def sa6092 : State := ⟨[4194271,759001,524287,24571,8191,281,191],107,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6092 : ¬ Counterexample sa6092 :=
  plan [3,0] sa6092 (by decide +kernel)

private def sa6094 : State := ⟨[1048573,759001,131071,24571,8191,281,191],103,1048574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6094 : ¬ Counterexample sa6094 :=
  plan [3,2] sa6094 (by decide +kernel)

private def sa6096 : State := ⟨[16777183,759001,131071,24571,8191,281,191],107,16777184⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6096 : ¬ Counterexample sa6096 :=
  plan [0] sa6096 (by decide +kernel)

private def sa6097 : State := ⟨[1518001,524287,131071,24571,8191,281,191],103,1518002⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6097 : ¬ Counterexample sa6097 :=
  plan [6,5,3,2,4,3,0,3,0,2,0,4,5,0,4,0,0,0,2,4,4,0,0,0] sa6097 (by decide +kernel)

private def sa6068 : State := ⟨[759001,524287,131071,24571,8191,281,191],102,759002⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6068 : ¬ Counterexample sa6068 :=
  step sa6068 [sa6069,sa6092,sa6094,sa6096,sa6097] (by decide +kernel) (cons ca6069 (cons ca6092 (cons ca6094 (cons ca6096 (cons ca6097 (by simp))))))

private def sa6121 : State := ⟨[1048573,379501,131071,24571,8191,281,191],102,1048574⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6121 : ¬ Counterexample sa6121 :=
  plan [4,0,0] sa6121 (by decide +kernel)

private def sa6027 : State := ⟨[524287,379501,131071,24571,8191,281,191],101,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6027 : ¬ Counterexample sa6027 :=
  step sa6027 [sa6028,sa6044,sa6067,sa6068,sa6121] (by decide +kernel) (cons ca6028 (cons ca6044 (cons ca6067 (cons ca6068 (cons ca6121 (by simp))))))

private def sa6124 : State := ⟨[429367,379501,131071,24571,8191],85,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6124 : ¬ Counterexample sa6124 :=
  plan [7,3,4,0,3,2,5,0,0,0,4,0,0,0,3,0] sa6124 (by decide +kernel)

private def sa6140 : State := ⟨[1048447,379501,131071,24571,281,191],89,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6140 : ¬ Counterexample sa6140 :=
  plan [0] sa6140 (by decide +kernel)

private def sa6141 : State := ⟨[786271,379501,131071,8191,281,191],87,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6141 : ¬ Counterexample sa6141 :=
  plan [4,4,0,0,0] sa6141 (by decide +kernel)

private def sa6146 : State := ⟨[759001,131071,24571,8191,281,191],83,759002⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6146 : ¬ Counterexample sa6146 :=
  plan [6,5,0,5,0,5,3,0,4,4,0,0,0,0,3,0,0,5,5,3,0,3,2,3,0,0,5,3,0,3,4,0,0,0,0,4,0,0] sa6146 (by decide +kernel)

private def sa6026 : State := ⟨[379501,131071,24571,8191,281,191],82,379502⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6026 : ¬ Counterexample sa6026 :=
  step sa6026 [sa6027,sa6124,sa6140,sa6141,sa6146] (by decide +kernel) (cons ca6027 (cons ca6124 (cons ca6140 (cons ca6141 (cons ca6146 (by simp))))))

private def sa6184 : State := ⟨[1518007,131071,24571,8191,281,191],84,1518008⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6184 : ¬ Counterexample sa6184 :=
  plan [0] sa6184 (by decide +kernel)

private def sa6186 : State := ⟨[524287,262111,131071,24571,6121,281,191,31],105,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6186 : ¬ Counterexample sa6186 :=
  plan [8,0,4,5,4,0,0,0,0,0,4,0,0,0,5,3,0,0,4,3,0,2,0] sa6186 (by decide +kernel)

private def sa6209 : State := ⟨[429367,262111,131071,24571,6121,31],89,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6209 : ¬ Counterexample sa6209 :=
  plan [6,0,4,0,0,3,0,0] sa6209 (by decide +kernel)

private def sa6217 : State := ⟨[783487,262111,131071,24571,281,191,31],93,783488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6217 : ¬ Counterexample sa6217 :=
  plan [5,4,4,0,0,0,0,0] sa6217 (by decide +kernel)

private def sa6225 : State := ⟨[379501,262111,131071,24571,281,191],87,379502⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6225 : ¬ Counterexample sa6225 :=
  plan [4,5,3,2,0,0,0] sa6225 (by decide +kernel)

private def sa6232 : State := ⟨[1518007,262111,131071,24571,281,191],89,1518008⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6232 : ¬ Counterexample sa6232 :=
  plan [0] sa6232 (by decide +kernel)

private def sa6233 : State := ⟨[786271,262111,131071,6121,281,191,31],91,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6233 : ¬ Counterexample sa6233 :=
  plan [5,3,0,0,0] sa6233 (by decide +kernel)

private def sa6238 : State := ⟨[4194271,262111,24571,6121,281,191,31],91,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6238 : ¬ Counterexample sa6238 :=
  plan [0] sa6238 (by decide +kernel)

private def sa6239 : State := ⟨[524221,131071,24571,6121,281,191,31],87,524222⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6239 : ¬ Counterexample sa6239 :=
  plan [6,0,3,4,0,0,3,0,0] sa6239 (by decide +kernel)

private def sa6185 : State := ⟨[262111,131071,24571,6121,281,191,31],86,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6185 : ¬ Counterexample sa6185 :=
  step sa6185 [sa6186,sa6209,sa6217,sa6225,sa6232,sa6233,sa6238,sa6239] (by decide +kernel) (cons ca6186 (cons ca6209 (cons ca6217 (cons ca6225 (cons ca6232 (cons ca6233 (cons ca6238 (cons ca6239 (by simp)))))))))

private def sa6248 : State := ⟨[1048447,131071,24571,6121,281,191,31],88,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6248 : ¬ Counterexample sa6248 :=
  plan [0] sa6248 (by decide +kernel)

private def sa6249 : State := ⟨[786271,131071,8191,6121,281,191,31],86,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6249 : ¬ Counterexample sa6249 :=
  plan [4,0,4,0,0] sa6249 (by decide +kernel)

private def sa5655 : State := ⟨[131071,24571,8191,6121,281,191,31],81,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5655 : ¬ Counterexample sa5655 :=
  step sa5655 [sa5656,sa5750,sa5876,sa6020,sa6026,sa6184,sa6185,sa6248,sa6249] (by decide +kernel) (cons ca5656 (cons ca5750 (cons ca5876 (cons ca6020 (cons ca6026 (cons ca6184 (cons ca6185 (cons ca6248 (cons ca6249 (by simp))))))))))

private def sa6254 : State := ⟨[524287,24571,8191,6121,281,191,31],83,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6254 : ¬ Counterexample sa6254 :=
  plan [0] sa6254 (by decide +kernel)

private def sa6256 : State := ⟨[524287,253951,24571,8191,6121,281,191],96,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6256 : ¬ Counterexample sa6256 :=
  plan [6,5,0,0,0,0,0,0] sa6256 (by decide +kernel)

private def sa6264 : State := ⟨[429367,253951,24571,8191,6121],80,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6264 : ¬ Counterexample sa6264 :=
  plan [7,0,0,0,0,6,6,5,0,4,4,0,0,0,0,0,4,0,0,0,0,0,0] sa6264 (by decide +kernel)

private def sa6287 : State := ⟨[783487,253951,24571,8191,281,191],84,783488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6287 : ¬ Counterexample sa6287 :=
  plan [0] sa6287 (by decide +kernel)

private def sa6289 : State := ⟨[524287,262111,253951,24571,6121,281,191],101,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6289 : ¬ Counterexample sa6289 :=
  plan [5,4,3,3,0,0,3,0,0] sa6289 (by decide +kernel)

private def sa6298 : State := ⟨[429367,262111,253951,24571,6121],85,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6298 : ¬ Counterexample sa6298 :=
  plan [7,5,4,0,0,5,0,0,5,0,0,0,0,0,0,6,4,0,0,2,0,3,0,5,5,0,0,0,3,0,0] sa6298 (by decide +kernel)

private def sa6329 : State := ⟨[783487,262111,253951,24571,281,191],89,783488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6329 : ¬ Counterexample sa6329 :=
  plan [0] sa6329 (by decide +kernel)

private def sa6330 : State := ⟨[786271,262111,253951,6121,281,191],87,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6330 : ¬ Counterexample sa6330 :=
  plan [0] sa6330 (by decide +kernel)

private def sa6331 : State := ⟨[507901,262111,24571,6121,281,191],83,507902⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6331 : ¬ Counterexample sa6331 :=
  plan [6,5,4,3,0,2,3,3,0,2,3,2,0,5,5,0,3,0,0,3,2,2] sa6331 (by decide +kernel)

private def sa6353 : State := ⟨[524221,253951,24571,6121,281,191],83,524222⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6353 : ¬ Counterexample sa6353 :=
  plan [5,5,5,5,4,0,0,0,0,0,3,0,4,0,4,0,0,3,0,3,2,0] sa6353 (by decide +kernel)

private def sa6288 : State := ⟨[262111,253951,24571,6121,281,191],82,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6288 : ¬ Counterexample sa6288 :=
  step sa6288 [sa6289,sa6298,sa6329,sa6330,sa6331,sa6353] (by decide +kernel) (cons ca6289 (cons ca6298 (cons ca6329 (cons ca6330 (cons ca6331 (cons ca6353 (by simp)))))))

private def sa6375 : State := ⟨[1048447,253951,24571,6121,281,191],84,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6375 : ¬ Counterexample sa6375 :=
  plan [0] sa6375 (by decide +kernel)

private def sa6376 : State := ⟨[786271,253951,8191,6121,281,191],82,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6376 : ¬ Counterexample sa6376 :=
  plan [0] sa6376 (by decide +kernel)

private def sa6377 : State := ⟨[507901,24571,8191,6121,281,191],78,507902⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6377 : ¬ Counterexample sa6377 :=
  plan [6,6,5,0,4,4,3,0,0,0,0,0,4,0,0,0,0,0,0] sa6377 (by decide +kernel)

private def sa6255 : State := ⟨[253951,24571,8191,6121,281,191],77,253952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6255 : ¬ Counterexample sa6255 :=
  step sa6255 [sa6256,sa6264,sa6287,sa6288,sa6375,sa6376,sa6377] (by decide +kernel) (cons ca6256 (cons ca6264 (cons ca6287 (cons ca6288 (cons ca6375 (cons ca6376 (cons ca6377 (by simp))))))))

private def sa6396 : State := ⟨[429367,24571,8191,6121,31],67,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6396 : ¬ Counterexample sa6396 :=
  plan [0] sa6396 (by decide +kernel)

private def sa6397 : State := ⟨[783487,24571,8191,281,191,31],71,783488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6397 : ¬ Counterexample sa6397 :=
  plan [0] sa6397 (by decide +kernel)

private def sa6398 : State := ⟨[379501,24571,8191,281,191],65,379502⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6398 : ¬ Counterexample sa6398 :=
  plan [7,6,0,0,0,0,6,0,0,0,0,0,0,0] sa6398 (by decide +kernel)

private def sa6413 : State := ⟨[524287,262111,24571,6121,281,191,31],88,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6413 : ¬ Counterexample sa6413 :=
  plan [6,0,0,0,0] sa6413 (by decide +kernel)

private def sa6418 : State := ⟨[429367,262111,24571,6121,31],72,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6418 : ¬ Counterexample sa6418 :=
  plan [7,6,0,0,0,0,0,0,0,6,6,4,3,2,0,0,4,0,0,0,0,0,0] sa6418 (by decide +kernel)

private def sa6441 : State := ⟨[783487,262111,24571,281,191,31],76,783488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6441 : ¬ Counterexample sa6441 :=
  plan [0] sa6441 (by decide +kernel)

private def sa6443 : State := ⟨[524287,379501,262111,24571,281,191],89,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6443 : ¬ Counterexample sa6443 :=
  plan [5,0,5,4,3,0,0,0,0,0] sa6443 (by decide +kernel)

private def sa6453 : State := ⟨[429367,379501,262111,24571],73,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6453 : ¬ Counterexample sa6453 :=
  plan [6,5,0,5,4,2,0,0,0,0,0,5,5,4,0,0,3,0,0,0,4,3,0,0,0] sa6453 (by decide +kernel)

private def sa6478 : State := ⟨[786271,379501,262111,281,191],75,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6478 : ¬ Counterexample sa6478 :=
  plan [0] sa6478 (by decide +kernel)

private def sa6479 : State := ⟨[524221,379501,24571,281,191],71,524222⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6479 : ¬ Counterexample sa6479 :=
  plan [5,5,3,0,5,4,3,2,4,3,0,0,3,3,0,0,0,0,4,3,0,0] sa6479 (by decide +kernel)

private def sa6501 : State := ⟨[759001,262111,24571,281,191],71,759002⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6501 : ¬ Counterexample sa6501 :=
  plan [0] sa6501 (by decide +kernel)

private def sa6442 : State := ⟨[379501,262111,24571,281,191],70,379502⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6442 : ¬ Counterexample sa6442 :=
  step sa6442 [sa6443,sa6453,sa6478,sa6479,sa6501] (by decide +kernel) (cons ca6443 (cons ca6453 (cons ca6478 (cons ca6479 (cons ca6501 (by simp))))))

private def sa6502 : State := ⟨[786271,262111,6121,281,191,31],74,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6502 : ¬ Counterexample sa6502 :=
  plan [0] sa6502 (by decide +kernel)

private def sa6503 : State := ⟨[524221,24571,6121,281,191,31],70,524222⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6503 : ¬ Counterexample sa6503 :=
  plan [6,6,4,3,0,0,0,4,0,0,0,0,0,0] sa6503 (by decide +kernel)

private def sa6412 : State := ⟨[262111,24571,6121,281,191,31],69,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6412 : ¬ Counterexample sa6412 :=
  step sa6412 [sa6413,sa6418,sa6441,sa6442,sa6502,sa6503] (by decide +kernel) (cons ca6413 (cons ca6418 (cons ca6441 (cons ca6442 (cons ca6502 (cons ca6503 (by simp)))))))

private def sa6517 : State := ⟨[1048447,24571,6121,281,191,31],71,1048448⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6517 : ¬ Counterexample sa6517 :=
  plan [0] sa6517 (by decide +kernel)

private def sa6518 : State := ⟨[786271,8191,6121,281,191,31],69,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6518 : ¬ Counterexample sa6518 :=
  plan [0] sa6518 (by decide +kernel)

private def sa5654 : State := ⟨[24571,8191,6121,281,191,31],64,24572⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5654 : ¬ Counterexample sa5654 :=
  step sa5654 [sa5655,sa6254,sa6255,sa6396,sa6397,sa6398,sa6412,sa6517,sa6518] (by decide +kernel) (cons ca5655 (cons ca6254 (cons ca6255 (cons ca6396 (cons ca6397 (cons ca6398 (cons ca6412 (cons ca6517 (cons ca6518 (by simp))))))))))

private def sa6519 : State := ⟨[262111,6143,6121,281,191,31],67,262112⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6519 : ¬ Counterexample sa6519 :=
  plan [0] sa6519 (by decide +kernel)

private def sa5632 : State := ⟨[8191,6143,6121,281,191,31],62,8192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5632 : ¬ Counterexample sa5632 :=
  step sa5632 [sa5633,sa5634,sa5637,sa5638,sa5654,sa6519] (by decide +kernel) (cons ca5633 (cons ca5634 (cons ca5637 (cons ca5638 (cons ca5654 (cons ca6519 (by simp)))))))

private def sa6520 : State := ⟨[63487,6143,6121,281,191],60,63488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6520 : ¬ Counterexample sa6520 :=
  plan [0] sa6520 (by decide +kernel)

private def sa6521 : State := ⟨[34843,6143,6121,191],51,34844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6521 : ¬ Counterexample sa6521 :=
  plan [0] sa6521 (by decide +kernel)

private def sa6523 : State := ⟨[131071,12241,6143,281,191,31],67,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6523 : ¬ Counterexample sa6523 :=
  plan [0] sa6523 (by decide +kernel)

private def sa6524 : State := ⟨[63487,12241,6143,281,191],61,63488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6524 : ¬ Counterexample sa6524 :=
  plan [0] sa6524 (by decide +kernel)

private def sa6525 : State := ⟨[34843,12241,6143,191],52,34844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6525 : ¬ Counterexample sa6525 :=
  plan [0] sa6525 (by decide +kernel)

private def sa6526 : State := ⟨[24571,12241,281,191,31],52,24572⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6526 : ¬ Counterexample sa6526 :=
  plan [7,0,4,0,4,0,0,0,6,5,0,0,0,5,5,0,0,5,6,5,0,0,4,0,4,0,0,0,0,0,0,0,0,0,0,0,4,0,0] sa6526 (by decide +kernel)

private def sa6566 : State := ⟨[131071,24481,6143,281,191,31],68,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6566 : ¬ Counterexample sa6566 :=
  plan [0] sa6566 (by decide +kernel)

private def sa6567 : State := ⟨[63487,24481,6143,281,191],62,63488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6567 : ¬ Counterexample sa6567 :=
  plan [0] sa6567 (by decide +kernel)

private def sa6568 : State := ⟨[253951,24481,6143,281,191],64,253952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6568 : ¬ Counterexample sa6568 :=
  plan [0] sa6568 (by decide +kernel)

private def sa6569 : State := ⟨[34843,24481,6143,191],53,34844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6569 : ¬ Counterexample sa6569 :=
  plan [4,0,0] sa6569 (by decide +kernel)

private def sa6574 : State := ⟨[524287,131071,24571,24481,281,191,31],89,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6574 : ¬ Counterexample sa6574 :=
  plan [4,4,0,3,0,3,0] sa6574 (by decide +kernel)

private def sa6582 : State := ⟨[524287,253951,131071,24571,24481,281,191],102,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6582 : ¬ Counterexample sa6582 :=
  plan [6,0,7,5,0,4,0,0,0,7,6,4,4,2,0,0,0,4,2,2,0,4,3,0,0,0,4,3,3,0,0,0,0,4,0,0,0,5,4,0,0,0,0,0] sa6582 (by decide +kernel)

private def sa6626 : State := ⟨[429367,253951,131071,24571,24481],86,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6626 : ¬ Counterexample sa6626 :=
  plan [6,0,0,6,0,0,4,0,0,0,0] sa6626 (by decide +kernel)

private def sa6637 : State := ⟨[786271,253951,131071,24481,281,191],88,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6637 : ¬ Counterexample sa6637 :=
  plan [5,0,0,0] sa6637 (by decide +kernel)

private def sa6641 : State := ⟨[4194271,253951,24571,24481,281,191],88,4194272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6641 : ¬ Counterexample sa6641 :=
  plan [0] sa6641 (by decide +kernel)

private def sa6642 : State := ⟨[507901,131071,24571,24481,281,191],84,507902⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6642 : ¬ Counterexample sa6642 :=
  plan [4,0,4,3,0,0] sa6642 (by decide +kernel)

private def sa6581 : State := ⟨[253951,131071,24571,24481,281,191],83,253952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6581 : ¬ Counterexample sa6581 :=
  step sa6581 [sa6582,sa6626,sa6637,sa6641,sa6642] (by decide +kernel) (cons ca6582 (cons ca6626 (cons ca6637 (cons ca6641 (cons ca6642 (by simp))))))

private def sa6648 : State := ⟨[429367,131071,24571,24481,31],73,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6648 : ¬ Counterexample sa6648 :=
  plan [4,5,6,0,0,0,0,0,5,0,0,0,0] sa6648 (by decide +kernel)

private def sa6661 : State := ⟨[786271,131071,24481,281,191,31],75,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6661 : ¬ Counterexample sa6661 :=
  plan [0] sa6661 (by decide +kernel)

private def sa6573 : State := ⟨[131071,24571,24481,281,191,31],70,131072⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6573 : ¬ Counterexample sa6573 :=
  step sa6573 [sa6574,sa6581,sa6648,sa6661] (by decide +kernel) (cons ca6574 (cons ca6581 (cons ca6648 (cons ca6661 (by simp)))))

private def sa6662 : State := ⟨[524287,24571,24481,281,191,31],72,524288⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6662 : ¬ Counterexample sa6662 :=
  plan [0] sa6662 (by decide +kernel)

private def sa6663 : State := ⟨[253951,24571,24481,281,191],66,253952⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6663 : ¬ Counterexample sa6663 :=
  plan [6,0,0,0,4,4,0,0,0] sa6663 (by decide +kernel)

private def sa6672 : State := ⟨[429367,24571,24481,31],56,429368⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6672 : ¬ Counterexample sa6672 :=
  plan [0] sa6672 (by decide +kernel)

private def sa6673 : State := ⟨[786271,24481,281,191,31],58,786272⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6673 : ¬ Counterexample sa6673 :=
  plan [0] sa6673 (by decide +kernel)

private def sa6572 : State := ⟨[24571,24481,281,191,31],53,24572⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6572 : ¬ Counterexample sa6572 :=
  step sa6572 [sa6573,sa6662,sa6663,sa6672,sa6673] (by decide +kernel) (cons ca6573 (cons ca6662 (cons ca6663 (cons ca6672 (cons ca6673 (by simp))))))

private def sa6565 : State := ⟨[24481,6143,281,191,31],51,24482⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6565 : ¬ Counterexample sa6565 :=
  step sa6565 [sa6566,sa6567,sa6568,sa6569,sa6572] (by decide +kernel) (cons ca6566 (cons ca6567 (cons ca6568 (cons ca6569 (cons ca6572 (by simp))))))

private def sa6674 : State := ⟨[97927,6143,281,191,31],53,97928⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6674 : ¬ Counterexample sa6674 :=
  plan [0] sa6674 (by decide +kernel)

private def sa6522 : State := ⟨[12241,6143,281,191,31],50,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6522 : ¬ Counterexample sa6522 :=
  step sa6522 [sa6523,sa6524,sa6525,sa6526,sa6565,sa6674] (by decide +kernel) (cons ca6523 (cons ca6524 (cons ca6525 (cons ca6526 (cons ca6565 (cons ca6674 (by simp)))))))

private def sa6675 : State := ⟨[24571,6121,281,191,31],51,24572⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6675 : ¬ Counterexample sa6675 :=
  plan [4,0,0] sa6675 (by decide +kernel)

private def sa5631 : State := ⟨[6143,6121,281,191,31],49,6144⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca5631 : ¬ Counterexample sa5631 :=
  step sa5631 [sa5632,sa6520,sa6521,sa6522,sa6675] (by decide +kernel) (cons ca5632 (cons ca6520 (cons ca6521 (cons ca6522 (cons ca6675 (by simp))))))

private def sa6678 : State := ⟨[11903,6121,281,191],45,11904⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6678 : ¬ Counterexample sa6678 :=
  plan [0] sa6678 (by decide +kernel)

private def sa6679 : State := ⟨[36671,6121,281,31],44,36672⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6679 : ¬ Counterexample sa6679 :=
  plan [0] sa6679 (by decide +kernel)

private def sa6680 : State := ⟨[34843,6121,191,3],40,34844⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6680 : ¬ Counterexample sa6680 :=
  plan [0] sa6680 (by decide +kernel)

private def sa6681 : State := ⟨[13487,6121,191,31],42,13488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6681 : ¬ Counterexample sa6681 :=
  plan [0] sa6681 (by decide +kernel)

private def sa6682 : State := ⟨[12241,281,191,3,31],39,12242⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6682 : ¬ Counterexample sa6682 :=
  plan [7,0,0,4,0,0,0,0] sa6682 (by decide +kernel)

private def sa4939 : State := ⟨[6121,281,191,3,31],38,6122⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4939 : ¬ Counterexample sa4939 :=
  step sa4939 [sa4940,sa5631,sa6678,sa6679,sa6680,sa6681,sa6682] (by decide +kernel) (cons ca4940 (cons ca5631 (cons ca6678 (cons ca6679 (cons ca6680 (cons ca6681 (cons ca6682 (by simp))))))))

private def sa4294 : State := ⟨[3061,281,191,3,31],37,3062⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4294 : ¬ Counterexample sa4294 :=
  step sa4294 [sa4295,sa4303,sa4757,sa4771,sa4772,sa4911,sa4938,sa4939] (by decide +kernel) (cons ca4295 (cons ca4303 (cons ca4757 (cons ca4771 (cons ca4772 (cons ca4911 (cons ca4938 (cons ca4939 (by simp)))))))))

private def sa4057 : State := ⟨[1531,281,191,3,31],36,1532⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca4057 : ¬ Counterexample sa4057 :=
  step sa4057 [sa4058,sa4059,sa4150,sa4151,sa4152,sa4153,sa4293,sa4294] (by decide +kernel) (cons ca4058 (cons ca4059 (cons ca4150 (cons ca4151 (cons ca4152 (cons ca4153 (cons ca4293 (cons ca4294 (by simp)))))))))

private def sa6690 : State := ⟨[2297,281,191,31],35,2298⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6690 : ¬ Counterexample sa6690 :=
  plan [0] sa6690 (by decide +kernel)

private def sa1525 : State := ⟨[383,281,191,3,31],34,384⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1525 : ¬ Counterexample sa1525 :=
  step sa1525 [sa1526,sa1527,sa1787,sa1792,sa1793,sa2147,sa2264,sa2265,sa4056,sa4057,sa6690] (by decide +kernel) (cons ca1526 (cons ca1527 (cons ca1787 (cons ca1792 (cons ca1793 (cons ca2147 (cons ca2264 (cons ca2265 (cons ca4056 (cons ca4057 (cons ca6690 (by simp))))))))))))

private def sa6691 : State := ⟨[743,281,191,3],30,744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6691 : ¬ Counterexample sa6691 :=
  plan [5,6,0,0,0,0,0,0] sa6691 (by decide +kernel)

private def sa6699 : State := ⟨[1487,281,191,3],31,1488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6699 : ¬ Counterexample sa6699 :=
  plan [0] sa6699 (by decide +kernel)

private def sa6700 : State := ⟨[1151,281,191,31],34,1152⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6700 : ¬ Counterexample sa6700 :=
  plan [0] sa6700 (by decide +kernel)

private def sa6701 : State := ⟨[557,281,191],28,558⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6701 : ¬ Counterexample sa6701 :=
  plan [0] sa6701 (by decide +kernel)

private def sa6702 : State := ⟨[1123,191,3,3,31],29,1124⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6702 : ¬ Counterexample sa6702 :=
  plan [5,0,0,0] sa6702 (by decide +kernel)

private def sa6706 : State := ⟨[3371,191,3,31],29,3372⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6706 : ¬ Counterexample sa6706 :=
  plan [0] sa6706 (by decide +kernel)

private def sa1517 : State := ⟨[281,191,3,3,31],27,282⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca1517 : ¬ Counterexample sa1517 :=
  step sa1517 [sa1518,sa1525,sa6691,sa6699,sa6700,sa6701,sa6702,sa6706] (by decide +kernel) (cons ca1518 (cons ca1525 (cons ca6691 (cons ca6699 (cons ca6700 (cons ca6701 (cons ca6702 (cons ca6706 (by simp)))))))))

private def sa6707 : State := ⟨[563,191,3,3,31],28,564⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6707 : ¬ Counterexample sa6707 :=
  plan [7,0,0,0,0,0] sa6707 (by decide +kernel)

private def sa6713 : State := ⟨[743,191,3,3,47],29,744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6713 : ¬ Counterexample sa6713 :=
  plan [0] sa6713 (by decide +kernel)

private def sa6714 : State := ⟨[1487,191,3,3,47],30,1488⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6714 : ¬ Counterexample sa6714 :=
  plan [0] sa6714 (by decide +kernel)

private def sa6715 : State := ⟨[1151,191,3,31,47],33,1152⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6715 : ¬ Counterexample sa6715 :=
  plan [0] sa6715 (by decide +kernel)

private def sa6716 : State := ⟨[557,191,3,47],27,558⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6716 : ¬ Counterexample sa6716 :=
  plan [0] sa6716 (by decide +kernel)

private def sa6717 : State := ⟨[431,191,31,47],30,432⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6717 : ¬ Counterexample sa6717 :=
  plan [0] sa6717 (by decide +kernel)

private def sa6718 : State := ⟨[863,191,31,47],31,864⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6718 : ¬ Counterexample sa6718 :=
  plan [0] sa6718 (by decide +kernel)

private def sa3 : State := ⟨[191,3,3,3,31,47],26,192⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca3 : ¬ Counterexample sa3 :=
  step sa3 [sa4,sa9,sa10,sa1517,sa6707,sa6713,sa6714,sa6715,sa6716,sa6717,sa6718] (by decide +kernel) (cons ca4 (cons ca9 (cons ca10 (cons ca1517 (cons ca6707 (cons ca6713 (cons ca6714 (cons ca6715 (cons ca6716 (cons ca6717 (cons ca6718 (by simp))))))))))))

private def sa6719 : State := ⟨[383,3,3,3,31,47],27,384⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6719 : ¬ Counterexample sa6719 :=
  plan [12,0,0,0,0,0,0,0,0,0,0] sa6719 (by decide +kernel)

private def sa6730 : State := ⟨[281,3,3,3,31],21,282⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6730 : ¬ Counterexample sa6730 :=
  plan [11,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0] sa6730 (by decide +kernel)

private def sa6747 : State := ⟨[563,3,3,3,31],22,564⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6747 : ¬ Counterexample sa6747 :=
  plan [0] sa6747 (by decide +kernel)

private def sa6748 : State := ⟨[743,3,3,3,47],23,744⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6748 : ¬ Counterexample sa6748 :=
  plan [0] sa6748 (by decide +kernel)

private def sa6749 : State := ⟨[1151,3,3,31,47],27,1152⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6749 : ¬ Counterexample sa6749 :=
  plan [0] sa6749 (by decide +kernel)

private def sa6750 : State := ⟨[557,3,3,47],21,558⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6750 : ¬ Counterexample sa6750 :=
  plan [0] sa6750 (by decide +kernel)

private def sa6751 : State := ⟨[431,3,31,47],24,432⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6751 : ¬ Counterexample sa6751 :=
  plan [0] sa6751 (by decide +kernel)

private def sa6752 : State := ⟨[863,3,31,47],25,864⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6752 : ¬ Counterexample sa6752 :=
  plan [0] sa6752 (by decide +kernel)

private def sa6753 : State := ⟨[647,31,47],23,648⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca6753 : ¬ Counterexample sa6753 :=
  plan [0] sa6753 (by decide +kernel)

private def sa0 : State := ⟨[3,3,3,3,31,47],20,191⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem ca0 : ¬ Counterexample sa0 :=
  step sa0 [sa1,sa2,sa3,sa6719,sa6730,sa6747,sa6748,sa6749,sa6750,sa6751,sa6752,sa6753] (by decide +kernel) (cons ca1 (cons ca2 (cons ca3 (cons ca6719 (cons ca6730 (cons ca6747 (cons ca6748 (cons ca6749 (cons ca6750 (cons ca6751 (cons ca6752 (cons ca6753 (by simp)))))))))))))
theorem no107 : ¬ Counterexample ⟨[3,3,3,3,31,47],20,191⟩ := ca0
end Force127

/-! The support witness, erasure identity, and initial coefficient estimate
are from W20's companion proof for the forced prime 383. -/
namespace Force127

open scoped BigOperators
open FleetCertificate

def stateNo107 : State := ⟨[3,3,3,3,31,47],20,191⟩
def stateWith107 : State := ⟨[3,31,47,107],22,281⟩

private def forbidden : Finset ℕ := {5,7,11,19,23,29,41,79}

private theorem forbidden_spec : ∀ q ∈ forbidden, q.Prime ∧ q < 107 ∧ ¬ q ∣ 2 ∧ ¬ q ∣ 1062153 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem range_spec : ∀ r : Fin 191, r.val.Prime → 107 ≤ r.val →
    r.val = 107 ∨ r.val = 127 ∨ ∃ q ∈ forbidden, q ∣ r.val+1 := by
  decide +kernel

private theorem gap (p : ℕ) (R : Finset ℕ) (primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (balance : (2^p+1)*(∏ r ∈ R, (r+1)) = 2^(p-20)*1062153*(∏ r ∈ R, r))
    (h107 : 107 ∉ R) (h127 : 127 ∉ R) : ∀ r ∈ R, 191 ≤ r := by
  intro r hr
  by_contra! small
  rcases range_spec ⟨r,small⟩ (primes r hr).1 (primes r hr).2 with eq | eq | ⟨q,hq,hd⟩
  · exact h107 (eq ▸ hr)
  · exact h127 (eq ▸ hr)
  · obtain ⟨qp,ql,q2,qc⟩ := forbidden_spec q hq
    have mem := FleetFiniteExclusions.prime_factor_succ_mem p R
      (fun s hs => (primes s hs).1) balance hr qp q2 qc hd
    exact (Nat.not_le_of_lt ql) (primes q mem).2

theorem solution_of_exclusions
    (left : ¬ Counterexample stateNo107) (right : ¬ Counterexample stateWith107) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro p pp big pm R primes balance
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
  have member127 : 127 ∈ R := by
    by_contra h127
    by_cases h107 : 107 ∈ R
    · have reduced := FleetResidualStep.erase_balance p 20 2 27 39339 107 R
        (by decide) (by omega) h107 (by decide) balance
      change (2^p+1)*(∏ r ∈ R.erase 107, (r+1)) =
        2^(p-22)*4209273*(∏ r ∈ R.erase 107,r) at reduced
      have bound := FleetInitialSupport.member_lower_of_coefficient p 22 4209273 281
        (R.erase 107) (by omega) (fun r hr => (primes r (Finset.mem_of_mem_erase hr)).1.pos)
        reduced (by intro r hr; norm_num; omega)
      have zne : z ≠ 107 := by
        have cut : 107 < FleetCertificate.huge := by norm_num [FleetCertificate.huge]
        omega
      apply right
      refine ⟨{
        p := p, support := R.erase 107, reserved := z, p_prime := pp, p_large := big
        exponent_small := by norm_num [stateWith107, FleetCertificate.huge]
        lower_large := by decide
        token_primes := by norm_num [stateWith107]
        support_primes := fun r hr => ⟨(primes r (Finset.mem_of_mem_erase hr)).1, bound r hr⟩
        reserved_mem := Finset.mem_erase.mpr ⟨zne,member⟩, reserved_large := seed_large
        seed_three := seed, reserve_three := reserve
        unique_parent := fun r hr i hi j hj => unique r (Finset.mem_of_mem_erase hr)
          i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
        balance := reduced }⟩
    · apply left
      exact ⟨{
        p := p, support := R, reserved := z, p_prime := pp, p_large := big
        exponent_small := by norm_num [stateNo107, FleetCertificate.huge]
        lower_large := by decide
        token_primes := by norm_num [stateNo107]
        support_primes := fun r hr => ⟨(primes r hr).1, gap p R primes balance h107 h127 r hr⟩
        reserved_mem := member, reserved_large := seed_large
        seed_three := seed, reserve_three := reserve, unique_parent := unique
        balance := balance }⟩
  have reduced := FleetInitialSupport.balance_after127 p R (by omega) member127 balance
  have bound := FleetInitialSupport.member_lower_of_coefficient p 27 134893431 199
    (R.erase 127) (by omega) (fun r hr => (primes r (Finset.mem_of_mem_erase hr)).1.pos)
    reduced (by intro r hr; norm_num; omega)
  exact ⟨member127, fun r hr hne => bound r (Finset.mem_erase.mpr ⟨hne,hr⟩)⟩

end Force127

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 :=
  Force127.solution_of_exclusions Force127.no107 Force127.with107
