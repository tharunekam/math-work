import OMAStatements.S_mo_151173

namespace MathFleet.W845.ModFour

private def representative (x : ℤ) : ℤ := if x % 4 = 1 then 1 else -1

private theorem representative_sign (x : ℤ) :
    representative x = 1 ∨ representative x = -1 := by
  unfold representative
  split <;> simp

private theorem representative_spec (x : ℤ) (hx : x % 2 = 1) :
    representative x ≡ x [ZMOD 4] := by
  unfold representative Int.ModEq
  split <;> omega

private theorem sign_unique {x y : ℤ} (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (h : x ≡ y [ZMOD 4]) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    norm_num [Int.ModEq] at *

private theorem sum_mod_two {ι : Type*} [Fintype ι] (f g : ι → ℤ)
    (h : ∀ i, f i ≡ g i [ZMOD 2]) :
    (∑ i, f i) ≡ (∑ i, g i) [ZMOD 2] := by
  classical
  have aux (s : Finset ι) : (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD 2] := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih
  exact aux Finset.univ

private def liftRow (q c : ℕ → ℤ) (n : ℕ) : ℤ :=
  representative (c n - ∑ i : Fin n, liftRow q c i.val * q (n-i.val))
termination_by n
decreasing_by exact i.isLt

/-- A unit-constant triangular convolution has a unique signed lift modulo four
whenever its prescribed coefficients have the parity of the all-plus input.
The displayed sum omits the diagonal, whose coefficient is one. -/
theorem unique_signed_lift (q c : ℕ → ℤ)
    (hpar : ∀ n, (c n - ∑ i : Fin n, q (n-i.val)) % 2 = 1) :
    ∃! a : ℕ → ℤ, (∀ n, a n = 1 ∨ a n = -1) ∧
      ∀ n, (a n + ∑ i : Fin n, a i.val * q (n-i.val)) ≡ c n [ZMOD 4] := by
  have hs (n : ℕ) : liftRow q c n = 1 ∨ liftRow q c n = -1 := by
    rw [liftRow]
    exact representative_sign _
  have hsol (n : ℕ) :
      (liftRow q c n + ∑ i : Fin n, liftRow q c i.val * q (n-i.val)) ≡ c n [ZMOD 4] := by
    let s : ℤ := ∑ i : Fin n, liftRow q c i.val * q (n-i.val)
    have hsum : s ≡ (∑ i : Fin n, q (n-i.val)) [ZMOD 2] := by
      apply sum_mod_two
      intro i
      have bit : liftRow q c i.val ≡ 1 [ZMOD 2] := by
        rcases hs i.val with h | h <;> rw [h] <;> decide
      simpa only [one_mul] using bit.mul_right (q (n-i.val))
    have hr : (c n - s) % 2 = 1 := (hsum.sub_left (c n)).eq.trans (hpar n)
    change liftRow q c n + s ≡ c n [ZMOD 4]
    have hrow : liftRow q c n = representative (c n-s) := by
      rw [liftRow]
    rw [hrow]
    simpa only [sub_add_cancel] using (representative_spec (c n - s) hr).add_right s
  refine ⟨liftRow q c, ⟨hs, hsol⟩, ?_⟩
  intro a ha
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he : (∑ i : Fin n, a i.val * q (n-i.val)) =
        ∑ i : Fin n, liftRow q c i.val * q (n-i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i.val i.isLt]
    have h := ha.2 n
    rw [he] at h
    exact sign_unique (ha.1 n) (hs n) (Int.ModEq.add_right_cancel' _ (h.trans (hsol n).symm))


open PowerSeries OMA.S_mo_151173

private theorem first_coeff (q : PowerSeries ℤ) (hq : coeff 0 q = 1)
    (a : ℕ → ℤ) (n : ℕ) :
    coeff n (signedFactor 1 a * q) =
      a n + ∑ i : Fin n, a i.val * coeff (n-i.val) q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [signedFactor, coeff_mk, one_dvd, if_true, Nat.div_one, Nat.sub_self, hq, mul_one]
  rw [Finset.sum_range (fun i => a i * coeff (n-i) q)]
  exact add_comm _ _

private theorem first_factor_lift (q : PowerSeries ℤ) (hq : coeff 0 q = 1)
    (c : ℕ → ℤ) (hc : c 0 = 1)
    (hpar : ∀ n, c n ≡ coeff n (signedFactor 1 (fun _ => 1) * q) [ZMOD 2]) :
    ∃! a : ℕ → ℤ, (∀ n, a n = 1 ∨ a n = -1) ∧ a 0 = 1 ∧
      ∀ n, coeff n (signedFactor 1 a * q) ≡ c n [ZMOD 4] := by
  have htri (n : ℕ) : (c n - ∑ i : Fin n, coeff (n-i.val) q) % 2 = 1 := by
    have h := (hpar n).sub_right (∑ i : Fin n, coeff (n-i.val) q)
    rw [first_coeff q hq] at h
    have t : c n - (∑ i : Fin n, coeff (n-i.val) q) ≡ 1 [ZMOD 2] := by
      simpa only [one_mul, add_sub_cancel_right] using h
    exact t.eq
  obtain ⟨a, ha, huniq⟩ := unique_signed_lift (fun n => coeff n q) c htri
  have hz : a 0 ≡ 1 [ZMOD 4] := by simpa [hc] using ha.2 0
  refine ⟨a, ⟨ha.1, sign_unique (ha.1 0) (Or.inl rfl) hz, ?_⟩, ?_⟩
  · intro n
    rw [first_coeff q hq]
    exact ha.2 n
  · intro b hb
    apply huniq b
    refine ⟨hb.1, ?_⟩
    intro n
    simpa only [first_coeff q hq] using hb.2.2 n

/-- The eight factors of weights two through nine. -/
noncomputable def eight (e : ℕ → ℕ → ℤ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.Icc 2 9, signedFactor k (e k)

private theorem unsigned_mod_two (e : ℕ → ℕ → ℤ)
    (hs : ∀ k j, e k j = 1 ∨ e k j = -1) (n : ℕ) :
    coeff n (signedFactor 1 (fun _ => 1) * eight e) ≡
      coeff n (signedFactor 1 (fun _ => 1) * eight (fun _ _ => 1)) [ZMOD 2] := by
  let f := Int.castRingHom (ZMod 2)
  have hf (k : ℕ) : PowerSeries.map f (signedFactor k (e k)) =
      PowerSeries.map f (signedFactor k (fun _ => 1)) := by
    apply PowerSeries.ext
    intro m
    simp only [PowerSeries.coeff_map, signedFactor, coeff_mk]
    by_cases hd : k ∣ m
    · rcases hs k (m/k) with h | h
      · simp [hd,h]
      · simpa only [if_pos hd,h,map_neg,map_one] using (by decide : (-1 : ZMod 2) = 1)
    · simp [hd]
  have he : PowerSeries.map f (signedFactor 1 (fun _ => 1) * eight e) =
      PowerSeries.map f (signedFactor 1 (fun _ => 1) * eight (fun _ _ => 1)) := by
    simp only [eight,map_mul,map_prod,hf]
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  simpa only [PowerSeries.coeff_map, f, Int.coe_castRingHom] using
    congrArg (fun s : PowerSeries (ZMod 2) => coeff n s) he

/-- For any choice of the eight signed rows and any normalized integer target
of ordinary nine-partition parity there is a unique normalized first sign row
producing exactly that target modulo four in every degree. -/
theorem mod_four_nine (e : ℕ → ℕ → ℤ)
    (hs : ∀ k j, e k j = 1 ∨ e k j = -1) (hzero : ∀ k, e k 0 = 1)
    (c : ℕ → ℤ) (hc : c 0 = 1)
    (hpar : ∀ n, c n ≡ coeff n
      (signedFactor 1 (fun _ => 1) * eight (fun _ _ => 1)) [ZMOD 2]) :
    ∃! a : ℕ → ℤ, (∀ n, a n = 1 ∨ a n = -1) ∧ a 0 = 1 ∧
      ∀ n, coeff n (signedFactor 1 a * eight e) ≡ c n [ZMOD 4] := by
  have hq : coeff 0 (eight e) = 1 := by
    simp [eight,coeff_zero_eq_constantCoeff_apply,signedFactor,constantCoeff_mk,hzero]
  exact first_factor_lift (eight e) hq c hc (fun n => (hpar n).trans (unsigned_mod_two e hs n).symm)

end MathFleet.W845.ModFour
