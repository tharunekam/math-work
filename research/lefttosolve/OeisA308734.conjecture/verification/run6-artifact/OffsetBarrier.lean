import PrimeSquareLift
import FormalConjectures.OEIS.«308734»
import Mathlib

/-! # Represented numbers with an arbitrarily long preceding gap of two-square sums -/

namespace A308734Research

private theorem not_two_squares {p z : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (hdiv : p ∣ z) (hndiv : ¬ p ^ 2 ∣ z) : ¬ ∃ u v : ℕ, z = u ^ 2 + v ^ 2 := by
  intro h
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : z ≠ 0 := by
    intro e
    apply hndiv
    rw [e]
    exact dvd_zero _
  obtain ⟨k, hk⟩ := Nat.eq_sq_add_sq_iff.mp h p (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hz⟩) h3
  have hpos := (dvd_iff_padicValNat_ne_zero hz).mp hdiv
  apply hndiv
  apply (padicValNat_dvd_iff_le hz).mpr
  omega

/-- Choose two residue classes modulo p² such that adding the prescribed
positive difference produces a number divisible by p exactly once. -/
private theorem local_block {p d : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (hd : 0 < d) (hdp : d < p) :
    ∃ r t : ℕ, ∀ x y : ℕ, x ≡ r [MOD p ^ 2] → y ≡ t [MOD p ^ 2] →
      ¬ ∃ u v : ℕ, (x ^ 2 + y ^ 2) + d = u ^ 2 + v ^ 2 := by
  have h2 : 2 < p := by omega
  have hple : p ≤ p ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right p hp.pos
  let z := p ^ 2 - d
  have hz : z + d = p ^ 2 := by dsimp [z]; omega
  have hp2 : p ∣ p ^ 2 := ⟨p, by ring⟩
  have hzd : p ∣ z + d := by rw [hz]; exact hp2
  have hn : ¬ p ∣ z := by
    intro h
    have hdd : p ∣ d := by simpa using Nat.dvd_sub hzd h
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd hd hdd)) hdp
  obtain ⟨r, t, hmod, hdiff⟩ := prime_square_norm_lift hp h2 hn
  refine ⟨r, t, ?_⟩
  intro x y hx hy
  have hxy := (hx.pow 2).add (hy.pow 2)
  have hmod' := ((hxy.of_dvd hp2).trans hmod).add_right d
  have hdiv : p ∣ (x ^ 2 + y ^ 2) + d :=
    (hmod'.dvd_iff (dvd_refl p)).mpr hzd
  apply not_two_squares hp h3 hdiv
  intro hbad
  have hzero : (x ^ 2 + y ^ 2) + d ≡ 0 [MOD p ^ 2] :=
    Nat.modEq_zero_iff_dvd.mpr hbad
  have hzero' : z + d ≡ 0 [MOD p ^ 2] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [hz]
  have hsame := Nat.ModEq.add_right_cancel' d (hzero.trans hzero'.symm)
  exact hdiff (hxy.symm.trans hsame)

/-- An entire pair of residue classes supports the conclusion. This permits
adding one prime obstruction while retaining every earlier one. -/
private def Blocks (S count M r t : ℕ) : Prop :=
  ∀ x y : ℕ, x ≡ r [MOD M] → y ≡ t [MOD M] →
    x ≡ 1 [MOD 8] ∧ y ≡ 2 [MOD 8] ∧
      ∀ s < count, ¬ ∃ u v : ℕ, S + x ^ 2 + y ^ 2 = s + u ^ 2 + v ^ 2

private theorem construct_blocks (S count : ℕ) (hcount : count ≤ S) :
    ∃ M r t : ℕ, 0 < M ∧ Blocks S count M r t := by
  induction count with
  | zero =>
    refine ⟨8, 1, 2, by decide, ?_⟩
    intro x y hx hy
    exact ⟨hx, hy, fun s hs => by omega⟩
  | succ k ih =>
    obtain ⟨M, r, t, hM, hprev⟩ := ih (by omega)
    obtain ⟨p, hpgt, hp, h3'⟩ := Nat.forall_exists_prime_gt_and_modEq (max M S)
      (q := 4) (a := 3) (by decide) (by decide)
    have hpM : M < p := (le_max_left M S).trans_lt hpgt
    have hpS : S < p := (le_max_right M S).trans_lt hpgt
    have h3 : p % 4 = 3 := h3'
    obtain ⟨r', t', hlocal⟩ := local_block (d := S - k) hp h3 (by omega) (by omega)
    have hcop : M.Coprime (p ^ 2) := (hp.coprime_iff_not_dvd.mpr
      (fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd hM h)) hpM)).symm.pow_right 2
    let R := Nat.chineseRemainder hcop r r'
    let T := Nat.chineseRemainder hcop t t'
    refine ⟨M * p ^ 2, R.val, T.val, Nat.mul_pos hM (pow_pos hp.pos 2), ?_⟩
    intro x y hx hy
    have hleft : M ∣ M * p ^ 2 := ⟨p ^ 2, rfl⟩
    have hright : p ^ 2 ∣ M * p ^ 2 := ⟨M, Nat.mul_comm ..⟩
    obtain ⟨hx8, hy8, hsmall⟩ := hprev x y
      ((hx.of_dvd hleft).trans R.property.1) ((hy.of_dvd hleft).trans T.property.1)
    refine ⟨hx8, hy8, ?_⟩
    intro s hs
    by_cases he : s = k
    · subst s
      rintro ⟨u, v, huv⟩
      apply hlocal x y ((hx.of_dvd hright).trans R.property.2)
        ((hy.of_dvd hright).trans T.property.2)
      exact ⟨u, v, by omega⟩
    · exact hsmall s (by omega)

private theorem le_nine_pow (n : ℕ) : n ≤ 9 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < 9 ^ n := by positivity
    rw [pow_succ]
    omega

/-- For any B there is an admissible n ≡ 7 modulo 8 for which none of the
B+1 numbers n, n-1, ..., n-B is a sum of two squares. -/
theorem exists_represented_gap (B : ℕ) :
    ∃ n : ℕ, B < n ∧ n % 8 = 7 ∧ OeisA308734.A n ∧
      ∀ s ≤ B, ¬ ∃ u v : ℕ, n = s + u ^ 2 + v ^ 2 := by
  let S := 9 ^ B + 1
  have hBS : B < S := by dsimp [S]; have := le_nine_pow B; omega
  obtain ⟨M, x, y, _, hc⟩ := construct_blocks S (B + 1) (by omega)
  obtain ⟨hx, hy, hgap⟩ := hc x y (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  have hs : S ≡ 2 [MOD 8] := by
    simpa [S] using (((show (9 : ℕ) ≡ 1 [MOD 8] by decide).pow B).add_right 1)
  let n := S + x ^ 2 + y ^ 2
  have hseven : n ≡ 2 + 1 ^ 2 + 2 ^ 2 [MOD 8] := (hs.add (hx.pow 2)).add (hy.pow 2)
  have hpow : (9 : ℕ) ^ B = (3 ^ B) ^ 2 := by
    calc
      9 ^ B = ((3 : ℕ) ^ 2) ^ B := by norm_num
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 B]
  refine ⟨n, by dsimp [n]; omega, hseven, ?_, fun s h => hgap s (by omega)⟩
  exact ⟨0, B, 0, 0, x, y, by simp [n, S, hpow]⟩

/-- No uniformly bounded menu of restricted-square offsets suffices, even
among numbers which genuinely have a representation and are 7 modulo 8. -/
theorem restricted_offsets_unbounded (B : ℕ) :
    ∃ n : ℕ, n % 8 = 7 ∧ OeisA308734.A n ∧
      ∀ a b c d x y : ℕ,
        n = (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + y ^ 2 →
        B < (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 := by
  obtain ⟨n, _, h7, hA, hgap⟩ := exists_represented_gap B
  refine ⟨n, h7, hA, ?_⟩
  intro a b c d x y heq
  by_contra! hbound
  exact hgap _ hbound ⟨x, y, heq⟩

end A308734Research
