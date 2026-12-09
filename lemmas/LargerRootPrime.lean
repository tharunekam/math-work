import Mathlib.Data.Nat.Prime.Defs
import SemiprimeGap
import NoPureSuccessor

/-!
# An outside prime in the half-successor of the larger level-19 root

When the smaller factor occurs at most once, there are two possible ways for
the half-successor to have no outside prime. The pure-power certificate rules
out a power of 257. The square-gap certificate rules out the smaller factor
times an even power of 257.
-/

namespace Repeated257.LargerRootPrime

-- Match the natural-power operation in the two imported Init certificates.
local infixr:80 " ^ₙ " => @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))

private theorem remove_powers (n : Nat) (hn : 0 < n) :
    ∃ k c : Nat, n = 257 ^ k * c ∧ ¬257 ∣ c := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : 257 ∣ n
    · obtain ⟨d, hd⟩ := h
      obtain ⟨k, c, he, hc⟩ := ih d (by omega) (by omega)
      refine ⟨k + 1, c, ?_, hc⟩
      rw [hd, he, Nat.pow_succ]
      ac_rfl
    · exact ⟨0, n, by simp, h⟩

private theorem odd_half {q : Nat} (h : q % 1048576 = 1) :
    q + 1 = 2 * ((q + 1) / 2) := by
  have hdec := Nat.mod_add_div q 1048576
  omega

private theorem support_alternative {p q R : Nat} (hpos : 0 < R) (hR : q + 1 = 2 * R)
    (simple : ¬p ^ 2 ∣ R) (nonpure : ∀ k : Nat, q + 1 ≠ 2 * 257 ^ k)
    (gap : ∀ z : Nat, 1 ≤ z → q + 1 ≠ 2 * p * z ^ 2)
    (even_case : ∀ k : Nat, R = 257 ^ k * p → ¬257 ∣ p → 2 ∣ k) :
    ∃ u : Nat, u.Prime ∧ u ∣ R ∧ u ≠ p ∧ u ≠ 257 := by
  obtain ⟨k, c, he, hc⟩ := remove_powers R hpos
  have hcd : c ∣ R := he ▸ Nat.dvd_mul_left c _
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [Nat.mul_one] at he
    exact nonpure k (hR.trans (congrArg (2 * ·) he))
  obtain ⟨t, ht, htc⟩ := Nat.exists_prime_and_dvd hc1
  by_cases htp : t = p
  · subst t
    obtain ⟨d, hd⟩ := htc
    have hdc : d ∣ c := hd ▸ Nat.dvd_mul_left d p
    have hnd : ¬p ∣ d := by
      rintro ⟨a, ha⟩
      apply simple
      refine ⟨257 ^ k * a, ?_⟩
      rw [he, hd, ha, Nat.pow_two]
      ac_rfl
    by_cases h1 : d = 1
    · subst d
      have hcp := hd.trans (Nat.mul_one p)
      have hRp : R = 257 ^ k * p := he.trans (congrArg (257 ^ k * ·) hcp)
      obtain ⟨m, hm⟩ := even_case k hRp (hcp ▸ hc)
      have hpow : 257 ^ k = (257 ^ m) ^ 2 := calc
        _ = 257 ^ (m * 2) := by rw [hm, Nat.mul_comm 2 m]
        _ = _ := Nat.pow_mul 257 m 2
      apply False.elim
      apply gap (257 ^ m) (Nat.pow_pos (by decide : 0 < 257))
      rw [hR, hRp, hpow]
      ac_rfl
    · obtain ⟨u, hu, hud⟩ := Nat.exists_prime_and_dvd h1
      have huc := Nat.dvd_trans hud hdc
      exact ⟨u, hu, Nat.dvd_trans huc hcd, fun h => hnd (h ▸ hud), fun h => hc (h ▸ huc)⟩
  · exact ⟨t, ht, Nat.dvd_trans htc hcd, htp, fun h => hc (h ▸ htc)⟩

private theorem divisor_of_balance {p q n : Nat} (h : 2 * p * q = n + 1) :
    q ∣ n + 1 := h ▸ Nat.dvd_mul_left q (2 * p)

private theorem larger_factor {p q : Nat} (hp : 3 ≤ p) (hq : 1 < q) (hcong : q % 1048576 = 1)
    (h : 2 * p * q = 257 ^ₙ (2 ^ₙ 19 : Nat) + 1) (simple : ¬p ^ 2 ∣ (q + 1) / 2)
    (even_case : ∀ k : Nat, (q + 1) / 2 = 257 ^ k * p → ¬257 ∣ p → 2 ∣ k) :
    ∃ u : Nat, u.Prime ∧ u ∣ (q + 1) / 2 ∧ u ≠ p ∧ u ≠ 257 ∧ u < q := by
  have hpos : 0 < (q + 1) / 2 := by omega
  have hd := divisor_of_balance (p := p) (q := q) (n := 257 ^ₙ (2 ^ₙ 19 : Nat)) h
  have hnp := NoPureSuccessor.root_successor_not_pure hq hcong hd
  obtain ⟨u, hu, hud, hup, hu257⟩ := support_alternative hpos (odd_half hcong) simple hnp
    (fun z hz => Repeated257.level19_semiprime_successor_square_gap (z := z) hp hz h) even_case
  have hle := Nat.le_of_dvd hpos hud
  exact ⟨u, hu, hud, hup, hu257, by omega⟩

/-- An exact exponent is specified by a factorization with remainder coprime
to 257. The hypothesis asks that every such exponent is even. -/
theorem larger_prime_of_even_multiplicity {p q : Nat} (hp : 3 ≤ p) (hq : 1 < q)
    (hcong : q % 1048576 = 1) (h : 2 * p * q = 257 ^ₙ (2 ^ₙ 19 : Nat) + 1)
    (simple : ¬p ^ 2 ∣ (q + 1) / 2)
    (even_exponent : ∀ k c : Nat, (q + 1) / 2 = 257 ^ k * c → ¬257 ∣ c → 2 ∣ k) :
    ∃ u : Nat, u.Prime ∧ u ∣ (q + 1) / 2 ∧ u ≠ p ∧ u ≠ 257 ∧ u < q :=
  larger_factor hp hq hcong h simple (fun k => even_exponent k p)

private theorem even_from_mod_three {p q k : Nat} (hp : p % 3 = 1) (hq : q % 3 = 1)
    (hodd : q + 1 = 2 * ((q + 1) / 2)) (he : (q + 1) / 2 = 257 ^ k * p) : 2 ∣ k := by
  by_cases h : 2 ∣ k
  · exact h
  have hk : k = 2 * (k / 2) + 1 := by omega
  have half_res : (q + 1) / 2 % 3 = 1 := by omega
  have hpowers : (257 ^ 2) ^ (k / 2) % 3 = 1 := by
    rw [Nat.pow_mod, show 257 ^ 2 % 3 = 1 from rfl, Nat.one_pow]
  rw [he, hk, Nat.pow_succ, Nat.pow_mul, Nat.mul_mod, hp,
    Nat.mul_mod ((257 ^ 2) ^ (k / 2)) 257 3, hpowers] at half_res
  omega

/-- The two residues modulo 3 give evenness directly in the only remaining
support case. This conclusion needs no independent valuation-parity hypothesis. -/
theorem larger_prime_outside_exceptional_set {p q : Nat} (hp : 3 ≤ p) (hq : 1 < q)
    (hcong : q % 1048576 = 1) (h : 2 * p * q = 257 ^ₙ (2 ^ₙ 19 : Nat) + 1)
    (simple : ¬p ^ 2 ∣ (q + 1) / 2) (hp3 : p % 3 = 1) (hq3 : q % 3 = 1)
    (hfive : ¬5 ∣ q + 1) :
    ∃ u : Nat, u.Prime ∧ u ∣ (q + 1) / 2 ∧
      u ≠ 2 ∧ u ≠ 3 ∧ u ≠ 5 ∧ u ≠ p ∧ u ≠ 257 ∧ u < q := by
  have hbal := odd_half hcong
  obtain ⟨u, hu, hud, hup, hu257, hlt⟩ := larger_factor hp hq hcong h simple
    (fun _ he _ => even_from_mod_three hp3 hq3 hbal he)
  have hd : u ∣ q + 1 := hbal.symm ▸ Nat.dvd_mul_left_of_dvd hud 2
  have hdec := Nat.mod_add_div q 1048576
  refine ⟨u, hu, hud, ?_, ?_, ?_, hup, hu257, hlt⟩
  · rintro rfl
    obtain ⟨d, h2⟩ := hud
    omega
  · rintro rfl
    obtain ⟨d, h3⟩ := hd
    omega
  · rintro rfl
    exact hfive hd

end Repeated257.LargerRootPrime
