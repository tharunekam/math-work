import Mathlib.Data.Nat.Prime.Defs

namespace Repeated257

theorem semiprime_successor_square_gap {p q x z : Nat}
    (hp : 3 ≤ p) (hz : 1 ≤ z) (h : 2 * p * q = x ^ 2 + 1) :
    q + 1 ≠ 2 * p * z ^ 2 := by
  intro hsucc
  have hs : (2 * p * z) ^ 2 = x ^ 2 + 2 * p + 1 := calc
    (2 * p * z) ^ 2 = (2 * p) * (2 * p * z ^ 2) := by
      simp only [Nat.pow_two]
      ac_rfl
    _ = (2 * p) * (q + 1) := by rw [hsucc]
    _ = x ^ 2 + 2 * p + 1 := by rw [Nat.mul_add, Nat.mul_one, h]; omega
  have hxy : x < 2 * p * z := by
    by_cases hle : 2 * p * z ≤ x
    · have hsq := Nat.pow_le_pow_left hle 2
      omega
    · omega
  have hpx : p < x := by
    by_cases hle : x ≤ p
    · have hsq := Nat.pow_le_pow_left hle 2
      have hmin : 2 * p ≤ 2 * p * z := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * p) hz
      have hbig := Nat.pow_le_pow_left hmin 2
      rw [Nat.mul_pow 2 p, show (2 : Nat)^2 = 4 from rfl] at hbig
      have hself : p ≤ p ^ 2 := by simpa only [Nat.pow_two] using Nat.le_mul_self p
      omega
    · omega
  have hnext : (x + 1) ^ 2 ≤ (2 * p * z) ^ 2 := Nat.pow_le_pow_left hxy 2
  have hadd : (x + 1) ^ 2 = x ^ 2 + x + x + 1 := by
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  omega

theorem dyadic_cofactor_successor_square_gap {b k p q z : Nat}
    (hp : 3 ≤ p) (hz : 1 ≤ z) (h : 2 * p * q = b ^ (2 ^ (k + 1)) + 1) :
    q + 1 ≠ 2 * p * z ^ 2 := by
  apply semiprime_successor_square_gap (x := b ^ (2 ^ k)) hp hz
  simpa only [Nat.pow_succ 2 k, Nat.pow_mul] using h

private theorem level19_at_base (b p q z : Nat)
    (hp : 3 ≤ p) (hz : 1 ≤ z) (h : 2 * p * q = b ^ (2 ^ 19 : Nat) + 1) :
    q + 1 ≠ 2 * p * z ^ 2 := by
  apply dyadic_cofactor_successor_square_gap (b := b) (k := 18) hp hz
  simpa only [show (18 : Nat) + 1 = 19 from rfl] using h

theorem level19_semiprime_successor_square_gap {p q z : Nat}
    (hp : 3 ≤ p) (hz : 1 ≤ z) (h : 2 * p * q = 257 ^ (2 ^ 19 : Nat) + 1) :
    q + 1 ≠ 2 * p * z ^ 2 :=
  level19_at_base 257 p q z hp hz h

end Repeated257

namespace Repeated257.NoPureSuccessor

private theorem mul_residue {a b c m : Nat} (h : a % m = b % m) :
    a * c % m = b * c % m := by
  rw [Nat.mul_mod a c m, Nat.mul_mod b c m, h]

private theorem lifted_square (s : Nat) :
    66049 ^ s % 262144 = (1 + 66048 * s) % 262144 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Nat.pow_succ]
    calc
      _ = (1 + 66048 * s) * 66049 % 262144 := mul_residue ih
      _ = ((1 + 66048 * (s + 1)) + 262144 * (16641 * s)) % 262144 := by
        congr 1
        omega
      _ = _ := Nat.add_mul_mod_self_left _ _ _

private theorem pow_residue_one {a m : Nat} (hm : 1 < m) (h : a % m = 1) (k : Nat) :
    a ^ k % m = 1 := by
  rw [Nat.pow_mod a k m, h, Nat.one_pow, Nat.mod_eq_of_lt hm]

private theorem exponent_multiple {s r : Nat} (hr : r % 1048576 = 1)
    (hs : r + 1 = 2 * 257 ^ s) : 512 ∣ s := by
  have hrdiv := Nat.mod_add_div r 1048576
  have hres : 257 ^ s % 262144 = 1 := by
    have hrep : 257 ^ s = 1 + 262144 * (2 * (r / 1048576)) := by omega
    rw [hrep, Nat.add_mul_mod_self_left]
  have hsq := pow_residue_one (by decide : 1 < 262144) hres 2
  have hswap : (257 ^ s) ^ 2 = 66049 ^ s := by
    calc
      _ = 257 ^ (s * 2) := (Nat.pow_mul 257 s 2).symm
      _ = 257 ^ (2 * s) := by rw [Nat.mul_comm s]
      _ = (257 ^ 2) ^ s := Nat.pow_mul 257 2 s
      _ = _ := rfl
  rw [hswap, lifted_square] at hsq
  have hquot := Nat.mod_add_div (1 + 66048 * s) 262144

  refine ⟨385 * ((1 + 66048 * s) / 262144) - 97 * s, ?_⟩
  omega

private theorem square_residue_of_divisor {u r : Nat} (hu : 0 < u) (hr : 1 < r)
    (h : r ∣ u + 1) : u ^ 2 % r = 1 := by
  cases u with
  | zero => omega
  | succ k =>
    obtain ⟨d, hd⟩ := h
    have he : (k + 1) ^ 2 = 1 + (k + 1 + 1) * k := by
      simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    rw [he, hd, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private theorem period_obstruction {b k m s r : Nat} (hr : 1 < r)
    (hperiod : b ^ (k * m) % r = 1) (hs : k ∣ s)
    (hroot : r + 1 = 2 * b ^ s) : 2 ^ m % r = 1 := by
  obtain ⟨t, ht⟩ := hs
  have hprod : (b ^ s) ^ m % r = 1 := by
    have he : s * m = (k * m) * t := by rw [ht]; ac_rfl
    rw [← Nat.pow_mul, he, Nat.pow_mul]
    exact pow_residue_one hr hperiod t
  have hrone : (2 * b ^ s) % r = 1 := by
    rw [← hroot, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  have hpow := pow_residue_one hr hrone m
  rw [Nat.mul_pow, Nat.mul_mod, hprod, Nat.mul_one, Nat.mod_mod] at hpow
  exact hpow

private theorem block_bound {a b k m s : Nat} (hm : m = 4 * k) (hab : a ^ 4 ≤ b)
    (hb : 0 < b) (hs : k ≤ s) : a ^ m ≤ b ^ s := by
  rw [hm, Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left hab k) (Nat.pow_le_pow_right hb hs)

private theorem inside_successor {x y r : Nat} (hx : 1 < x) (hxy : x ≤ y)
    (h : r + 1 = 2 * y) : x < r := by omega

private theorem large_successor {b k m s r : Nat} (hr : 1 < r) (hs : k ∣ s)
    (hroot : r + 1 = 2 * b ^ s) (hm : m = 4 * k) (hb : 0 < b) (hbase : 2 ^ 4 ≤ b)
    (hmpos : m ≠ 0) : 2 ^ m < r := by
  have hspos : 0 < s := by
    by_cases h : s = 0
    · simp only [h, Nat.pow_zero, Nat.mul_one] at hroot
      omega
    · omega
  have hbound := block_bound hm hbase hb (Nat.le_of_dvd hspos hs)
  exact inside_successor (Nat.one_lt_pow hmpos (by decide : 1 < (2 : Nat))) hbound hroot

private theorem period_from_divisor {b r k m e : Nat} (hb : 0 < b) (hr : 1 < r)
    (hdiv : r ∣ b ^ e + 1) (hkm : k * m = e * 2) : b ^ (k * m) % r = 1 := by
  rw [hkm, Nat.pow_mul]
  exact square_residue_of_divisor (Nat.pow_pos hb) hr hdiv

private theorem contradict_root (b k m e s r : Nat) (hr : 1 < r) (hb : 0 < b)
    (hbase : 2 ^ 4 ≤ b) (hmpos : m ≠ 0) (hm : m = 4 * k) (hkm : k * m = e * 2)
    (hdiv : r ∣ b ^ e + 1) (hs : k ∣ s) (hroot : r + 1 = 2 * b ^ s) : False := by
  have hperiod := period_from_divisor hb hr hdiv hkm
  have hone := period_obstruction hr hperiod hs hroot
  have hlt := large_successor hr hs hroot hm hb hbase hmpos
  rw [Nat.mod_eq_of_lt hlt] at hone
  exact (Nat.ne_of_gt (Nat.one_lt_pow hmpos (by decide : 1 < (2 : Nat)))) hone

theorem root_successor_not_pure {r : Nat} (hr : 1 < r) (hcong : r % 1048576 = 1)
    (hdiv : r ∣ 257 ^ (2 ^ 19 : Nat) + 1) (s : Nat) :
    r + 1 ≠ 2 * 257 ^ s := by
  intro hroot
  exact contradict_root 257 512 2048 (2 ^ 19) s r hr (by decide) (by decide) (by decide)
    (by decide) (by decide) hdiv (exponent_multiple hcong hroot) hroot

private theorem half_dvd_of_odd_pow {b : Nat} (hb : b % 2 = 1) (k : Nat) :
    (b ^ k + 1) / 2 ∣ b ^ k + 1 := by
  have h := pow_residue_one (by decide : 1 < 2) hb k
  exact ⟨2, by omega⟩

private theorem lift_from_half (b r k : Nat) (hb : b % 2 = 1)
    (h : r ∣ (b ^ k + 1) / 2) : r ∣ b ^ k + 1 :=
  Nat.dvd_trans h (half_dvd_of_odd_pow hb k)

private theorem contradict_half_root (b k m e s r : Nat) (hr : 1 < r) (hb : 0 < b)
    (hbase : 2 ^ 4 ≤ b) (hmpos : m ≠ 0) (hm : m = 4 * k) (hkm : k * m = e * 2)
    (hodd : b % 2 = 1) (hdiv : r ∣ (b ^ e + 1) / 2)
    (hs : k ∣ s) (hroot : r + 1 = 2 * b ^ s) : False :=
  contradict_root b k m e s r hr hb hbase hmpos hm hkm (lift_from_half b r e hodd hdiv) hs hroot

theorem cofactor_successor_not_pure {r : Nat} (hr : 1 < r) (hcong : r % 1048576 = 1)
    (hdiv : r ∣ (257 ^ (2 ^ 19 : Nat) + 1) / 2) (s : Nat) :
    r + 1 ≠ 2 * 257 ^ s := by
  intro hroot
  exact contradict_half_root 257 512 2048 (2 ^ 19) s r hr (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hdiv (exponent_multiple hcong hroot) hroot

end Repeated257.NoPureSuccessor

namespace Repeated257.SemiprimeResidues

private theorem five_partner {p q : Nat} (h : 2 * p * q % 5 = 2)
    (hp : 5 ∣ p + 1) : 5 ∣ q + 1 := by
  have hp' : p % 5 = 4 := by omega
  rw [Nat.mul_mod (2*p) q 5, Nat.mul_mod 2 p 5, hp'] at h
  change (3 * (q % 5)) % 5 = 2 at h
  omega

theorem residues_of_balance {n p q : Nat} (h : 2 * p * q = n + 1)
    (h257 : n % 257 = 0) (h5 : n % 5 = 1) :
    ¬ (257 ∣ p + 1 ∧ 257 ∣ q + 1) ∧ (5 ∣ p + 1 ↔ 5 ∣ q + 1) := by
  have hm : (2 * p * q) % 257 = 1 := by
    rw [h, Nat.add_mod, h257]
  have hf : (2 * p * q) % 5 = 2 := by
    rw [h, Nat.add_mod, h5]
  constructor
  · rintro ⟨hp, hq⟩
    have hp' : p % 257 = 256 := by omega
    have hq' : q % 257 = 256 := by omega
    rw [Nat.mul_mod (2*p) q 257, Nat.mul_mod 2 p 257, hp', hq'] at hm
    exact (by decide : ¬ (((2 % 257) * 256 % 257) * 256) % 257 = 1) hm
  · exact ⟨five_partner hf, five_partner (by rwa [Nat.mul_right_comm 2 q p])⟩

theorem residues_of_power {e p q : Nat} (he : 0 < e) (hfour : 4 ∣ e)
    (h : 2 * p * q = 257 ^ e + 1) :
    ¬ (257 ∣ p + 1 ∧ 257 ∣ q + 1) ∧ (5 ∣ p + 1 ↔ 5 ∣ q + 1) := by
  apply residues_of_balance h
  · cases e with
    | zero => omega
    | succ k => rw [Nat.pow_succ, Nat.mul_mod_left]
  · obtain ⟨k, hk⟩ := hfour
    rw [hk, Nat.pow_mul, Nat.pow_mod (257^4) k 5,
      show (257 : Nat)^4 % 5 = 1 from rfl, Nat.one_pow]

theorem level19_successor_residues {p q : Nat}
    (h : 2 * p * q = 257 ^ (2^19 : Nat) + 1) :
    ¬ (257 ∣ p + 1 ∧ 257 ∣ q + 1) ∧ (5 ∣ p + 1 ↔ 5 ∣ q + 1) :=
  residues_of_power (by decide) (by decide) h

theorem coprime_half_successors {p q : Nat}
    (hp : p % 4 = 1) (hq : q % 2 = 1)
    (no257 : ¬ (257 ∣ p + 1 ∧ 257 ∣ q + 1))
    (only257 : ∀ r, Nat.Prime r → r % 2 = 1 →
      r ∣ p + 1 → r ∣ q + 1 → r = 257) :
    Nat.Coprime ((p + 1) / 2) ((q + 1) / 2) := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hdP hdQ
  apply Classical.byContradiction
  intro hne
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
  have hrP := Nat.dvd_trans hrd hdP
  have hrQ := Nat.dvd_trans hrd hdQ
  have hrOdd : r % 2 = 1 := by
    by_cases h2 : 2 ∣ r
    · have h2P := Nat.dvd_trans h2 hrP
      omega
    · omega
  have hrp : r ∣ p + 1 := Nat.dvd_trans hrP (Nat.div_dvd_of_dvd (by omega))
  have hrq : r ∣ q + 1 := Nat.dvd_trans hrQ (Nat.div_dvd_of_dvd (by omega))
  exact no257 (only257 r hr hrOdd hrp hrq ▸ And.intro hrp hrq)

private theorem five_excluded {p q : Nat} (hp : p % 4 = 1) (hq : q % 2 = 1)
    (cop : Nat.Coprime ((p + 1) / 2) ((q + 1) / 2))
    (paired : 5 ∣ p + 1 ↔ 5 ∣ q + 1) : (¬ 5 ∣ p + 1) ∧ (¬ 5 ∣ q + 1) := by
  have h : ¬ 5 ∣ p + 1 := by
    intro h5p
    have h5q := paired.mp h5p
    have hpHalf : 5 ∣ (p + 1) / 2 := by omega
    have hqHalf : 5 ∣ (q + 1) / 2 := by omega
    have hbad := (Nat.gcd_eq_one_iff.mp cop.gcd_eq_one) 5 hpHalf hqHalf
    exact (by decide : (5 : Nat) ≠ 1) hbad
  exact ⟨h, fun hq5 => h (paired.mpr hq5)⟩

theorem level19_coprime_and_five_excluded {p q : Nat}
    (h : 2 * p * q = 257 ^ (2^19 : Nat) + 1)
    (hp : p % 4 = 1) (hq : q % 2 = 1)
    (only257 : ∀ r, Nat.Prime r → r % 2 = 1 →
      r ∣ p + 1 → r ∣ q + 1 → r = 257) :
    Nat.Coprime ((p + 1) / 2) ((q + 1) / 2) ∧
      (¬ 5 ∣ p + 1) ∧ (¬ 5 ∣ q + 1) := by
  obtain ⟨no257, paired⟩ := level19_successor_residues h
  have cop := coprime_half_successors hp hq no257 only257
  exact ⟨cop, five_excluded hp hq cop paired⟩

end Repeated257.SemiprimeResidues

namespace Repeated257.SmallerRootPrime

private theorem power_or_outside (n : Nat) (hn : 0 < n) :
    (∃ k : Nat, n = 257 ^ k) ∨ (∃ q : Nat, q.Prime ∧ q ∣ n ∧ q ≠ 257) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hone : n = 1
    · exact Or.inl ⟨0, hone⟩
    obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd hone
    by_cases hq257 : q = 257
    · subst q
      obtain ⟨d, hd⟩ := hqn
      have hdp : 0 < d := by omega
      have hlt : d < n := by omega
      rcases ih d hlt hdp with ⟨k, hk⟩ | ⟨t, ht, htd, ht257⟩
      · refine Or.inl ⟨k + 1, ?_⟩
        rw [hd, hk, Nat.pow_succ, Nat.mul_comm 257]
      · exact Or.inr ⟨t, ht, Nat.dvd_trans htd (hd ▸ Nat.dvd_mul_left d 257), ht257⟩
    · exact Or.inr ⟨q, hq, hqn, hq257⟩

private theorem twice_half {p : Nat} (hp : p % 1048576 = 1) :
    2 * ((p + 1) / 2) = p + 1 := by
  have hdecomp := Nat.mod_add_div p 1048576
  omega

private theorem outside_of_nonpure {p : Nat} (hp : 1 < p) (hcong : p % 1048576 = 1)
    (hnp : ∀ s : Nat, p + 1 ≠ 2 * 257 ^ s) :
    ∃ q : Nat, q.Prime ∧ q ∣ (p + 1) / 2 ∧ q ≠ 257 ∧ q < p := by
  have hpos : 0 < (p + 1) / 2 := by omega
  rcases power_or_outside ((p + 1) / 2) hpos with ⟨k, hk⟩ | ⟨q, hq, hqdiv, hq257⟩
  · exact False.elim (hnp k ((twice_half hcong).symm.trans (congrArg (2 * ·) hk)))
  · have hle := Nat.le_of_dvd hpos hqdiv
    exact ⟨q, hq, hqdiv, hq257, by omega⟩

theorem smaller_prime_in_half_successor {p : Nat} (hp : 1 < p) (hcong : p % 1048576 = 1)
    (hd : p ∣ (257 ^ (2 ^ 19 : Nat) + 1) / 2) :
    ∃ q : Nat, q.Prime ∧ q ∣ (p + 1) / 2 ∧ q ≠ 257 ∧ q < p :=
  outside_of_nonpure hp hcong (NoPureSuccessor.cofactor_successor_not_pure hp hcong hd)

private theorem exclude_small {p q : Nat} (hcong : p % 1048576 = 1) (hthree : p % 3 = 1)
    (hfive : ¬5 ∣ p + 1) (hqdiv : q ∣ (p + 1) / 2) :
    q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 := by
  have hbal := twice_half hcong
  have hsum : q ∣ p + 1 := hbal ▸ Nat.dvd_mul_left_of_dvd hqdiv 2
  have hdecomp := Nat.mod_add_div p 1048576
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨d, hd⟩ := hqdiv
    omega
  · rintro rfl
    obtain ⟨d, hd⟩ := hsum
    omega
  · rintro rfl
    exact hfive hsum

theorem smaller_prime_outside_exceptional_set {p : Nat} (hp : 1 < p) (hcong : p % 1048576 = 1)
    (hd : p ∣ (257 ^ (2 ^ 19 : Nat) + 1) / 2) (hthree : p % 3 = 1) (hfive : ¬5 ∣ p + 1) :
    ∃ q : Nat, q.Prime ∧ q ∣ (p + 1) / 2 ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 257 ∧ q < p := by
  obtain ⟨q, hq, hqdiv, hq257, hlt⟩ := smaller_prime_in_half_successor hp hcong hd
  obtain ⟨htwo, hthree', hfive'⟩ := exclude_small hcong hthree hfive hqdiv
  exact ⟨q, hq, hqdiv, htwo, hthree', hfive', hq257, hlt⟩

end Repeated257.SmallerRootPrime

namespace Repeated257.LargerRootPrime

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
    (h : 2 * p * q = 257 ^ (2 ^ 19 : Nat) + 1) (simple : ¬p ^ 2 ∣ (q + 1) / 2)
    (even_case : ∀ k : Nat, (q + 1) / 2 = 257 ^ k * p → ¬257 ∣ p → 2 ∣ k) :
    ∃ u : Nat, u.Prime ∧ u ∣ (q + 1) / 2 ∧ u ≠ p ∧ u ≠ 257 ∧ u < q := by
  have hpos : 0 < (q + 1) / 2 := by omega
  have hd := divisor_of_balance (p := p) (q := q) (n := 257 ^ (2 ^ 19 : Nat)) h
  have hnp := NoPureSuccessor.root_successor_not_pure hq hcong hd
  obtain ⟨u, hu, hud, hup, hu257⟩ := support_alternative hpos (odd_half hcong) simple hnp
    (fun z hz => Repeated257.level19_semiprime_successor_square_gap (z := z) hp hz h) even_case
  have hle := Nat.le_of_dvd hpos hud
  exact ⟨u, hu, hud, hup, hu257, by omega⟩

theorem larger_prime_of_even_multiplicity {p q : Nat} (hp : 3 ≤ p) (hq : 1 < q)
    (hcong : q % 1048576 = 1) (h : 2 * p * q = 257 ^ (2 ^ 19 : Nat) + 1)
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

theorem larger_prime_outside_exceptional_set {p q : Nat} (hp : 3 ≤ p) (hq : 1 < q)
    (hcong : q % 1048576 = 1) (h : 2 * p * q = 257 ^ (2 ^ 19 : Nat) + 1)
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

namespace Repeated257.SemiprimeOutsidePrimes

private theorem divides_half {p q n : Nat} (h : 2 * p * q = n + 1) : p ∣ (n + 1) / 2 := by
  rw [← h, Nat.mul_assoc, Nat.mul_div_cancel_left (p * q) (by decide : 0 < 2)]
  exact Nat.dvd_mul_right p q

private theorem root_residues {r : Nat} (h : r % 1048576 = 1) :
    r % 4 = 1 ∧ r % 2 = 1 := by
  have hd := Nat.mod_add_div r 1048576
  omega

private theorem root_lower_bound {r : Nat} (hr : 1 < r) (h : r % 1048576 = 1) :
    3 ≤ r := by
  have hd := Nat.mod_add_div r 1048576
  omega

theorem level19_two_outside_primes {p q : Nat}
    (hp : 1 < p) (hlt : p < q)
    (hpcong : p % 1048576 = 1) (hqcong : q % 1048576 = 1)
    (h : 2 * p * q = 257 ^ (2 ^ 19 : Nat) + 1)
    (hp3 : p % 3 = 1) (hq3 : q % 3 = 1) (simple : ¬p ^ 2 ∣ (q + 1) / 2)
    (only257 : ∀ r : Nat, r.Prime → r % 2 = 1 → r ∣ p + 1 → r ∣ q + 1 → r = 257) :
    ∃ s t : Nat, s.Prime ∧ t.Prime ∧ s ∣ (p + 1) / 2 ∧ t ∣ (q + 1) / 2 ∧
      s ≠ t ∧ (s ≠ 2 ∧ s ≠ 3 ∧ s ≠ 5 ∧ s ≠ 257 ∧ s ≠ p ∧ s ≠ q) ∧
      (t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 5 ∧ t ≠ 257 ∧ t ≠ p ∧ t ≠ q) := by
  obtain ⟨hc, hp5, hq5⟩ := SemiprimeResidues.level19_coprime_and_five_excluded h
    (root_residues hpcong).1 (root_residues hqcong).2 only257
  have hd := divides_half (p := p) (q := q) (n := 257 ^ (2 ^ 19 : Nat)) h
  obtain ⟨s, hs, hsp, hs2, hs3, hs5, hs257, hltp⟩ :=
    SmallerRootPrime.smaller_prime_outside_exceptional_set hp hpcong hd hp3 hp5
  obtain ⟨t, ht, htq, ht2, ht3, ht5, htp, ht257, hltq⟩ :=
    LargerRootPrime.larger_prime_outside_exceptional_set (root_lower_bound hp hpcong)
      (Nat.lt_trans hp hlt) hqcong h simple hp3 hq3 hq5
  refine ⟨s, t, hs, ht, hsp, htq, ?_, ?_, ?_⟩
  · intro heq
    exact hs.ne_one (Nat.gcd_eq_one_iff.mp hc.gcd_eq_one s hsp (heq ▸ htq))
  · exact ⟨hs2, hs3, hs5, hs257, Nat.ne_of_lt hltp, Nat.ne_of_lt (Nat.lt_trans hltp hlt)⟩
  · exact ⟨ht2, ht3, ht5, ht257, htp, Nat.ne_of_lt hltq⟩

end Repeated257.SemiprimeOutsidePrimes
