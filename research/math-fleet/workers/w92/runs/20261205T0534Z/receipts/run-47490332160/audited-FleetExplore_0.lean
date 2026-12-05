import Mathlib

/-!
A dyadic prime divisor gives a constructive witness of pseudoperfection.
The number-theoretic fact is classical (Guy, Unsolved Problems in Number Theory,
1994, p. 47). The multiple-closure argument also appears in the Lean source
Erdos/P470.lean, Erdos470.pseudoperfect_of_dvd, by HowieHwong.
-/

open Finset

namespace W92.Pseudoperfect

private theorem binarySubset (k x : ℕ) (hx : x < 2 ^ (k + 1)) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 2 ^ k) ∧ s.sum id = x := by
  induction k generalizing x with
  | zero =>
    have h : x < 2 := by simpa using hx
    interval_cases x
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ k ih =>
    have hd : 2 ^ k ∣ (2 : ℕ) ^ (k + 1) := pow_dvd_pow 2 (by omega)
    by_cases h : x < 2 ^ (k + 1)
    · obtain ⟨s, hs, he⟩ := ih x h
      exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩
    · have hx' : x < 2 ^ (k + 1) * 2 := by simpa only [pow_succ 2 (k + 1)] using hx
      have ht : x - 2 ^ (k + 1) < 2 ^ (k + 1) := by omega
      obtain ⟨s, hs, he⟩ := ih _ ht
      have hn : 2 ^ (k + 1) ∉ s := by
        intro hm
        have hl : id (2 ^ (k + 1)) ≤ s.sum id :=
          single_le_sum (f := id) (fun d _ => Nat.zero_le (id d)) hm
        change 2 ^ (k + 1) ≤ s.sum id at hl
        omega
      refine ⟨insert (2 ^ (k + 1)) s, ?_, ?_⟩
      · intro d hds
        rcases mem_insert.mp hds with rfl | hds
        · exact dvd_rfl
        · exact (hs d hds).trans hd
      · rw [sum_insert hn, he]
        change 2 ^ (k + 1) + (x - 2 ^ (k + 1)) = x
        omega

theorem twoPow_mul_small_prime {k r : ℕ} (hr : r.Prime) (hne : r ≠ 2)
    (hsmall : r < 2 ^ (k + 1)) : (2 ^ k * r).Pseudoperfect := by
  obtain ⟨s, hs, he⟩ := binarySubset k r hsmall
  let a := ((2 ^ k : ℕ).properDivisors).image (· * r)
  have hnot : ¬ r ∣ 2 ^ k := fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
  have hdis : Disjoint s a := by
    refine disjoint_left.mpr ?_
    intro x hx ha
    obtain ⟨d, _, rfl⟩ := mem_image.mp ha
    exact hnot ((dvd_mul_left r d).trans (hs _ hx))
  have hg : a.sum id = ((2 ^ k : ℕ).properDivisors).sum id * r := by
    change (∑ d ∈ ((2 ^ k : ℕ).properDivisors).image (· * r), d) =
      (∑ d ∈ (2 ^ k : ℕ).properDivisors, d) * r
    rw [sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hr.pos h), sum_mul]
  have hsum : (∑ d ∈ (2 ^ k : ℕ).divisors, d) + 1 = 2 ^ (k + 1) := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    simpa using geom_sum_mul_add (1 : ℕ) (k + 1)
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, pow_succ] at hsum
  have hproper : ((2 ^ k : ℕ).properDivisors).sum id + 1 = 2 ^ k := by
    change (∑ d ∈ (2 ^ k : ℕ).properDivisors, d) + 1 = 2 ^ k
    omega
  have hlt : 2 ^ k < 2 ^ k * r := by
    simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt (Nat.two_pow_pos k)
  refine ⟨Nat.mul_pos (Nat.two_pow_pos k) hr.pos, s ∪ a, ?_, ?_⟩
  · intro x hx
    rw [Nat.mem_properDivisors]
    rcases mem_union.mp hx with hx | hx
    · exact ⟨dvd_mul_of_dvd_left (hs x hx) r,
        (Nat.le_of_dvd (Nat.two_pow_pos k) (hs x hx)).trans_lt hlt⟩
    · obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      obtain ⟨hdiv, hlt'⟩ := Nat.mem_properDivisors.mp hd
      exact ⟨mul_dvd_mul_right hdiv r, Nat.mul_lt_mul_of_pos_right hlt' hr.pos⟩
  · change (s ∪ a).sum id = _
    rw [sum_union hdis, he, hg]
    calc
      r + ((2 ^ k : ℕ).properDivisors).sum id * r =
          (((2 ^ k : ℕ).properDivisors).sum id + 1) * r := by ring
      _ = 2 ^ k * r := congrArg (fun v : ℕ => v * r) hproper

theorem positive_multiple {m n : ℕ} (hm : m.Pseudoperfect) (hd : m ∣ n)
    (hn : 0 < n) : n.Pseudoperfect := by
  obtain ⟨c, rfl⟩ := hd
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  obtain ⟨_, s, hsub, he⟩ := hm
  refine ⟨hn, s.image (· * c), ?_, ?_⟩
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp (hsub hd)
    exact Nat.mem_properDivisors.mpr
      ⟨mul_dvd_mul_right hdiv c, Nat.mul_lt_mul_of_pos_right hlt hc⟩
  · rw [sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hc h), ← sum_mul, he]

theorem composite_cofactor {k p q : ℕ} (hp : 0 < p) (hq : 1 < q)
    (hodd : ¬ 2 ∣ q) (hc : ¬ q.Prime) (hsize : q < (2 ^ (k + 1) : ℕ) ^ 2) :
    (2 ^ k * p * q).Pseudoperfect := by
  have hr := Nat.minFac_prime (by omega : q ≠ 1)
  have hne : q.minFac ≠ 2 := fun e => hodd (e ▸ Nat.minFac_dvd q)
  have hsmall : q.minFac < 2 ^ (k + 1) := by
    by_contra! hh
    have hs : (2 ^ (k + 1) : ℕ) ^ 2 ≤ q.minFac ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul hh hh
    have hl := Nat.minFac_sq_le_self (by omega : 0 < q) hc
    omega
  have hn : 0 < 2 ^ k * p * q := Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos k) hp) (by omega)
  refine positive_multiple (twoPow_mul_small_prime (k := k) hr hne hsmall) ?_ hn
  obtain ⟨s, hs⟩ := Nat.minFac_dvd q
  refine ⟨p * s, ?_⟩
  calc
    2 ^ k * p * q = 2 ^ k * p * (q.minFac * s) := congrArg (fun v => 2 ^ k * p * v) hs
    _ = 2 ^ k * q.minFac * (p * s) := by ring

end W92.Pseudoperfect
#print "FLEET_AUDIT_796c068ca6ea4902393709c4d495b5b2"
#print axioms _root_.W92.Pseudoperfect.twoPow_mul_small_prime
#print "FLEET_AUDIT_ce36cacf597f8a14c2d0523844624a94"
#print axioms _root_.W92.Pseudoperfect.positive_multiple
#print "FLEET_AUDIT_f7f098c8561cda79b44db2aa141b862f"
#print axioms _root_.W92.Pseudoperfect.composite_cofactor
