module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FinCases

public section

namespace A154258.Prefix

/- Each row stores a shift and the two indices that realize it. The kernel checks
this table once. The range sweep then needs only a subtraction and a primality test. -/
private def table : List (ℕ × ℕ × ℕ) := [
    (2,2,2), (5,2,3), (6,5,2), (9,5,3), (4,4,2), (7,4,3),
    (38,7,5), (171,3,7), (43,9,4), (10,2,4), (59,9,5), (462,8,8),
    (26,2,5), (1245,11,9), (11,3,4), (442,2,8), (114,11,5), (203,9,7),
    (991,16,3), (14,5,4), (30,5,5), (3,3,2), (46,8,5), (1177,8,9),
    (174,5,7), (65,2,6), (27,3,5), (386,14,4), (169,12,5), (258,11,7),
    (22,7,4), (25,8,3), (818,14,8), (1159,4,9), (2753,17,9), (402,13,7),
    (7923,3,11), (28,4,5)]

private def admissible (row : ℕ × ℕ × ℕ) : Bool :=
  let s := row.2.1
  let t := row.2.2
  decide (1 < s ∧ 1 < t ∧ (Nat.fib s % 2 = 1 ∨ Nat.fib t % 2 = 1) ∧
    Nat.fib s + Nat.fib t ^ 2 = row.1)

private theorem verified_table : table.all admissible = true := by decide

private def smallPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

private def primorial : ℕ := 2305567963945518424753102147331756070

private theorem small_factor_dvd :
    ∀ q : Fin 101, q.val.Prime → q.val ∣ primorial := by decide +kernel

private theorem primes_verified : smallPrimes.all (fun q => decide q.Prime) = true := by
  decide +kernel

private def trial (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 10201 ∧ (p.gcd primorial = 1 ∨ p ≤ 100 ∧ p ∈ smallPrimes))

private theorem trial_sound {p : ℕ} (hc : trial p = true) : p.Prime := by
  obtain ⟨hlo,hhi,hg | ⟨_,hm⟩⟩ := of_decide_eq_true hc
  · by_contra hnp
    have hf := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    have hb : p.minFac < 101 := by
      by_contra! hb
      have hlarge := Nat.pow_le_pow_left hb 2
      omega
    have hprime := Nat.minFac_prime (n := p) (by omega)
    have hd := small_factor_dvd ⟨p.minFac,hb⟩ hprime
    have hboth := Nat.dvd_gcd (Nat.minFac_dvd p) hd
    rw [hg] at hboth
    exact hprime.ne_one (Nat.dvd_one.mp hboth)
  · exact of_decide_eq_true (List.all_eq_true.mp primes_verified p hm)

private def usable (n u : ℕ) : Bool :=
  decide (u ≤ n ∧ (n-u) % 2 = 1) && trial (n-u)

private def hit (n : ℕ) : Bool :=
  table.any (fun row => usable n row.1)

private def sweep (lo : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => hit (lo+m) && sweep lo m

private theorem hit_of_sweep (lo n m : ℕ) (hs : sweep lo m = true)
    (hlo : lo ≤ n) (hhi : n < lo+m) : hit n = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    have h := Bool.and_eq_true_iff.mp hs
    by_cases hn : n = lo+m
    · simpa only [hn] using h.1
    · exact ih h.2 (by omega)

private theorem witness_of_hit (n : ℕ) (h : hit n = true) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n := by
  obtain ⟨⟨u,s,t⟩, hm, hp⟩ := List.any_eq_true.mp h
  have ha := List.all_eq_true.mp verified_table (u,s,t) hm
  change decide (1<s ∧ 1<t ∧ (Nat.fib s % 2 = 1 ∨ Nat.fib t % 2 = 1) ∧
    Nat.fib s + Nat.fib t ^ 2 = u) = true at ha
  have hp' := Bool.and_eq_true_iff.mp hp
  obtain ⟨hs,ht,ho,hu⟩ := of_decide_eq_true ha
  obtain ⟨hul,hodd⟩ := of_decide_eq_true hp'.1
  have hprime := trial_sound hp'.2
  exact ⟨n-u,s,t,hprime,Nat.odd_iff.mpr hodd,hs,ht,
    ho.imp Nat.odd_iff.mpr Nat.odd_iff.mpr, by omega⟩

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem checked_blocks (i : Fin 94) : sweep (5 + 32 * i.val) 32 = true := by
  fin_cases i <;> decide +kernel

/-- Every n in the stated interval has a witness satisfying all of Sun's conditions. -/
theorem finite_prefix (n : ℕ) (hlo : 5 ≤ n) (hhi : n ≤ 3012) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n := by
  let i : Fin 94 := ⟨(n-5)/32, by omega⟩
  apply witness_of_hit n
  exact hit_of_sweep (5 + 32 * i.val) n 32 (checked_blocks i)
    (by dsimp [i]; omega) (by dsimp [i]; omega)


private theorem checked_tail (g : Fin 7) (i : Fin 32) :
    sweep (3013 + 1024 * g.val + 32 * i.val) 32 = true := by
  fin_cases g <;> fin_cases i <;> decide +kernel

/-- Every input from 5 through 10180 satisfies the strengthened parity condition. -/
theorem finite_prefix_10180 (n : ℕ) (hlo : 5 ≤ n) (hhi : n ≤ 10180) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n := by
  by_cases h : n ≤ 3012
  · exact finite_prefix n hlo h
  let g : Fin 7 := ⟨(n-3013)/1024, by omega⟩
  let i : Fin 32 := ⟨((n-3013)%1024)/32, by omega⟩
  apply witness_of_hit n
  exact hit_of_sweep (3013 + 1024*g.val + 32*i.val) n 32 (checked_tail g i)
    (by dsimp [g,i]; omega) (by dsimp [g,i]; omega)

end A154258.Prefix

#print axioms A154258.Prefix.finite_prefix
#print axioms A154258.Prefix.finite_prefix_10180
