import Mathlib
import Mod17BranchPrime

/-! W13 delegated support. This draft reuses the previously checked
Mod17BranchPrime module. No root statement, no new axiom declaration.
Compile with that exact module available on the isolated Lean search path.
The full CRT/counting and classical primitive divisor arguments are in README. -/
namespace W13FreePrimeJoint
abbrev ShiftPass := W13Mod17.ShiftPass
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def powMod (q b : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => (powMod q b e * b) % q

def residue (q t b a : ℕ) : ℕ :=
  (2 * powMod q (5460*b) ((t-1)%(q-1)) + 2 * powMod q a 6 + (q-2)) % q

theorem example17 : ∀ a : Fin 17, 0 < a.val →
    residue 17 29 1 a.val ∈ ([0,11,13,14,15] : List ℕ) →
    residue 17 29 1 a.val ∈ ([14,15] : List ℕ) := by decide

theorem example19 : ∀ a : Fin 19, 0 < a.val →
    residue 19 29 3 a.val ∈ ([0,7,11,13,14,15,17] : List ℕ) →
    residue 19 29 3 a.val = 15 := by decide

theorem example31 : ∀ a : Fin 31, 0 < a.val →
    residue 31 29 13 a.val ∈ ([0,7,11,13,14,15,17,19,21,22,23,25,26,27,28,29,30] : List ℕ) →
    residue 31 29 13 a.val = 17 := by decide

private theorem shift_dvd {n j q : ℕ} (h : n % q = j % q) : q ∣ n-j := by
  have hm : n ≡ j [MOD q] := h
  exact hm.symm.dvd'

private theorem wheel_dvd {n j : ℕ} (hw : 720720 ∣ n) (hj : j ∣ 720720) : j ∣ n-j :=
  Nat.dvd_sub (hj.trans hw) (dvd_refl j)
private theorem card_4845 : (4845:ℕ).divisors.card = 16 := by
  change (3 * (5 * (17 * (19)))).divisors.card = 16
  rw [(show Nat.Coprime 3 (5 * (17 * (19))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 5 (17 * (19)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 17 (19) by decide).card_divisors_mul]
  decide

private theorem card_10013 : (10013:ℕ).divisors.card = 8 := by
  change (17 * (19 * (31))).divisors.card = 8
  rw [(show Nat.Coprime 17 (19 * (31)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 19 (31) by decide).card_divisors_mul]
  decide

private theorem card_25296 : (25296:ℕ).divisors.card = 40 := by
  change (16 * (3 * (17 * (31)))).divisors.card = 40
  rw [(show Nat.Coprime 16 (3 * (17 * (31))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 3 (17 * (31)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 17 (31) by decide).card_divisors_mul]
  decide

private theorem card_30628 : (30628:ℕ).divisors.card = 24 := by
  change (4 * (13 * (19 * (31)))).divisors.card = 24
  rw [(show Nat.Coprime 4 (13 * (19 * (31))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 13 (19 * (31)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 19 (31) by decide).card_divisors_mul]
  decide

private theorem card_61256 : (61256:ℕ).divisors.card = 32 := by
  change (8 * (13 * (19 * (31)))).divisors.card = 32
  rw [(show Nat.Coprime 8 (13 * (19 * (31))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 13 (19 * (31)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 19 (31) by decide).card_divisors_mul]
  decide

private theorem card_170221 : (170221:ℕ).divisors.card = 12 := by
  change (289 * (19 * (31))).divisors.card = 12
  rw [(show Nat.Coprime 289 (19 * (31)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 19 (31) by decide).card_divisors_mul]
  decide

private theorem card_190247 : (190247:ℕ).divisors.card = 12 := by
  change (17 * (361 * (31))).divisors.card = 12
  rw [(show Nat.Coprime 17 (361 * (31)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 361 (31) by decide).card_divisors_mul]
  decide

private theorem card_300390 : (300390:ℕ).divisors.card = 64 := by
  change (2 * (3 * (5 * (17 * (19 * (31)))))).divisors.card = 64
  rw [(show Nat.Coprime 2 (3 * (5 * (17 * (19 * (31))))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 3 (5 * (17 * (19 * (31)))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 5 (17 * (19 * (31))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 17 (19 * (31)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 19 (31) by decide).card_divisors_mul]
  decide

private theorem card_310403 : (310403:ℕ).divisors.card = 12 := by
  change (17 * (19 * (961))).divisors.card = 12
  rw [(show Nat.Coprime 17 (19 * (961)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 19 (961) by decide).card_divisors_mul]
  decide

private theorem card_398164 : (398164:ℕ).divisors.card = 36 := by
  change (4 * (169 * (19 * (31)))).divisors.card = 36
  rw [(show Nat.Coprime 4 (169 * (19 * (31))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 169 (19 * (31)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 19 (31) by decide).card_divisors_mul]
  decide

private theorem card_581932 : (581932:ℕ).divisors.card = 36 := by
  change (4 * (13 * (361 * (31)))).divisors.card = 36
  rw [(show Nat.Coprime 4 (13 * (361 * (31))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 13 (361 * (31)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 361 (31) by decide).card_divisors_mul]
  decide

private theorem card_600780 : (600780:ℕ).divisors.card = 96 := by
  change (4 * (3 * (5 * (17 * (19 * (31)))))).divisors.card = 96
  rw [(show Nat.Coprime 4 (3 * (5 * (17 * (19 * (31))))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 3 (5 * (17 * (19 * (31)))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 5 (17 * (19 * (31))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 17 (19 * (31)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 19 (31) by decide).card_divisors_mul]
  decide

private theorem card_901170 : (901170:ℕ).divisors.card = 96 := by
  change (2 * (9 * (5 * (17 * (19 * (31)))))).divisors.card = 96
  rw [(show Nat.Coprime 2 (9 * (5 * (17 * (19 * (31))))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 9 (5 * (17 * (19 * (31)))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 5 (17 * (19 * (31))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 17 (19 * (31)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 19 (31) by decide).card_divisors_mul]
  decide

private theorem card_949468 : (949468:ℕ).divisors.card = 36 := by
  change (4 * (13 * (19 * (961)))).divisors.card = 36
  rw [(show Nat.Coprime 4 (13 * (19 * (961))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 13 (19 * (961)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 19 (961) by decide).card_divisors_mul]
  decide

private theorem card_1501950 : (1501950:ℕ).divisors.card = 96 := by
  change (2 * (3 * (25 * (17 * (19 * (31)))))).divisors.card = 96
  rw [(show Nat.Coprime 2 (3 * (25 * (17 * (19 * (31))))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 3 (25 * (17 * (19 * (31)))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 25 (17 * (19 * (31))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 17 (19 * (31)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 19 (31) by decide).card_divisors_mul]
  decide

private theorem card_5106630 : (5106630:ℕ).divisors.card = 96 := by
  change (2 * (3 * (5 * (289 * (19 * (31)))))).divisors.card = 96
  rw [(show Nat.Coprime 2 (3 * (5 * (289 * (19 * (31))))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 3 (5 * (289 * (19 * (31)))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 5 (289 * (19 * (31))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 289 (19 * (31)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 19 (31) by decide).card_divisors_mul]
  decide

private theorem card_5707410 : (5707410:ℕ).divisors.card = 96 := by
  change (2 * (3 * (5 * (17 * (361 * (31)))))).divisors.card = 96
  rw [(show Nat.Coprime 2 (3 * (5 * (17 * (361 * (31))))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 3 (5 * (17 * (361 * (31)))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 5 (17 * (361 * (31))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 17 (361 * (31)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 361 (31) by decide).card_divisors_mul]
  decide

private theorem card_9312090 : (9312090:ℕ).divisors.card = 96 := by
  change (2 * (3 * (5 * (17 * (19 * (961)))))).divisors.card = 96
  rw [(show Nat.Coprime 2 (3 * (5 * (17 * (19 * (961))))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 3 (5 * (17 * (19 * (961)))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 5 (17 * (19 * (961))) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 17 (19 * (961)) by decide).card_divisors_mul]
  rw [(show Nat.Coprime 19 (961) by decide).card_divisors_mul]
  decide

/-- Two actual shift obstructions in the example joint residue class. -/
theorem forbidden48 {n : ℕ} (hn : 1000000000000000 < n)
    (hw : 720720 ∣ n) (h17 : n%17=14) (h31 : n%31=17) : ¬ ShiftPass n := by
  intro pass
  have d48 : 48 ∣ n-48 := wheel_dvd hw (by decide)
  have d17 : 17 ∣ n-48 := shift_dvd (by simpa using h17)
  have d31 : 31 ∣ n-48 := shift_dvd (by simpa using h31)
  have d1 : 48*17 ∣ n-48 := (show Nat.Coprime 48 17 by decide).mul_dvd_of_dvd_of_dvd d48 d17
  have hd : 25296 ∣ n-48 := (show Nat.Coprime (48*17) 31 by decide).mul_dvd_of_dvd_of_dvd d1 d31
  have low := W13Mod17.divisor_pair_lower hd (show 25296*25296<n-48 by omega)
  have high := pass 48 (by decide) (by omega)
  rw [card_25296] at low
  omega

theorem forbidden15 {n : ℕ} (hn : 1000000000000000 < n)
    (hw : 720720 ∣ n) (h17 : n%17=15) (h19 : n%19=15) : ¬ ShiftPass n := by
  intro pass
  have d15 : 15 ∣ n-15 := wheel_dvd hw (by decide)
  have d17 : 17 ∣ n-15 := shift_dvd (by simpa using h17)
  have d19 : 19 ∣ n-15 := shift_dvd (by simpa using h19)
  have d1 : 15*17 ∣ n-15 := (show Nat.Coprime 15 17 by decide).mul_dvd_of_dvd_of_dvd d15 d17
  have hd : 4845 ∣ n-15 := (show Nat.Coprime (15*17) 19 by decide).mul_dvd_of_dvd_of_dvd d1 d19
  have low := W13Mod17.divisor_pair_lower hd (show 4845*4845<n-15 by omega)
  have high := pass 15 (by decide) (by omega)
  rw [card_4845] at low
  omega

theorem joint_example {n : ℕ} (hn : 1000000000000000 < n)
    (hw : 720720 ∣ n) (h17 : n%17=14 ∨ n%17=15)
    (h19 : n%19=15) (h31 : n%31=17) : ¬ ShiftPass n := by
  rcases h17 with h | h
  · exact forbidden48 hn hw h h31
  · exact forbidden15 hn hw h h19

theorem forcedPrime17 {n : ℕ} (hn : 1000000000000000 < n)
    (hd : 10013 ∣ n-17) (pass : ShiftPass n) :
    Nat.Coprime 10013 ((n-17)/10013) ∧ ((n-17)/10013).Prime := by
  apply W13Mod17.prime_cofactor_of_margins (by decide) hd (by omega) (pass 17 (by decide) (by omega))
  · rw [card_10013]
    decide
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    change p ∣ 17 * (19 * (31)) at hdiv
    simp only [hpr.dvd_mul, Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 17), Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 19), Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 31)] at hdiv
    rcases hdiv with rfl | rfl | rfl
    · constructor
      · omega
      · change 17+2 < 2*(170221:ℕ).divisors.card
        rw [card_170221]
        decide
    · constructor
      · omega
      · change 17+2 < 2*(190247:ℕ).divisors.card
        rw [card_190247]
        decide
    · constructor
      · omega
      · change 17+2 < 2*(310403:ℕ).divisors.card
        rw [card_310403]
        decide

theorem forcedPrime52 {n : ℕ} (hn : 1000000000000000 < n)
    (hd : 30628 ∣ n-52) (pass : ShiftPass n) :
    Nat.Coprime 30628 ((n-52)/30628) ∧ ((n-52)/30628).Prime := by
  apply W13Mod17.prime_cofactor_of_margins (by decide) hd (by omega) (pass 52 (by decide) (by omega))
  · rw [card_30628]
    decide
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    change p ∣ 2 * (2 * (13 * (19 * (31)))) at hdiv
    simp only [hpr.dvd_mul, Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 13), Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 19), Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 31)] at hdiv
    rcases hdiv with rfl | rfl | rfl | rfl | rfl
    · constructor
      · omega
      · change 52+2 < 2*(61256:ℕ).divisors.card
        rw [card_61256]
        decide
    · constructor
      · omega
      · change 52+2 < 2*(61256:ℕ).divisors.card
        rw [card_61256]
        decide
    · constructor
      · omega
      · change 52+2 < 2*(398164:ℕ).divisors.card
        rw [card_398164]
        decide
    · constructor
      · omega
      · change 52+2 < 2*(581932:ℕ).divisors.card
        rw [card_581932]
        decide
    · constructor
      · omega
      · change 52+2 < 2*(949468:ℕ).divisors.card
        rw [card_949468]
        decide

theorem forcedPrime150 {n : ℕ} (hn : 1000000000000000 < n)
    (hd : 300390 ∣ n-150) (pass : ShiftPass n) :
    Nat.Coprime 300390 ((n-150)/300390) ∧ ((n-150)/300390).Prime := by
  apply W13Mod17.prime_cofactor_of_margins (by decide) hd (by omega) (pass 150 (by decide) (by omega))
  · rw [card_300390]
    decide
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    change p ∣ 2 * (3 * (5 * (17 * (19 * (31))))) at hdiv
    simp only [hpr.dvd_mul, Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 17), Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 19), Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 31)] at hdiv
    rcases hdiv with rfl | rfl | rfl | rfl | rfl | rfl
    · constructor
      · omega
      · change 150+2 < 2*(600780:ℕ).divisors.card
        rw [card_600780]
        decide
    · constructor
      · omega
      · change 150+2 < 2*(901170:ℕ).divisors.card
        rw [card_901170]
        decide
    · constructor
      · omega
      · change 150+2 < 2*(1501950:ℕ).divisors.card
        rw [card_1501950]
        decide
    · constructor
      · omega
      · change 150+2 < 2*(5106630:ℕ).divisors.card
        rw [card_5106630]
        decide
    · constructor
      · omega
      · change 150+2 < 2*(5707410:ℕ).divisors.card
        rw [card_5707410]
        decide
    · constructor
      · omega
      · change 150+2 < 2*(9312090:ℕ).divisors.card
        rw [card_9312090]
        decide

theorem branch17 {n : ℕ} (hn : 1000000000000000 < n)
    (h17 : n%17=0) (h19 : n%19=17) (h31 : n%31=17) (pass : ShiftPass n) :
    Nat.Coprime 10013 ((n-17)/10013) ∧ ((n-17)/10013).Prime := by
  have d17 : 17 ∣ n-17 := shift_dvd (by simpa using h17)
  have d19 : 19 ∣ n-17 := shift_dvd (by simpa using h19)
  have d31 : 31 ∣ n-17 := shift_dvd (by simpa using h31)
  have d1 : 17*19 ∣ n-17 := (show Nat.Coprime 17 19 by decide).mul_dvd_of_dvd_of_dvd d17 d19
  exact forcedPrime17 hn ((show Nat.Coprime (17*19) 31 by decide).mul_dvd_of_dvd_of_dvd d1 d31) pass

theorem branch52 {n : ℕ} (hn : 1000000000000000 < n)
    (hw : 720720 ∣ n) (h19 : n%19=14) (h31 : n%31=21) (pass : ShiftPass n) :
    Nat.Coprime 30628 ((n-52)/30628) ∧ ((n-52)/30628).Prime := by
  have d52 : 52 ∣ n-52 := wheel_dvd hw (by decide)
  have d19 : 19 ∣ n-52 := shift_dvd (by simpa using h19)
  have d31 : 31 ∣ n-52 := shift_dvd (by simpa using h31)
  have d1 : 52*19 ∣ n-52 := (show Nat.Coprime 52 19 by decide).mul_dvd_of_dvd_of_dvd d52 d19
  exact forcedPrime52 hn ((show Nat.Coprime (52*19) 31 by decide).mul_dvd_of_dvd_of_dvd d1 d31) pass

theorem branch150 {n : ℕ} (hn : 1000000000000000 < n)
    (hw : 720720 ∣ n) (h17 : n%17=14) (h19 : n%19=17) (h31 : n%31=26) (pass : ShiftPass n) :
    Nat.Coprime 300390 ((n-150)/300390) ∧ ((n-150)/300390).Prime := by
  have d30 : 30 ∣ n-150 := Nat.dvd_sub ((by decide : 30 ∣ 720720).trans hw) (by decide)
  have d17 : 17 ∣ n-150 := shift_dvd (by simpa using h17)
  have d19 : 19 ∣ n-150 := shift_dvd (by simpa using h19)
  have d31 : 31 ∣ n-150 := shift_dvd (by simpa using h31)
  have d1 : 30*17 ∣ n-150 := (show Nat.Coprime 30 17 by decide).mul_dvd_of_dvd_of_dvd d30 d17
  have d2 : (30*17)*19 ∣ n-150 := (show Nat.Coprime (30*17) 19 by decide).mul_dvd_of_dvd_of_dvd d1 d19
  exact forcedPrime150 hn ((show Nat.Coprime ((30*17)*19) 31 by decide).mul_dvd_of_dvd_of_dvd d2 d31) pass

/-- Score transfer at actual successor r+2; the primitive-divisor lower
bound is deliberately an explicit hypothesis, not a hidden axiom. -/
theorem successor_two {n r T : ℕ} (hn : n+2=r+T) (ht : 4<T)
    (lower : T-2 < (r+2).divisors.card) : ¬ ShiftPass n := by
  intro pass
  have hj : 0 < n-(r+2) := by omega
  have hlt : n-(r+2)<n := by omega
  have high := pass (n-(r+2)) hj hlt
  have he : n-(n-(r+2))=r+2 := by omega
  rw [he] at high
  omega

#print axioms example17
#print axioms example19
#print axioms example31
#print axioms joint_example
#print axioms forcedPrime17
#print axioms forcedPrime52
#print axioms forcedPrime150
#print axioms branch17
#print axioms branch52
#print axioms branch150
#print axioms successor_two
end W13FreePrimeJoint
