import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

namespace A247824Inverse

/-- Comparing the product of primes above 2^k with the entire primorial
gives an explicit counting bound with integer coefficients and no logs. -/
theorem dyadic_prime_count (k X : ℕ) :
    k*Nat.primeCounting X≤2*X+k*Nat.primeCounting (2^k) := by
  classical
  by_cases cut : 2^k≤X
  · let S := X.primesLE \ (2^k).primesLE
    have sub : (2^k).primesLE⊆X.primesLE := Nat.primesLE_mono cut
    have large (p : ℕ) (hp : p∈S) : 2^k≤p := by
      have h := Finset.mem_sdiff.mp hp
      have prime := Nat.prime_of_mem_primesLE h.1
      by_contra! small
      exact h.2 (Nat.mem_primesLE.mpr ⟨small.le,prime⟩)
    have lower : (2^k)^S.card≤∏ p∈S,p :=
      Finset.pow_card_le_prod S id (2^k) large
    have incl : S⊆X.primesLE := Finset.sdiff_subset
    have dvd : (∏ p∈S,p)∣primorial X := by
      rw [primorial_eq_prod_primesLE]
      exact Finset.prod_dvd_prod_of_subset S X.primesLE id incl
    have powers : (2:ℕ)^(k*S.card)≤2^(2*X) := calc
      _ = (2^k)^S.card := pow_mul _ _ _
      _ ≤ ∏ p∈S,p := lower
      _ ≤ primorial X := Nat.le_of_dvd (primorial_pos X) dvd
      _ ≤ 4^X := primorial_le_four_pow X
      _ = 2^(2*X) := (pow_mul (2:ℕ) 2 X).symm
    have count : k*S.card≤2*X :=
      (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 powers
    have card : S.card=Nat.primeCounting X-Nat.primeCounting (2^k) := by
      change (X.primesLE \ (2^k).primesLE).card=_
      rw [Finset.card_sdiff_of_subset sub,Nat.primesLE_card_eq_primeCounting,
        Nat.primesLE_card_eq_primeCounting]
    have before := Nat.monotone_primeCounting cut
    have split : Nat.primeCounting X=S.card+Nat.primeCounting (2^k) := by omega
    calc
      k*Nat.primeCounting X = k*S.card+k*Nat.primeCounting (2^k) := by rw [split,Nat.mul_add]
      _ ≤ _ := Nat.add_le_add_right count _
  · have small := Nat.monotone_primeCounting (Nat.le_of_not_ge cut)
    exact (Nat.mul_le_mul_left k small).trans (by omega)

/-- Global large-index exclusion for every integer slope at most 19. The
constants are obtained by eight integer applications of the primorial bound. -/
theorem all_small_slopes_large_index (m s : ℕ) (hm : 1304186019744≤m) (hs : s≤19) :
    s*(m+1322164)<Nat.nth Nat.Prime (m-1)+20868473 := by
  have at10 : Nat.primeCounting 1024≤172 := by decide +kernel
  have at14 : Nat.primeCounting 16384≤3448 := by
    have h := dyadic_prime_count 10 16384
    change 10*Nat.primeCounting 16384≤32768+10*Nat.primeCounting 1024 at h
    omega
  have at18 : Nat.primeCounting 262144≤40897 := by
    have h := dyadic_prime_count 14 262144
    change 14*Nat.primeCounting 262144≤524288+14*Nat.primeCounting 16384 at h
    omega
  have at22 : Nat.primeCounting 4194304≤506930 := by
    have h := dyadic_prime_count 18 4194304
    change 18*Nat.primeCounting 4194304≤8388608+18*Nat.primeCounting 262144 at h
    omega
  have at26 : Nat.primeCounting 67108864≤6607735 := by
    have h := dyadic_prime_count 22 67108864
    change 22*Nat.primeCounting 67108864≤134217728+22*Nat.primeCounting 4194304 at h
    omega
  have at30 : Nat.primeCounting 1073741824≤89203259 := by
    have h := dyadic_prime_count 26 1073741824
    change 26*Nat.primeCounting 1073741824≤2147483648+26*Nat.primeCounting 67108864 at h
    omega
  have at35 : Nat.primeCounting 34359738368≤2379852483 := by
    have h := dyadic_prime_count 30 34359738368
    change 30*Nat.primeCounting 34359738368≤68719476736+30*Nat.primeCounting 1073741824 at h
    omega
  have at40 : Nat.primeCounting 1099511627776≤65209088355 := by
    have h := dyadic_prime_count 35 1099511627776
    change 35*Nat.primeCounting 1099511627776≤2199023255552+35*Nat.primeCounting 34359738368 at h
    omega
  let x := 19*(m+1322164)-20868473
  have bound := dyadic_prime_count 40 x
  change 40*Nat.primeCounting x≤2*x+40*Nat.primeCounting 1099511627776 at bound
  have rank : Nat.primeCounting (Nat.nth Nat.Prime (m-1))=m := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (m-1)+1)=m
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have mult := Nat.mul_le_mul_right (m+1322164) hs
  by_contra! below
  have leX : Nat.nth Nat.Prime (m-1)≤x := by dsimp [x]; omega
  have many : m≤Nat.primeCounting x := rank.symm.le.trans (Nat.monotone_primeCounting leX)
  dsimp only [x] at bound many
  omega

#print axioms dyadic_prime_count
#print axioms all_small_slopes_large_index
end A247824Inverse
