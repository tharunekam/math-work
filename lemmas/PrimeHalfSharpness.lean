import Repeated41Tail1913Certificates
import Level24PrimeHalves

/-! Explicit supports attaining composite depth eight in a closed ordinary-prime half chain. -/
namespace PrimeHalfSharpness

open ModThreeElementary (IsPrime)
open Level24PrimeHalves (halfIter)
open Repeated41Tail1913Lucas (ByDivisors factorProduct factorMember naturalFactorRules scalarLucas)
open Repeated41Tail1913Certificates (powLoop powLoop_correct knownCons knownNil)

-- The shared checker uses a 40-bit exponent bound; these seeds need up to 62 bits.
private theorem certify (p a : Nat) (fs : List (Nat × Nat)) (hp : 1 < p)
    (bound : p < 2^64) (factored : factorProduct fs = p-1)
    (ret : powLoop p a 64 (p-1) = 1) (known : ∀ f ∈ fs, ByDivisors f.1)
    (proper : fs.all (fun f => decide (powLoop p a 64 ((p-1)/f.1) ≠ 1)) = true) :
    ByDivisors p := by
  have small : p-1 < 2^64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) bound
  apply scalarLucas p a hp ((powLoop_correct p a 64 (p-1) small).symm.trans ret)
  intro q prime divides
  obtain ⟨f, hf, eq⟩ := factorMember naturalFactorRules prime fs known (factored.symm ▸ divides)
  have neq := of_decide_eq_true ((List.all_eq_true.mp proper) f hf)
  have hdiv : (p-1)/f.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small
  rw [powLoop_correct _ _ _ _ hdiv, eq] at neq
  exact neq

private theorem asPrime {p : Nat} : ByDivisors p ↔ IsPrime p := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro a b hab
    rcases h.2 a ⟨b, hab⟩ with one | eq
    · exact Or.inl one
    · subst a
      have cancel : p * 1 = p * b := by simpa only [Nat.mul_one] using hab
      exact Or.inr (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt h.1) cancel).symm
  · intro h
    refine ⟨h.1, ?_⟩
    intro a ha
    obtain ⟨b, hab⟩ := ha
    rcases h.2 a b hab with one | one
    · exact Or.inl one
    · exact Or.inr (by simpa only [one, Nat.mul_one] using hab.symm)

private theorem prime2 : ByDivisors 2 := by
  refine ⟨by decide, ?_⟩
  intro a ha
  have bound := Nat.le_of_dvd (by decide : 0 < 2) ha
  have pos : a ≠ 0 := by rintro rfl; simp at ha
  omega

private theorem support_mem {q n : Nat} (fs : List (Nat × Nat))
    (factored : factorProduct fs = n) (known : ∀ f ∈ fs, ByDivisors f.1)
    (prime : IsPrime q) (dv : q ∣ n) : ∃ f ∈ fs, f.1 = q := by
  apply factorMember naturalFactorRules (asPrime.mpr prime) fs known
  rwa [factored]

private theorem closed_of_table {n : Nat} (fs : List (Nat × Nat))
    (factored : factorProduct fs = n) (known : ∀ f ∈ fs, ByDivisors f.1)
    (rows : fs.all (fun f => decide (5 < f.1 ∧ f.1 ≠ 53 → (f.1+1)/2 ∣ n)) = true) :
    ∀ q : Nat, IsPrime q → 5 < q → q ≠ 53 → q ∣ n → (q+1)/2 ∣ n := by
  intro q prime gt ne dv
  obtain ⟨f, mem, eq⟩ := support_mem fs factored known prime dv
  have row := of_decide_eq_true ((List.all_eq_true.mp rows) f mem)
  rw [eq] at row
  exact row ⟨gt, ne⟩

structure Sharp (p n : Nat) : Prop where
  prime : IsPrime p
  large : 5 < p
  ordinary : p ≠ 53
  active : p % 11 ≠ 1
  start : p ∣ n
  absent : ¬ 11 ∣ n
  closed : ∀ q : Nat, IsPrime q → 5 < q → q ≠ 53 → q ∣ n → (q+1)/2 ∣ n
  prime_prefix : ∀ i : Nat, i < 8 → IsPrime (halfIter i p)
  eighth_dvd : halfIter 8 p ∣ n
  eighth_composite : ¬ IsPrime (halfIter 8 p)

private theorem prime3 : ByDivisors 3 :=
  certify 3 2 [(2,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 knownNil) (by decide +kernel)

private theorem prime5 : ByDivisors 5 :=
  certify 5 2 [(2,2)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 knownNil) (by decide +kernel)

private theorem prime7 : ByDivisors 7 :=
  certify 7 3 [(2,1), (3,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 knownNil)) (by decide +kernel)

private theorem prime11 : ByDivisors 11 :=
  certify 11 2 [(2,1), (5,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime5 knownNil)) (by decide +kernel)

private theorem prime13 : ByDivisors 13 :=
  certify 13 2 [(2,2), (3,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 knownNil)) (by decide +kernel)

private theorem prime17 : ByDivisors 17 :=
  certify 17 3 [(2,4)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 knownNil) (by decide +kernel)

private theorem prime19 : ByDivisors 19 :=
  certify 19 2 [(2,1), (3,2)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 knownNil)) (by decide +kernel)

private theorem prime29 : ByDivisors 29 :=
  certify 29 2 [(2,2), (7,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime7 knownNil)) (by decide +kernel)

private theorem prime31 : ByDivisors 31 :=
  certify 31 3 [(2,1), (3,1), (5,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 knownNil))) (by decide +kernel)

private theorem prime37 : ByDivisors 37 :=
  certify 37 2 [(2,2), (3,2)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 knownNil)) (by decide +kernel)

private theorem prime41 : ByDivisors 41 :=
  certify 41 6 [(2,3), (5,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime5 knownNil)) (by decide +kernel)

private theorem prime43 : ByDivisors 43 :=
  certify 43 3 [(2,1), (3,1), (7,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime7 knownNil))) (by decide +kernel)

private theorem prime53 : ByDivisors 53 :=
  certify 53 2 [(2,2), (13,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime13 knownNil)) (by decide +kernel)

private theorem prime59 : ByDivisors 59 :=
  certify 59 2 [(2,1), (29,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime29 knownNil)) (by decide +kernel)

private theorem prime79 : ByDivisors 79 :=
  certify 79 3 [(2,1), (3,1), (13,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime13 knownNil))) (by decide +kernel)

private theorem prime83 : ByDivisors 83 :=
  certify 83 2 [(2,1), (41,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime41 knownNil)) (by decide +kernel)

private theorem prime89 : ByDivisors 89 :=
  certify 89 3 [(2,3), (11,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime11 knownNil)) (by decide +kernel)

private theorem prime103 : ByDivisors 103 :=
  certify 103 5 [(2,1), (3,1), (17,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime17 knownNil))) (by decide +kernel)

private theorem prime179 : ByDivisors 179 :=
  certify 179 2 [(2,1), (89,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime89 knownNil)) (by decide +kernel)

private theorem prime211 : ByDivisors 211 :=
  certify 211 2 [(2,1), (3,1), (5,1), (7,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 knownNil)))) (by decide +kernel)

private theorem prime233 : ByDivisors 233 :=
  certify 233 3 [(2,3), (29,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime29 knownNil)) (by decide +kernel)

private theorem prime239 : ByDivisors 239 :=
  certify 239 7 [(2,1), (7,1), (17,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime7 (knownCons prime17 knownNil))) (by decide +kernel)

private theorem prime359 : ByDivisors 359 :=
  certify 359 7 [(2,1), (179,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime179 knownNil)) (by decide +kernel)

private theorem prime419 : ByDivisors 419 :=
  certify 419 2 [(2,1), (11,1), (19,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime11 (knownCons prime19 knownNil))) (by decide +kernel)

private theorem prime421 : ByDivisors 421 :=
  certify 421 2 [(2,2), (3,1), (5,1), (7,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 knownNil)))) (by decide +kernel)

private theorem prime467 : ByDivisors 467 :=
  certify 467 2 [(2,1), (233,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime233 knownNil)) (by decide +kernel)

private theorem prime523 : ByDivisors 523 :=
  certify 523 2 [(2,1), (3,2), (29,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime29 knownNil))) (by decide +kernel)

private theorem prime709 : ByDivisors 709 :=
  certify 709 2 [(2,2), (3,1), (59,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime59 knownNil))) (by decide +kernel)

private theorem prime719 : ByDivisors 719 :=
  certify 719 11 [(2,1), (359,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime359 knownNil)) (by decide +kernel)

private theorem prime751 : ByDivisors 751 :=
  certify 751 3 [(2,1), (3,1), (5,3)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 knownNil))) (by decide +kernel)

private theorem prime839 : ByDivisors 839 :=
  certify 839 11 [(2,1), (419,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime419 knownNil)) (by decide +kernel)

private theorem prime947 : ByDivisors 947 :=
  certify 947 2 [(2,1), (11,1), (43,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime11 (knownCons prime43 knownNil))) (by decide +kernel)

private theorem prime1439 : ByDivisors 1439 :=
  certify 1439 7 [(2,1), (719,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime719 knownNil)) (by decide +kernel)

private theorem prime1601 : ByDivisors 1601 :=
  certify 1601 3 [(2,6), (5,2)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime5 knownNil)) (by decide +kernel)

private theorem prime2543 : ByDivisors 2543 :=
  certify 2543 5 [(2,1), (31,1), (41,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime31 (knownCons prime41 knownNil))) (by decide +kernel)

private theorem prime2879 : ByDivisors 2879 :=
  certify 2879 7 [(2,1), (1439,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime1439 knownNil)) (by decide +kernel)

private theorem prime5737 : ByDivisors 5737 :=
  certify 5737 5 [(2,3), (3,1), (239,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime239 knownNil))) (by decide +kernel)

private theorem prime6091 : ByDivisors 6091 :=
  certify 6091 7 [(2,1), (3,1), (5,1), (7,1), (29,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime29 knownNil))))) (by decide +kernel)

private theorem prime8369 : ByDivisors 8369 :=
  certify 8369 3 [(2,4), (523,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime523 knownNil)) (by decide +kernel)

private theorem prime12809 : ByDivisors 12809 :=
  certify 12809 3 [(2,3), (1601,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime1601 knownNil)) (by decide +kernel)

private theorem prime109639 : ByDivisors 109639 :=
  certify 109639 3 [(2,1), (3,2), (6091,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime6091 knownNil))) (by decide +kernel)

private theorem prime853637 : ByDivisors 853637 :=
  certify 853637 2 [(2,2), (7,1), (43,1), (709,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime7 (knownCons prime43 (knownCons prime709 knownNil)))) (by decide +kernel)

private theorem prime5121821 : ByDivisors 5121821 :=
  certify 5121821 2 [(2,2), (5,1), (11,1), (31,1), (751,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime5 (knownCons prime11 (knownCons prime31 (knownCons prime751 knownNil))))) (by decide +kernel)

private theorem prime19735021 : ByDivisors 19735021 :=
  certify 19735021 13 [(2,2), (3,2), (5,1), (109639,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime109639 knownNil)))) (by decide +kernel)

private theorem prime37141339 : ByDivisors 37141339 :=
  certify 37141339 2 [(2,1), (3,1), (13,1), (83,1), (5737,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime13 (knownCons prime83 (knownCons prime5737 knownNil))))) (by decide +kernel)

private theorem prime368771111 : ByDivisors 368771111 :=
  certify 368771111 7 [(2,1), (5,1), (2879,1), (12809,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime5 (knownCons prime2879 (knownCons prime12809 knownNil)))) (by decide +kernel)

private theorem prime99464505841 : ByDivisors 99464505841 :=
  certify 99464505841 22 [(2,4), (3,2), (5,1), (7,1), (19735021,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime19735021 knownNil))))) (by decide +kernel)

private theorem prime198929011681 : ByDivisors 198929011681 :=
  certify 198929011681 61 [(2,5), (3,2), (5,1), (7,1), (19735021,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime19735021 knownNil))))) (by decide +kernel)

private theorem prime397858023361 : ByDivisors 397858023361 :=
  certify 397858023361 11 [(2,6), (3,2), (5,1), (7,1), (19735021,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime19735021 knownNil))))) (by decide +kernel)

private theorem prime795716046721 : ByDivisors 795716046721 :=
  certify 795716046721 11 [(2,7), (3,2), (5,1), (7,1), (19735021,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime19735021 knownNil))))) (by decide +kernel)

private theorem prime1591432093441 : ByDivisors 1591432093441 :=
  certify 1591432093441 23 [(2,8), (3,2), (5,1), (7,1), (19735021,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime19735021 knownNil))))) (by decide +kernel)

private theorem prime3182864186881 : ByDivisors 3182864186881 :=
  certify 3182864186881 34 [(2,9), (3,2), (5,1), (7,1), (19735021,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime19735021 knownNil))))) (by decide +kernel)

private theorem prime6365728373761 : ByDivisors 6365728373761 :=
  certify 6365728373761 31 [(2,10), (3,2), (5,1), (7,1), (19735021,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime19735021 knownNil))))) (by decide +kernel)

private theorem prime12731456747521 : ByDivisors 12731456747521 :=
  certify 12731456747521 17 [(2,11), (3,2), (5,1), (7,1), (19735021,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime19735021 knownNil))))) (by decide +kernel)

private theorem prime29215751873495041 : ByDivisors 29215751873495041 :=
  certify 29215751873495041 11 [(2,18), (3,3), (5,1), (7,2), (43,1), (467,1), (839,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime43 (knownCons prime467 (knownCons prime839 knownNil))))))) (by decide +kernel)

private theorem prime58431503746990081 : ByDivisors 58431503746990081 :=
  certify 58431503746990081 19 [(2,19), (3,3), (5,1), (7,2), (43,1), (467,1), (839,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime43 (knownCons prime467 (knownCons prime839 knownNil))))))) (by decide +kernel)

private theorem prime116863007493980161 : ByDivisors 116863007493980161 :=
  certify 116863007493980161 11 [(2,20), (3,3), (5,1), (7,2), (43,1), (467,1), (839,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime43 (knownCons prime467 (knownCons prime839 knownNil))))))) (by decide +kernel)

private theorem prime233726014987960321 : ByDivisors 233726014987960321 :=
  certify 233726014987960321 11 [(2,21), (3,3), (5,1), (7,2), (43,1), (467,1), (839,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime43 (knownCons prime467 (knownCons prime839 knownNil))))))) (by decide +kernel)

private theorem prime467452029975920641 : ByDivisors 467452029975920641 :=
  certify 467452029975920641 29 [(2,22), (3,3), (5,1), (7,2), (43,1), (467,1), (839,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime43 (knownCons prime467 (knownCons prime839 knownNil))))))) (by decide +kernel)

private theorem prime934904059951841281 : ByDivisors 934904059951841281 :=
  certify 934904059951841281 23 [(2,23), (3,3), (5,1), (7,2), (43,1), (467,1), (839,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime43 (knownCons prime467 (knownCons prime839 knownNil))))))) (by decide +kernel)

private theorem prime1869808119903682561 : ByDivisors 1869808119903682561 :=
  certify 1869808119903682561 23 [(2,24), (3,3), (5,1), (7,2), (43,1), (467,1), (839,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime43 (knownCons prime467 (knownCons prime839 knownNil))))))) (by decide +kernel)

private theorem prime3739616239807365121 : ByDivisors 3739616239807365121 :=
  certify 3739616239807365121 17 [(2,25), (3,3), (5,1), (7,2), (43,1), (467,1), (839,1)] (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime43 (knownCons prime467 (knownCons prime839 knownNil))))))) (by decide +kernel)

def N1 : Nat := 18420905616733996360583592601923557771315555555702211619885652622136634100497274351619118793174461904708353665981344170380953498574428179794955796631122781489467708728514506769908592720
def P1 : Nat := 3739616239807365121
private def factors1 : List (Nat × Nat) := [(2,4), (3,3), (5,1), (17,1), (19,1), (31,1), (37,1), (53,1), (211,1), (421,1), (2543,1), (8369,1), (853637,1), (5121821,1), (368771111,1), (29215751873495041,1), (58431503746990081,1), (116863007493980161,1), (233726014987960321,1), (467452029975920641,1), (934904059951841281,1), (1869808119903682561,1), (3739616239807365121,1)]
private theorem known1 : ∀ f ∈ factors1, ByDivisors f.1 :=
  (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime17 (knownCons prime19 (knownCons prime31 (knownCons prime37 (knownCons prime53 (knownCons prime211 (knownCons prime421 (knownCons prime2543 (knownCons prime8369 (knownCons prime853637 (knownCons prime5121821 (knownCons prime368771111 (knownCons prime29215751873495041 (knownCons prime58431503746990081 (knownCons prime116863007493980161 (knownCons prime233726014987960321 (knownCons prime467452029975920641 (knownCons prime934904059951841281 (knownCons prime1869808119903682561 (knownCons prime3739616239807365121 knownNil)))))))))))))))))))))))
private theorem factorization1 : factorProduct factors1 = N1 := by decide +kernel
theorem example1 : Sharp P1 N1 := by
  refine ⟨asPrime.mp prime3739616239807365121, by decide, by decide, by decide, by decide +kernel, by decide +kernel,
    closed_of_table factors1 factorization1 known1 (by decide +kernel), ?_, by decide +kernel, ?_⟩
  · intro i hi
    have ix : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases ix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact asPrime.mp prime3739616239807365121
    · exact asPrime.mp prime1869808119903682561
    · exact asPrime.mp prime934904059951841281
    · exact asPrime.mp prime467452029975920641
    · exact asPrime.mp prime233726014987960321
    · exact asPrime.mp prime116863007493980161
    · exact asPrime.mp prime58431503746990081
    · exact asPrime.mp prime29215751873495041
  · intro hp
    rcases hp.2 37 394807457749933 (by decide +kernel) with h | h
    · exact (by decide : 37 ≠ 1) h
    · exact (by decide : 394807457749933 ≠ 1) h

theorem stride_example1 : 2^25 ∣ (P1-1) := by decide +kernel

def N2 : Nat := 126962789078959983026769775750635859069690877280528251417425365303080703121661676556723398616559005950667428726873456189120
def P2 : Nat := 12731456747521
private def factors2 : List (Nat × Nat) := [(2,6), (3,1), (5,1), (7,1), (13,1), (19,1), (37,1), (53,2), (79,1), (103,1), (947,1), (37141339,1), (99464505841,1), (198929011681,1), (397858023361,1), (795716046721,1), (1591432093441,1), (3182864186881,1), (6365728373761,1), (12731456747521,1)]
private theorem known2 : ∀ f ∈ factors2, ByDivisors f.1 :=
  (knownCons prime2 (knownCons prime3 (knownCons prime5 (knownCons prime7 (knownCons prime13 (knownCons prime19 (knownCons prime37 (knownCons prime53 (knownCons prime79 (knownCons prime103 (knownCons prime947 (knownCons prime37141339 (knownCons prime99464505841 (knownCons prime198929011681 (knownCons prime397858023361 (knownCons prime795716046721 (knownCons prime1591432093441 (knownCons prime3182864186881 (knownCons prime6365728373761 (knownCons prime12731456747521 knownNil))))))))))))))))))))
private theorem factorization2 : factorProduct factors2 = N2 := by decide +kernel
theorem example2 : Sharp P2 N2 := by
  refine ⟨asPrime.mp prime12731456747521, by decide, by decide, by decide, by decide +kernel, by decide +kernel,
    closed_of_table factors2 factorization2 known2 (by decide +kernel), ?_, by decide +kernel, ?_⟩
  · intro i hi
    have ix : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases ix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact asPrime.mp prime12731456747521
    · exact asPrime.mp prime6365728373761
    · exact asPrime.mp prime3182864186881
    · exact asPrime.mp prime1591432093441
    · exact asPrime.mp prime795716046721
    · exact asPrime.mp prime397858023361
    · exact asPrime.mp prime198929011681
    · exact asPrime.mp prime99464505841
  · intro hp
    rcases hp.2 13 3825557917 (by decide +kernel) with h | h
    · exact (by decide : 13 ≠ 1) h
    · exact (by decide : 3825557917 ≠ 1) h

theorem repeated53_example2 (q : Nat) : IsPrime q ∧ q ≠ 2 ∧ q^2 ∣ N2 ↔ q = 53 := by
  constructor
  · rintro ⟨prime, odd, sq⟩
    have dv : q ∣ N2 := Nat.dvd_trans (show q ∣ q^2 from ⟨q, by simp [Nat.pow_succ]⟩) sq
    obtain ⟨f, mem, eq⟩ := support_mem factors2 factorization2 known2 prime dv
    have table : factors2.all (fun f => decide (f.1 ≠ 2 ∧ f.1^2 ∣ N2 → f.1 = 53)) = true := by decide +kernel
    have row := of_decide_eq_true ((List.all_eq_true.mp table) f mem)
    rw [eq] at row
    exact row ⟨odd, sq⟩
  · rintro rfl
    exact ⟨asPrime.mp prime53, by decide, by decide +kernel⟩
theorem exact_binary_example2 : 2^6 ∣ N2 ∧ ¬ 2^7 ∣ N2 := by decide +kernel
theorem stride_example2 : 2^11 ∣ (P2-1) := by decide +kernel

end PrimeHalfSharpness
