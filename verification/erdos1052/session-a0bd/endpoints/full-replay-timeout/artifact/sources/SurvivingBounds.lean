module
prelude
public import SuccessorExclusions
public import Init.Data.Nat.Lcm
public import Init.Data.Fin.Lemmas

public section
namespace EndpointSurvivingBounds
open DirectReturnEndpointSieve

private theorem nextRow {q base step D : Nat} (prime : PrimeDivisors q)
    (above : base < q) (stride : step ∣ q-base)
    (factor : Fin D → Nat)
    (rows : ∀ i : Fin D, i.val = 0 ∨ (1 < factor i ∧ factor i < base+step*i.val ∧
      (base+step*i.val) % factor i = 0)) : base + step*D ≤ q := by
  obtain ⟨i, hi⟩ := stride
  have e : q = base+step*i := by omega
  by_cases small : i < D
  · let j : Fin D := ⟨i, small⟩
    rcases rows j with hz | ⟨lo, up, divides⟩
    · change i = 0 at hz
      rw [hz, Nat.mul_zero, Nat.add_zero] at e
      omega
    · change factor j < base + step*i at up
      change (base + step*i) % factor j = 0 at divides
      rw [← e] at up divides
      rcases prime.2 (factor j) (Nat.dvd_of_mod_eq_zero divides) with h | h <;> omega
  · exact e ▸ Nat.add_le_add_left (Nat.mul_le_mul_left step (by omega)) base

private def factor24 (i : Fin 22) : Nat :=
  ([1,67,88997,5,41,211,13,181,5,241,7,757,6563,5,17,199,19,7,5,13,23,11] : List Nat)[i.val]?.getD 1

private theorem rows24 : ∀ i : Fin 22, i.val = 0 ∨
    (1 < factor24 i ∧ factor24 i < 3453757685761+565526396928*i.val ∧
      (3453757685761+565526396928*i.val) % factor24 i = 0) := by decide +kernel

private theorem lower {q m : Nat} (prime : PrimeDivisors q)
    (cases : m ≤ q ∨ ∃ d, 1 < d ∧ d < q ∧ d ∣ q) : m ≤ q := by
  rcases cases with h | ⟨d, lo, hi, hd⟩
  · exact h
  · rcases prime.2 d hd with h | h <;> omega

/-- Differences of two simultaneous congruence solutions are divisible by the lcm. -/
theorem stride {q base modulus d : Nat} (positive : 1 ≤ base)
    (qres : q % modulus = 1) (bres : base % modulus = 1)
    (qret : d ∣ q+1) (bret : d ∣ base+1) : modulus.lcm d ∣ q-base := by
  have qdvd := Nat.dvd_sub_mod (n := modulus) q
  have bdvd := Nat.dvd_sub_mod (n := modulus) base
  rw [qres] at qdvd
  rw [bres] at bdvd
  have a := Nat.dvd_sub qdvd bdvd
  rw [Nat.sub_sub_sub_cancel_right positive] at a
  have b := Nat.dvd_sub qret bret
  rw [Nat.add_sub_add_right] at b
  exact Nat.lcm_dvd a b

/-- The first remaining congruence row after removing the level-18 endpoint. -/
theorem after18 {q : Nat} (prime : PrimeDivisors q)
    (cls : q % (3*2^(18+2)) = 1) (ret : 53^2 ∣ q+1)
    (different : q ≠ 210817253377) : 219653603329 ≤ q := by
  have low := lower prime (DirectReturnBounds.level18 q cls ret)
  have above := Nat.lt_of_le_of_ne low (Ne.symm different)
  have gap := stride (base := 210817253377) (by decide) cls (by decide) ret (by decide)
  change 8836349952 ∣ q-210817253377 at gap
  exact nextRow (D := 1) prime above gap (fun _ => 1) (by decide +kernel)

/-- Twenty-one more composite rows follow the excluded level-24 endpoint. -/
theorem after24 {q : Nat} (prime : PrimeDivisors q)
    (cls : q % (3*2^(24+2)) = 1) (ret : 53^2 ∣ q+1)
    (different : q ≠ 3453757685761) : 15895338418177 ≤ q := by
  have low := lower prime (DirectReturnBounds.level24 q cls ret)
  have above := Nat.lt_of_le_of_ne low (Ne.symm different)
  have gap := stride (base := 3453757685761) (by decide) cls (by decide) ret (by decide)
  change 565526396928 ∣ q-3453757685761 at gap
  exact nextRow prime above gap factor24 rows24

theorem level18 {n q : Nat} (single : ¬9 ∣ n) (ordinary : EndpointSuccessors.OrdinarySuccessors n)
    (pair : EndpointSuccessors.PairFiveEleven n) (prime : PrimeDivisors q)
    (cls : q % (3*2^(18+2)) = 1) (ret : 53^2 ∣ q+1)
    (hq : q ∣ n) : 219653603329 ≤ q :=
  after18 prime cls ret (fun eq => EndpointSuccessors.endpoint18_absent single ordinary pair (eq ▸ hq))

theorem level24 {n q : Nat} (single : ¬9 ∣ n) (ordinary : EndpointSuccessors.OrdinarySuccessors n)
    (prime : PrimeDivisors q)
    (cls : q % (3*2^(24+2)) = 1) (ret : 53^2 ∣ q+1) (hq : q ∣ n) : 15895338418177 ≤ q :=
  after24 prime cls ret (fun eq => EndpointSuccessors.endpoint24_absent single ordinary (eq ▸ hq))

end EndpointSurvivingBounds
