import Repeated41FullBinaryOrderD20
import Repeated41FullBinaryCofactorD20
import Repeated41CatalogueRowsDataD20
import Repeated41TailTwoGapsD20
import Support53791Catalogue

namespace Repeated41FullBinaryPhysicalD20

open Repeated41FullBinaryOrderD20 Repeated41TailRows Repeated41Tail1913Structure
open Erdos1052.Support53791.Catalogue Repeated41CatalogueRowsD20

/-- For the whole half-exponent, only 5 can be both a binary root and a catalogue entry or anchor. -/
theorem catalogue_root_is_five {u p : ℕ} {ordinary : ℕ → Prop} (laws : Laws u ordinary)
    (lower : LargeDivisors u) (mem : p ∈ primes ∨ p ∈ anchors) (root : p ∣ 4^u+1) : p = 5 := by
  obtain ⟨r, ok, bounded⟩ := certified_row p mem
  have small : splitIsSmall r = true := by cases r <;> exact bounded
  exact (sound_full r ok small laws.odd lower root).resolve_right
    (fun h => Repeated41TailCatalogueRootWitnessD20.exclude369541363 laws h.2)

/-- Every non-5 prime factor of the full binary component is ordinary and exceeds one trillion.
The factor can belong to a composite-index component. No cap on ordinary primes is assumed. -/
theorem every_nonfive_root {u p : ℕ} {ordinary occurs : ℕ → Prop} (laws : Laws u ordinary)
    (lower : LargeDivisors u) (successors : SuccessorLaw occurs) (incl : ∀ q, ordinary q → occurs q)
    (prime : p.Prime) (nf : p ≠ 5) (root : p ∣ 4^u+1) : ordinary p ∧ 10^12 < p := by
  have outside : p ∉ anchors := fun ha => nf (catalogue_root_is_five laws lower (Or.inr ha) root)
  have ho := laws.seed p ⟨Nat.prime_def.mp prime, outside⟩
    (Repeated41TailOddMultiplier.lift root (dvd_refl u) laws.odd)
  refine ⟨ho, ?_⟩
  by_contra! bounded
  exact nf (catalogue_root_is_five laws lower (Or.inl (covers successors p (incl p ho) bounded)) root)

/-- Removing the one factor 5 produces an integer coprime to the entire trillion factorial. -/
theorem quotient_coprime_trillion_factorial {u : ℕ} {ordinary occurs : ℕ → Prop}
    (laws : Laws u ordinary) (lower : LargeDivisors u) (successors : SuccessorLaw occurs)
    (incl : ∀ p, ordinary p → occurs p) : Nat.Coprime ((4^u+1)/5) ((10^12).factorial) := by
  have away : ¬5 ∣ u := fun div => by have := lower 5 div (by decide); omega
  apply Repeated41FullBinaryCofactorD20.coprime_factorial (u := u) (bound := 10^12) laws.odd away
  intro p prime factor
  by_cases five : p = 5
  · exact Or.inl five
  exact Or.inr (every_nonfive_root laws lower successors incl prime five factor).2

private theorem full_gcd_factorial {n bound : ℕ} (five : 5 ∣ n) (enough : 5 ≤ bound)
    (cop : Nat.Coprime (n/5) bound.factorial) : Nat.gcd n bound.factorial = 5 := calc
  Nat.gcd n bound.factorial = Nat.gcd (5*(n/5)) bound.factorial :=
    congrArg (fun k => Nat.gcd k bound.factorial) (Nat.mul_div_cancel' five).symm
  _ = Nat.gcd 5 bound.factorial := cop.gcd_mul_right_cancel 5
  _ = 5 := Nat.gcd_eq_left (Nat.dvd_factorial (by decide) enough)

/-- The gcd of the full component and the trillion factorial is exactly 5. -/
theorem binary_gcd_trillion_factorial {u : ℕ} {ordinary occurs : ℕ → Prop} (laws : Laws u ordinary)
    (lower : LargeDivisors u) (successors : SuccessorLaw occurs) (incl : ∀ p, ordinary p → occurs p) :
    Nat.gcd (4^u+1) ((10^12).factorial) = 5 := by
  have away : ¬5 ∣ u := fun div => by have := lower 5 div (by decide); omega
  exact full_gcd_factorial (n := 4^u+1) (bound := 10^12)
    (Repeated41FullBinaryCofactorD20.single_five laws.odd away).1 (by decide)
    (quotient_coprime_trillion_factorial laws lower successors incl)

private theorem small_divisor_of_coprime {n bound f : ℕ} (positive : 0 < n) (five : 5 ∣ n)
    (cop : Nat.Coprime (n / 5) bound.factorial) (small : f ≤ bound) (divides : f ∣ n) :
    f = 1 ∨ f = 5 := by
  have pos := Nat.pos_of_dvd_of_pos divides positive
  have hf := Nat.dvd_factorial pos small
  have clean := cop.symm.of_dvd_left hf
  have div : f ∣ 5*(n/5) := by rw [Nat.mul_div_cancel' five]; exact divides
  exact (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (clean.dvd_of_dvd_mul_right div)

/-- The complete list of positive divisors of the binary component through one trillion is 1 and 5. -/
theorem bounded_divisor_iff {u f : ℕ} {ordinary occurs : ℕ → Prop} (laws : Laws u ordinary)
    (lower : LargeDivisors u) (successors : SuccessorLaw occurs) (incl : ∀ p, ordinary p → occurs p)
    (small : f ≤ 10^12) : f ∣ 4^u+1 ↔ f = 1 ∨ f = 5 := by
  have away : ¬5 ∣ u := fun div => by have := lower 5 div (by decide); omega
  have five := (Repeated41FullBinaryCofactorD20.single_five laws.odd away).1
  constructor
  · exact small_divisor_of_coprime (n := 4^u+1) (bound := 10^12) (f := f) (Nat.succ_pos (4^u)) five
      (quotient_coprime_trillion_factorial laws lower successors incl) small
  · rintro (rfl | rfl)
    · exact one_dvd _
    · exact five

/-- The original full-exponent residue and size assumptions supply the structural divisor gap. -/
theorem from_original_exponent {a : ℕ} {ordinary occurs : ℕ → Prop}
    (laws : Laws (a / 2) ordinary) (successors : SuccessorLaw occurs) (incl : ∀ p, ordinary p → occurs p)
    (ha : a % 4 = 2) (h20 : a % 20 ≠ 10) (h28 : a % 28 ≠ 14) (h64 : 64 ≤ a) (h3 : ¬3 ∣ a) :
    (∀ p : ℕ, p.Prime → p ≠ 5 → p ∣ 4^(a/2)+1 → ordinary p ∧ 10^12 < p) ∧
    Nat.Coprime ((4^(a/2)+1)/5) ((10^12).factorial) ∧
    Nat.gcd (4^(a/2)+1) ((10^12).factorial) = 5 ∧
    ∀ f : ℕ, f ≤ 10^12 → (f ∣ 4^(a/2)+1 ↔ f = 1 ∨ f = 5) := by
  have lower : LargeDivisors (a/2) := by
    intro d hd pos
    have := Repeated41TailTwoGapsD20.divisor_cases laws ha h20 h28 h64 h3 hd pos
    omega
  exact ⟨fun _ prime nf root => every_nonfive_root laws lower successors incl prime nf root,
    quotient_coprime_trillion_factorial laws lower successors incl,
    binary_gcd_trillion_factorial laws lower successors incl,
    fun _ small => bounded_divisor_iff laws lower successors incl small⟩

#print axioms catalogue_root_is_five
#print axioms every_nonfive_root
#print axioms quotient_coprime_trillion_factorial
#print axioms binary_gcd_trillion_factorial
#print axioms bounded_divisor_iff
#print axioms from_original_exponent
end Repeated41FullBinaryPhysicalD20
