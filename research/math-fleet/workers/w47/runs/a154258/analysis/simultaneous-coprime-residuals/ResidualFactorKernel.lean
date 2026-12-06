import ResidueCoverKernel

set_option autoImplicit false
namespace A154258.ResidueCertificate
open Nat

/-- Only the odd moduli at the shift's own residue can give a common odd prime. -/
def supportedProduct (a : ℕ) : List Condition → ℕ
  | [] => 2
  | c::rest => if a%c.modulus=c.residue then c.modulus*supportedProduct a rest
    else supportedProduct a rest

private theorem factor_in_conditions {p a : ℕ} (hp : p.Prime) (odd : p≠2)
    (bad : List Condition) (prime : ∀ b∈bad, b.modulus.Prime)
    (divides : p∣supportedProduct a bad) :
    ∃ b∈bad, b.modulus=p ∧ b.residue=a%p := by
  induction bad with
  | nil =>
    change p∣2 at divides
    exact False.elim (odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp divides))
  | cons c rest ih =>
    have tail : ∀ b∈rest, b.modulus.Prime := fun b h => prime b (List.mem_cons_of_mem _ h)
    have lift (h : p∣supportedProduct a rest) :
        ∃ b∈c::rest, b.modulus=p ∧ b.residue=a%p := by
      obtain ⟨b,mem,x,y⟩ := ih tail h
      exact ⟨b,List.mem_cons_of_mem _ mem,x,y⟩
    by_cases active : a%c.modulus=c.residue
    · rw [supportedProduct,if_pos active] at divides
      rcases hp.dvd_mul.mp divides with first | remains
      · have pc := prime c List.mem_cons_self
        have equal : p=c.modulus := (Nat.prime_dvd_prime_iff_eq hp pc).mp first
        exact ⟨c,List.mem_cons_self,equal.symm,by simpa only [equal] using active.symm⟩
      · exact lift remains
    · rw [supportedProduct,if_neg active] at divides
      exact lift divides

/-- A finite positive-power divisibility certificate per pair suffices to exclude every
possible common odd prime, independent of the size of the input n. -/
theorem coprime_of_product_certificate {n a b exponent : ℕ}
    (order : a≤b) (positive : b≤n) (odd : (n-a)%2=1) (bad : List Condition)
    (primes : ∀ c∈bad, c.modulus.Prime)
    (bound : b-a∣(supportedProduct a bad)^exponent)
    (clear : ∀ c∈bad, ¬holds n c) : Coprime (n-a) (n-b) := by
  by_contra failure
  obtain ⟨p,hp,pa,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp failure
  obtain ⟨gap,congr⟩ := factor_forces_condition order positive pa pb
  have ne : p≠2 := by
    rintro rfl
    have eq := Nat.mod_eq_zero_of_dvd pa
    omega
  obtain ⟨c,mem,modEq,offset⟩ := factor_in_conditions hp ne bad primes
    (hp.dvd_of_dvd_pow (gap.trans bound))
  apply clear c mem
  change n%c.modulus=c.residue
  rw [modEq,offset]
  exact congr

#print axioms coprime_of_product_certificate
end A154258.ResidueCertificate
