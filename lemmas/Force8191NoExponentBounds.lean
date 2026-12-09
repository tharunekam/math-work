module
prelude
public import Force8191SupplierStrengthening
public import Force8191Exponent
import Init.Data.List.Nat.Range
import Init.Omega

public section
namespace Force8191NoExponentBounds
open Force8191Euler Force8191ListBalance Force8191TerminalPowers

private theorem prime29 : PrimeByDivisors 29 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have table : (List.range 30).all (fun j => decide (j ∣ 29 → j=1 ∨ j=29)) = true := by decide +kernel
  have bound := Nat.le_of_dvd (by decide : 0<29) hd
  exact (of_decide_eq_true (List.all_eq_true.mp table d (List.mem_range.mpr (by omega)))) hd

/-- Assuming the two ordinary supplier laws for the 41-component also hold,
the binary congruence is the only restriction on either exponent needed here. -/
theorem forced {n a e : Nat} (P : List Nat) (nd : P.Nodup)
    (ordinary : ∀ p ∈ P, PrimeByDivisors p ∧ p ≠ 2 ∧ p ∣ n)
    (included : ∀ p ∈ core, p ∈ P)
    (balance : (2^a+1)*(1+41^e)*eulerNum P = 2^(a+1)*41^e*P.prod)
    (small : ∀ p ∈ P, p ≤ 5641 → p ∈ core)
    (child : ∀ q, PrimeByDivisors q → q ≠ 2 → q ≠ 41 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (unique : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r)
    (seedExclusive : ∀ q ∈ P, q ∣ 2^a+1 → ∀ p ∈ P, ¬q ∣ p+1)
    (squareFree : ∀ q ∈ P, ∀ p ∈ P, ¬q*q ∣ p+1)
    (repeatedChild : ∀ q, PrimeByDivisors q → q ≠ 2 → q ≠ 41 → q ∣ 1+41^e → q ∈ P)
    (repeatedExclusive : ∀ q ∈ P, q ∣ 1+41^e → ∀ p ∈ P, ¬q ∣ p+1)
    (ha : a%4 = 2) : 8191 ∣ n := by
  have hpos : 0 < P.prod := List.prod_pos_iff_forall_pos_nat.mpr
    (fun p hp => Nat.lt_trans (by decide : 0 < 1) (ordinary p hp).1.1)
  have no3 : ¬3 ∣ 1+41^e := fun hd =>
    repeatedExclusive 3 (included 3 (by decide)) hd 5 (included 5 (by decide)) (by decide)
  have no29 : ¬29 ∣ 1+41^e := by
    intro h
    have hit := repeatedChild 29 prime29 (by decide) (by decide) h
    exact (by decide : 29 ∉ core) (small 29 hit (by decide))
  exact Force8191SupplierStrengthening.forced P nd ordinary included balance small child
    unique seedExclusive squareFree ha (Force8191Exponent.four_le e (exponent_pos hpos balance) no3 no29)

end Force8191NoExponentBounds
