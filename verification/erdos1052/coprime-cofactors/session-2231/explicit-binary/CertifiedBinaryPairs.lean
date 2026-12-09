module
prelude
public import Extended53PrimeFacts4

@[expose] public section

/-! Arithmetic witnesses for the six explicit divisors of a binary half-exponent. -/

namespace BinaryCofactorCertificates

open PartitionPrimeCertificate Extended53PrimeFacts

/-- Each listed cofactor and its associated seed are prime. The seed is ordinary,
its successor is divisible by nine, and the cofactor is odd. -/
theorem certified_pairs (d : Nat) (hd : d ∈ ([67, 139, 193, 373, 409, 499] : List Nat)) :
    ByDivisors d ∧ ByDivisors (4 * d + 1) ∧ 4 * d + 1 ≠ 53 ∧
      9 ∣ (4 * d + 1) + 1 ∧ d % 2 = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime67, prime269, by decide, by decide, by decide⟩
  · exact ⟨prime139, prime557, by decide, by decide, by decide⟩
  · exact ⟨prime193, prime773, by decide, by decide, by decide⟩
  · exact ⟨prime373, prime1493, by decide, by decide, by decide⟩
  · exact ⟨prime409, prime1637, by decide, by decide, by decide⟩
  · exact ⟨prime499, prime1997, by decide, by decide, by decide⟩

end BinaryCofactorCertificates
