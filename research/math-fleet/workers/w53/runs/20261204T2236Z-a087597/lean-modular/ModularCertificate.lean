import Mathlib

namespace A087597.ModularCertificate

/-- Padded digit contribution for counts `2,q−1,q` of coefficients `4,8,2`,
    expressed after reducing each power of ten to one and removing the top transition. -/
def reducedBlocks (q : ℤ) : ℤ :=
  220 + 156 + 356 * (q - 1) + 312 * (q - 1) * (q - 2) +
  33 * q + 22 * q * (q - 1) + 624 * (q - 1) + 176 * q +
  156 * q * (q - 1) - 20

theorem reducedBlocks_eq (q : ℤ) : reducedBlocks q = 5 * q * (98*q + 15) := by
  unfold reducedBlocks
  ring

theorem index_sum_eq (q : ℤ) : 2*4 + (q-1)*8 + q*2 = 10*q := by ring

theorem divides_reducedBlocks (q : ℤ) : q ∣ reducedBlocks q := by
  refine ⟨5*(98*q+15), ?_⟩
  rw [reducedBlocks_eq]
  ring

/-- Recover the square discriminant expression from the exact padded digit identity. -/
theorem discriminant_from_blocks (d u v x : ℤ)
    (digits : 10*d = 1660 + 3003*u + 1562*u^2 - 20*v - 1000*x^2) :
    5*(8*d+1) = 6645 + 12012*u + 6248*u^2 - 80*v - 4000*x^2 := by
  linear_combination 4 * digits

/-- This identity exposes the finite counts without division in an arbitrary ring. -/
theorem counts_cancel {R : Type} [CommRing R] (q : R) :
    (220 + 156 + 356*(q-1) + 312*(q-1)*(q-2) + 33*q + 22*q*(q-1)
      + 624*(q-1) + 176*q + 156*q*(q-1) - 20) = 5*q*(98*q+15) := by ring

end A087597.ModularCertificate

#print axioms A087597.ModularCertificate.reducedBlocks_eq
#print axioms A087597.ModularCertificate.index_sum_eq
#print axioms A087597.ModularCertificate.divides_reducedBlocks
#print axioms A087597.ModularCertificate.discriminant_from_blocks
#print axioms A087597.ModularCertificate.counts_cancel
