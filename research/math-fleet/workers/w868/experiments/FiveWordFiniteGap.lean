import W868Draft.CompactMinimalCorner
import W868Draft.FiveWordUltrafilter

namespace W868.FiveWordRamsey

universe u

attribute [local instance] Ultrafilter.semigroup

/-- Every finite colouring of ordered six-tuples in a semigroup admits three
equally coloured factorizations of the seven-position triangle. -/
theorem finite_gap {M K : Type u} [Semigroup M] [Finite K]
    (a b : M) (C : Colouring M K) :
    ∃ g : Gaps M, leftEdge C a b g = rightEdge C a b g ∧
      rightEdge C a b g = longEdge C a b g := by
  let _ : Nonempty (Ultrafilter M) := ⟨pure a⟩
  obtain ⟨e, _, inv⟩ :=
    W868.CompactCorner.exists_local_inverses (@Ultrafilter.continuous_mul_left M _)
  obtain ⟨A, eA, _, Aa, aA⟩ := inv (pure a)
  obtain ⟨B, eB, Be, Bb, bB⟩ := inv (pure b)
  apply finite_gap_of_products a b C e A B
  · calc
      A * pure a * B * pure b * e = (A * pure a * e) * B * pure b * e := by
        rw [mul_assoc (A * pure a) e B, eB]
      _ = e := by rw [Aa,eB,Bb]
  · rw [aA,bB]
  · calc
      B * pure a * A = B * (e * pure a * A) := by rw [← mul_assoc,← mul_assoc,Be]
      _ = B := by rw [aA,Be]
  · calc
      B * pure b * A = (B * pure b * e) * A := by rw [mul_assoc (B * pure b) e A,eA]
      _ = A := by rw [Bb,eA]

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.finite_gap
