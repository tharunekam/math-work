import FleetResearch.W104.A401119.GcdFibres
import FleetResearch.W23.A401119.FiberScaling

set_option autoImplicit false

namespace A401119.CanonicalGcd

open Classical Polynomial A401119.GcdFibres MathFleet.W23.A401119 OMA.S_oeis_a401119
open scoped Polynomial

noncomputable section

def normalizedPolynomial (d : ℕ) : (ZMod 2)[X] := (X+1)^d+X^d

/-- The arithmetic right-hand side quantifies only over binary monic
irreducible polynomials dividing X^(2^n)-X. -/
theorem diffUnif_le_iff_binary_gcd (n d B : ℕ) (hn : n ≠ 0) :
    diffUnif n d ≤ B ↔ arithmeticBound (ZMod 2) (2^n) (normalizedPolynomial d) B := by
  classical
  let K := GaloisField 2 n
  letI : NeZero n := ⟨hn⟩
  letI : Fintype K := Fintype.ofFinite _
  have hq : Fintype.card K = 2^n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 n hn
  have hc (b : K) : (fullFibre (ZMod 2) (normalizedPolynomial d) b).card =
      Set.ncard {x : K | (x+1)^d+x^d=b} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [fullFibre, normalizedPolynomial]
  rw [← hq, ← fibre_bound_iff_arithmetic (ZMod 2) (L:=K) (normalizedPolynomial d) B]
  constructor
  · intro h b
    rw [hc]
    exact (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero).trans h
  · intro h
    rw [diffUnif_eq_normalized]
    apply csSup_le
    · exact ⟨_,0,rfl⟩
    · rintro m ⟨b, rfl⟩
      exact (hc b) ▸ h b

end
end A401119.CanonicalGcd
