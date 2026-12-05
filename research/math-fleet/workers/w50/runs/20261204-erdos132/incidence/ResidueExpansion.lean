import LeadingNorm

namespace Erdos132.ResidueExpansion

variable {R F : Type*} [CommRing R] [Field F]

/-- Removing one residue digit at a time. -/
def carry (tail : R → R) : Nat → R → R
  | 0, a => a
  | k+1, a => tail (carry tail k a)

/-- Coincident low digits allow cancellation of their common lifts in the
ring, leaving the residual difference scaled by precisely 2^k. -/
theorem difference (rho : R →+* F) (lift : F → R) (tail : R → R)
    (expand : ∀ a, a = lift (rho a) + 2*tail a) (a b : R) (k : Nat)
    (same : ∀ j < k, rho (carry tail j a) = rho (carry tail j b)) :
    a-b = (2:R)^k * (carry tail k a - carry tail k b) := by
  induction k with
  | zero => simp [carry]
  | succ k ih =>
    have prev := ih (fun j hj => same j (Nat.lt_succ_of_lt hj))
    have step : carry tail k a - carry tail k b =
        2 * (carry tail (k+1) a - carry tail (k+1) b) := by
      calc carry tail k a - carry tail k b =
            (lift (rho (carry tail k a)) + 2*tail (carry tail k a)) -
            (lift (rho (carry tail k b)) + 2*tail (carry tail k b)) :=
              congrArg₂ (fun x y : R => x-y) (expand _) (expand _)
           _ = _ := by rw [same k (Nat.lt_succ_self k)]; simp only [carry]; ring
    rw [prev, step, pow_succ, mul_assoc]

def digit (rho : R →+* F) (tail : R → R) (i : Nat) (z : R × R) : F :=
  if i%2 = 0 then rho (carry tail (i/2) z.1 + carry tail (i/2) z.2)
  else rho (carry tail (i/2) z.2)

theorem even_digit (rho : R →+* F) (tail : R → R) (k : Nat) (z : R × R) :
    digit rho tail (k+k) z = rho (carry tail k z.1 + carry tail k z.2) := by
  have mod2 : (k+k)%2=0 := by omega
  have half : (k+k)/2=k := by omega
  simp only [digit, mod2, if_true, half]

theorem odd_digit (rho : R →+* F) (tail : R → R) (k : Nat) (z : R × R) :
    digit rho tail (k+k+1) z = rho (carry tail k z.2) := by
  have mod2 : (k+k+1)%2≠0 := by omega
  have half : (k+k+1)/2=k := by omega
  simp only [digit, if_neg mod2, half]

/-- The two alternating digits recover both coordinate residues at each
completed level, so a shared prefix scales both coordinate differences. -/
theorem differences (rho : R →+* F) (lift : F → R) (tail : R → R)
    (expand : ∀ a, a = lift (rho a) + 2*tail a) (z w : R × R) (k : Nat)
    (same : ∀ i < k+k, digit rho tail i z = digit rho tail i w) :
    z.1-w.1 = (2:R)^k * (carry tail k z.1 - carry tail k w.1) ∧
    z.2-w.2 = (2:R)^k * (carry tail k z.2 - carry tail k w.2) := by
  have components (j : Nat) (hj : j < k) :
      rho (carry tail j z.1) = rho (carry tail j w.1) ∧
      rho (carry tail j z.2) = rho (carry tail j w.2) := by
    have total := same (j+j) (by omega)
    have second := same (j+j+1) (by omega)
    rw [even_digit, even_digit, map_add, map_add] at total
    rw [odd_digit, odd_digit] at second
    exact ⟨add_right_cancel (second ▸ total), second⟩
  exact ⟨difference rho lift tail expand _ _ k (fun j hj => (components j hj).1),
    difference rho lift tail expand _ _ k (fun j hj => (components j hj).2)⟩

end Erdos132.ResidueExpansion

#print axioms Erdos132.ResidueExpansion.difference
#print axioms Erdos132.ResidueExpansion.differences
