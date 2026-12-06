import OMAStatements.S_mse_3336724

namespace MathFleet.W864

/-- The factor and exact modular power are sufficient evidence for the registered
existence statement. This lemma is the witness interface used by the search. -/
theorem from_factor_and_residue (k t q : ℕ) (hk : 0 < k) (ht : 1 < t) (hq : 1 < q)
    (hf : k ^ 4 + 1 = t*q) (hc : 3^(k^4) ≡ 1 [MOD k^4+1]) :
    ∃ j : ℕ, 0 < j ∧ ¬ (j^4+1).Prime ∧ 3^(j^4) ≡ 1 [MOD j^4+1] := by
  refine ⟨k, hk, ?_, hc⟩
  intro hp
  have hd : t ∣ k^4+1 := ⟨q, hf⟩
  rcases (Nat.dvd_prime hp).mp hd with small | full
  · omega
  · have hlt : t*1 < t*q := Nat.mul_lt_mul_of_pos_left hq (by omega)
    rw [Nat.mul_one, ← hf] at hlt
    exact (ne_of_lt hlt) full

end MathFleet.W864
