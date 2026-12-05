import SubcubeBound

/-! Equality in the degree bound determines the complete vertex degree
histogram, with the count of upper-level vertices expressed integrally. -/
namespace MathFleet.W58.Subcube
open scoped BigOperators

private theorem secant_strict {h d : ℕ} (hd : d ≠ h) (hd' : d ≠ h+1) :
    2^h * d + 2^h < 2^d + 2^h * h := by
  by_cases hlo : d < h
  · have hmul := Nat.mul_le_mul_left (2^h) (show d+1 ≤ h by omega)
    nlinarith only [hmul, Nat.two_pow_pos d]
  · let t := d-(h+2)
    have ht : d = h+(t+2) := by dsimp [t]; omega
    have gap (s : ℕ) : s+3 < 2^(s+2) := by
      induction s with
      | zero => decide
      | succ s ih =>
        rw [show s.succ+2 = (s+2)+1 by omega, pow_succ]
        omega
    have hmul := Nat.mul_lt_mul_of_pos_left (gap t) (Nat.two_pow_pos h)
    rw [ht, pow_add]
    nlinarith only [hmul]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Sharpness of the degree sum forces equality in the exponential moment,
degrees at the two neighbouring levels, and the size of their two classes. -/
theorem extremal_degrees (r : I → Row I) (hs : SquareFree r) (h k : ℕ)
    (hn : Fintype.card I + 1 = 2^h + k)
    (he : 2^h * (∑ x : Finset I, (active r x).card) =
      Fintype.card (Finset I) * (2^h * h + k)) :
    (∑ x : Finset I, 2^(active r x).card) = Fintype.card (Finset I) * (Fintype.card I + 1) ∧
    (∀ x : Finset I, (active r x).card = h ∨ (active r x).card = h+1) ∧
    2^h * (Finset.univ.filter (fun x : Finset I => (active r x).card = h+1)).card =
      Fintype.card (Finset I) * k := by
  classical
  have upper := subcube_moment r hs
  rw [hn] at upper
  have hsums := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset I)))
    (fun x _ => SubcubeCount.dyadic_secant h (active r x).card)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsums
  have moment : (∑ x : Finset I, 2^(active r x).card) =
      Fintype.card (Finset I) * (2^h + k) := by
    nlinarith only [upper, hsums, he]
  have levels (x : Finset I) : (active r x).card = h ∨ (active r x).card = h+1 := by
    by_contra! hx
    have strict := Finset.sum_lt_sum
      (s := (Finset.univ : Finset (Finset I)))
      (fun u _ => SubcubeCount.dyadic_secant h (active r u).card)
      ⟨x, Finset.mem_univ _, secant_strict hx.1 hx.2⟩
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at strict
    nlinarith only [strict, moment, he]
  refine ⟨by simpa only [hn] using moment, levels, ?_⟩
  have splitDegree (x : Finset I) :
      (active r x).card = h + (if (active r x).card = h+1 then 1 else 0) := by
    rcases levels x with hx | hx <;> simp [hx]
  have total : (∑ x : Finset I, (active r x).card) =
      ∑ x : Finset I, (h + (if (active r x).card = h+1 then 1 else 0)) :=
    Finset.sum_congr rfl (fun x _ => splitDegree x)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.card_filter] at total
  have scaled := congrArg (fun z : ℕ => 2^h * z) total
  dsimp only at scaled
  nlinarith only [he, scaled]

#print axioms extremal_degrees
end MathFleet.W58.Subcube
