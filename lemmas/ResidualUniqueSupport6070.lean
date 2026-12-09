import ResidualOddChains6070
import Mathlib.Data.Finset.Max

/-!
The residual support and both exponents are uniquely determined by the root
exponent and distinguished prime. A maximal prime in a difference of supports
would have to be supplied by a smaller odd prime's successor.
-/

namespace ResidualOddChains6070

private theorem subset_of_balances {a q b j c k : ℕ} (S T : Finset ℕ) (hq : q.Prime)
    (ps : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q) (pt : ∀ x ∈ T, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (rootT : 2^a+1 ∣ ∏ x ∈ T, x)
    (bs : (2^a+1)*(∏ x ∈ S, (1+x)) = 2^b*q^j*(∏ x ∈ S, x))
    (bt : (2^a+1)*(∏ x ∈ T, (1+x)) = 2^c*q^k*(∏ x ∈ T, x)) : S ⊆ T := by
  classical
  intro w wS
  by_contra wT
  let E := S \ T
  have ne : E.Nonempty := ⟨w,Finset.mem_sdiff.mpr ⟨wS,wT⟩⟩
  let x := E.max' ne
  obtain ⟨xS,xT⟩ := Finset.mem_sdiff.mp (show x ∈ E from E.max'_mem ne)
  obtain ⟨px,x2,xq⟩ := ps x xS
  have xd : x ∣ 2^b*q^j*(∏ y ∈ S, y) := dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun y : ℕ => y) xS) _
  rw [← bs] at xd
  rcases px.dvd_mul.mp xd with root | succ
  · obtain ⟨y,ym,xy⟩ := (px.prime.dvd_finsetProd_iff (fun v : ℕ => v)).mp (root.trans rootT)
    exact xT (((pt y ym).1.dvd_iff_eq px.ne_one).mp xy ▸ ym)
  obtain ⟨v,vs,dv⟩ := (px.prime.dvd_finsetProd_iff (fun y : ℕ => 1+y)).mp succ
  by_cases vt : v ∈ T
  · exact xT ((successor_mem_or_eq T hq (fun z h => (pt z h).1) bt vt px x2 dv).resolve_right (Ne.symm xq))
  have vE : v ∈ E := Finset.mem_sdiff.mpr ⟨vs,vt⟩
  have upper : v ≤ x := Finset.le_max' E v vE
  have lower := Nat.le_of_dvd (by omega : 0 < 1+v) dv
  have vx : v=x := by
    have xo := Nat.odd_iff.mp (px.odd_of_ne_two x2)
    have vo := Nat.odd_iff.mp ((ps v vs).1.odd_of_ne_two (ps v vs).2.1)
    omega
  rw [vx] at dv
  have one : x ∣ 1 := by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub dv (dvd_refl x)
  exact px.ne_one (Nat.dvd_one.mp one)

/-- The full residual prime supports coincide, even if the scales have different exponents. -/
theorem support_unique {a q b j c k : ℕ} (S T : Finset ℕ) (hq : q.Prime)
    (ps : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q) (pt : ∀ x ∈ T, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (rootS : 2^a+1 ∣ ∏ x ∈ S, x) (rootT : 2^a+1 ∣ ∏ x ∈ T, x)
    (bs : (2^a+1)*(∏ x ∈ S, (1+x)) = 2^b*q^j*(∏ x ∈ S, x))
    (bt : (2^a+1)*(∏ x ∈ T, (1+x)) = 2^c*q^k*(∏ x ∈ T, x)) : S = T :=
  Finset.Subset.antisymm (subset_of_balances S T hq ps pt rootT bs bt)
    (subset_of_balances T S hq pt ps rootS bt bs)

/-- For an odd distinguished prime, the support and both exponents are unique. -/
theorem residual_data_unique {a q b j c k : ℕ} (S T : Finset ℕ) (hq : q.Prime) (q2 : q ≠ 2)
    (ps : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q) (pt : ∀ x ∈ T, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (rootS : 2^a+1 ∣ ∏ x ∈ S, x) (rootT : 2^a+1 ∣ ∏ x ∈ T, x)
    (bs : (2^a+1)*(∏ x ∈ S, (1+x)) = 2^b*q^j*(∏ x ∈ S, x))
    (bt : (2^a+1)*(∏ x ∈ T, (1+x)) = 2^c*q^k*(∏ x ∈ T, x)) : S = T ∧ b = c ∧ j = k := by
  have eqS := support_unique S T hq ps pt rootS rootT bs bt
  subst T
  have scale := Nat.eq_of_mul_eq_mul_right (Finset.prod_pos (fun x h => (ps x h).1.pos)) (bs.symm.trans bt)
  have fact := congrArg Nat.factorization scale
  simp only [Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) (pow_ne_zero _ hq.ne_zero),
    Nat.prime_two.factorization_pow, hq.factorization_pow] at fact
  refine ⟨rfl, ?_, ?_⟩
  · have f := congrArg (fun v : ℕ →₀ ℕ => v 2) fact
    simpa [Finsupp.single_apply, q2, Ne.symm q2] using f
  · have f := congrArg (fun v : ℕ →₀ ℕ => v q) fact
    simpa [Finsupp.single_apply, q2, Ne.symm q2] using f

end ResidualOddChains6070
