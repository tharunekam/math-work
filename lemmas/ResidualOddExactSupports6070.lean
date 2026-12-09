import ResidualOddChains6070
import Mathlib.Data.Finset.Max

/-!
An odd residual prime outside the two root primes would divide the successor
of another residual prime. Taking the largest such prime excludes this case.
For indices 7 and 13 the two remaining factors also determine both exponents.
-/

namespace ResidualOddChains6070

private theorem mem_of_dvd_support {p : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (pr : ∀ x ∈ S, x.Prime) (div : p ∣ ∏ x ∈ S, x) : p ∈ S := by
  obtain ⟨x,hx,dvd⟩ := (hp.prime.dvd_finsetProd_iff (fun y : ℕ => y)).mp div
  exact ((pr x hx).dvd_iff_eq hp.ne_one).mp dvd ▸ hx

/-- For the root 3p with p+1 = 4q, no extra odd prime can remain in S. -/
theorem exact_two_roots {a p q b j : ℕ} (S : Finset ℕ) (hp : p.Prime)
    (hq : q.Prime) (q2 : q ≠ 2) (root : 2^a+1 = 3*p) (psucc : 1+p = 4*q)
    (points : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (supply : 2^a+1 ∣ ∏ x ∈ S, x)
    (balance : (2^a+1)*(∏ x ∈ S, (1+x)) = 2^b*q^j*(∏ x ∈ S, x)) :
    S = {3,p} ∧ b = 4 ∧ j = 1 := by
  classical
  have pr : ∀ x ∈ S, x.Prime := fun x mem => (points x mem).1
  have supply' : 3*p ∣ ∏ x ∈ S, x := root ▸ supply
  have mem3 := mem_of_dvd_support Nat.prime_three pr ((dvd_mul_right 3 p).trans supply')
  have memp := mem_of_dvd_support hp pr ((dvd_mul_left p 3).trans supply')
  have contained (r : ℕ) (hr : r ∈ S) : r = 3 ∨ r = p := by
    by_contra bad
    let E := S.filter fun v => v ≠ 3 ∧ v ≠ p
    have hE : E.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr, fun h => bad (.inl h), fun h => bad (.inr h)⟩⟩
    let x := E.max' hE
    have xE : x ∈ E := E.max'_mem hE
    obtain ⟨xS,x3,xp⟩ := Finset.mem_filter.mp xE
    obtain ⟨px,x2,xq⟩ := points x xS
    have xd : x ∣ 2^b*q^j*(∏ y ∈ S, y) :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun y : ℕ => y) xS) _
    rw [← balance, root] at xd
    rcases px.dvd_mul.mp xd with hroot | hsup
    · rcases px.dvd_mul.mp hroot with h | h
      · exact x3 ((Nat.prime_three.dvd_iff_eq px.ne_one).mp h).symm
      · exact xp ((hp.dvd_iff_eq px.ne_one).mp h).symm
    have not_four : ¬x ∣ 4 := by
      intro h
      exact x2 ((Nat.prime_two.dvd_iff_eq px.ne_one).mp
        (px.dvd_of_dvd_pow (show x ∣ 2^2 from h))).symm
    obtain ⟨v,vm,dv⟩ := (px.prime.dvd_finsetProd_iff (fun y : ℕ => 1+y)).mp hsup
    by_cases v3 : v = 3
    · subst v
      exact not_four dv
    by_cases vp : v = p
    · subst v
      rw [psucc] at dv
      rcases px.dvd_mul.mp dv with hv | hv
      · exact not_four hv
      · exact xq ((hq.dvd_iff_eq px.ne_one).mp hv).symm
    have vE : v ∈ E := Finset.mem_filter.mpr ⟨vm,v3,vp⟩
    have upper : v ≤ x := Finset.le_max' E v vE
    have lower := Nat.le_of_dvd (by omega : 0 < 1+v) dv
    have vx : v=x := by
      have xo := Nat.odd_iff.mp (px.odd_of_ne_two x2)
      have vo := Nat.odd_iff.mp ((points v vm).1.odd_of_ne_two (points v vm).2.1)
      omega
    rw [vx] at dv
    have hu : x ∣ 1 := by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub dv (dvd_refl x)
    exact px.ne_one (Nat.dvd_one.mp hu)
  have eqS : S = {3,p} := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨contained r, fun h => h.elim (fun e => e ▸ mem3) (fun e => e ▸ memp)⟩
  have diff : 3 ≠ p := by have := hq.two_le; omega
  have num : (∏ x ∈ ({3,p} : Finset ℕ), (1+x)) = 4*(4*q) := by simp [diff,psucc]
  have den : (∏ x ∈ ({3,p} : Finset ℕ), x) = 3*p := by simp [diff]
  rw [eqS,root,num,den,← Nat.mul_assoc 4 4 q] at balance
  change 3*p*(16*q) = 2^b*q^j*(3*p) at balance
  have scale := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 3) hp.pos)
    (balance.trans (Nat.mul_comm _ _))
  have e : 2^4*q^1 = 2^b*q^j := by rw [pow_one]; change 16*q = _; exact scale
  have fact := congrArg Nat.factorization e
  simp only [Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) (pow_ne_zero _ hq.ne_zero),
    Nat.prime_two.factorization_pow, hq.factorization_pow] at fact
  refine ⟨eqS, ?_, ?_⟩
  · have f := congrArg (fun v : ℕ →₀ ℕ => v 2) fact
    simpa [Finsupp.single_apply, q2, Ne.symm q2] using f.symm
  · have f := congrArg (fun v : ℕ →₀ ℕ => v q) fact
    simpa [Finsupp.single_apply, q2, Ne.symm q2] using f.symm

/-- Exact residual balance for exponent 7. -/
theorem seven_balance_iff {q b j : ℕ} (S : Finset ℕ) (hq : q.Prime)
    (avoid : ¬q ∣ 2^7+1) (points : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (supply : 2^7+1 ∣ ∏ x ∈ S, x) :
    (2^7+1)*(∏ x ∈ S, (1+x)) = 2^b*q^j*(∏ x ∈ S, x) ↔
    q = 11 ∧ S = {3,43} ∧ b = 4 ∧ j = 1 := by
  constructor
  · intro bal
    have z := seven_forces_eleven S (by decide : Odd 7) hq avoid
      (fun x hx => (points x hx).1) supply bal (dvd_refl _)
    subst q
    exact ⟨rfl, exact_two_roots S (by norm_num : Nat.Prime 43) hq (by decide)
      (by decide) (by decide) points supply bal⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num

/-- Exact residual balance for exponent 13. -/
theorem thirteen_balance_iff {q b j : ℕ} (S : Finset ℕ) (hq : q.Prime)
    (avoid : ¬q ∣ 2^13+1) (points : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (supply : 2^13+1 ∣ ∏ x ∈ S, x) :
    (2^13+1)*(∏ x ∈ S, (1+x)) = 2^b*q^j*(∏ x ∈ S, x) ↔
    q = 683 ∧ S = {3,2731} ∧ b = 4 ∧ j = 1 := by
  constructor
  · intro bal
    have z := thirteen_forces_683 S (by decide : Odd 13) hq avoid
      (fun x hx => (points x hx).1) supply bal (dvd_refl _)
    subst q
    exact ⟨rfl, exact_two_roots S (by norm_num : Nat.Prime 2731) hq (by decide)
      (by decide) (by decide) points supply bal⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num

end ResidualOddChains6070
