import ResidualOddTableCases6070
import ResidualOddExactSupports6070

/-!
All divisors at most 127 of an admissible odd residual exponent, and the
complete residual balances for odd exponents in the registered range [5,127].
The final `registered_odd_cases_through_127` uses the verbatim inner
registered conditions and spells out every possible valuation, prime and support.
-/

namespace ResidualOddChains6070


/-- Exact residual balance for exponent 19. -/
theorem nineteen_balance_iff {q b j : ℕ} (S : Finset ℕ) (hq : q.Prime)
    (avoid : ¬q ∣ 2^19+1) (points : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (supply : 2^19+1 ∣ ∏ x ∈ S, x) :
    (2^19+1)*(∏ x ∈ S, (1+x)) = 2^b*q^j*(∏ x ∈ S, x) ↔
    q = 43691 ∧ S = {3,174763} ∧ b = 4 ∧ j = 1 := by
  constructor
  · intro bal
    have z := index_19_forces S (by decide : Odd 19) hq avoid
      (fun x hx => (points x hx).1) supply bal (dvd_refl _)
    subst q
    exact ⟨rfl, exact_two_roots S (by norm_num : Nat.Prime 174763) hq (by decide)
      (by decide) (by decide) points supply bal⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num

theorem divisors_through_127 {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) {d : ℕ} (hd : d ∣ a) (bound : d ≤ 127) :
    d = 1 ∨ d = 7 ∨ d = 13 ∨ d = 19 ∨ d = 37 ∨ d = 103 := by
  have residues := ResidualOddExponentSieve6070.divisor_one_mod_six S ha hq avoid pr supply bal
  have rem := residues d hd
  have not_five : ¬5 ∣ a := fun h => (by decide : 5 % 6 ≠ 1) (residues 5 h)
  have not_eleven : ¬11 ∣ a := fun h => (by decide : 11 % 6 ≠ 1) (residues 11 h)
  have fived : ¬5 ∣ d := fun h => not_five (h.trans hd)
  have elevend : ¬11 ∣ d := fun h => not_eleven (h.trans hd)
  have n31 : d ≠ 31 := by rintro rfl; exact thirty_one_excluded S ha hq avoid pr supply bal hd
  have n43 : d ≠ 43 := by rintro rfl; exact index_43_excluded S ha hq avoid pr supply bal hd
  have n49 : d ≠ 49 := by rintro rfl; exact forty_nine_excluded S ha hq avoid pr supply bal hd
  have n61 : d ≠ 61 := by rintro rfl; exact index_61_excluded S ha hq avoid pr supply bal hd
  have n67 : d ≠ 67 := by rintro rfl; exact sixty_seven_excluded S ha hq avoid pr supply bal hd
  have n73 : d ≠ 73 := by rintro rfl; exact index_73_excluded S ha hq avoid pr supply bal hd
  have n79 : d ≠ 79 := by rintro rfl; exact index_79_excluded S ha hq avoid pr supply bal hd
  have n91 : d ≠ 91 := by rintro rfl; exact ninety_one_excluded S ha hq avoid pr supply bal hd
  have n97 : d ≠ 97 := by rintro rfl; exact index_97_excluded S ha hq avoid pr supply bal hd
  have n109 : d ≠ 109 := by rintro rfl; exact index_109_excluded S ha hq avoid pr supply bal hd
  have n127 : d ≠ 127 := by rintro rfl; exact index_127_excluded S ha hq avoid pr supply bal hd
  let keep (v : Nat) : Bool := (v%6 == 1) && (v%5 != 0) && (v%11 != 0) &&
    (v != 31) && (v != 43) && (v != 49) && (v != 61) && (v != 67) && (v != 73) && (v != 79) && (v != 91) && (v != 97) && (v != 109) && (v != 127)
  have table : (List.range 128).filter keep = [1, 7, 13, 19, 37, 103] := by decide +kernel
  have f5 : d%5 ≠ 0 := fun h => fived (Nat.dvd_of_mod_eq_zero h)
  have f11 : d%11 ≠ 0 := fun h => elevend (Nat.dvd_of_mod_eq_zero h)
  have ok : keep d = true := by simp [keep, rem, f5, f11, n31, n43, n49, n61, n67, n73, n79, n91, n97, n109, n127]
  have mem := List.mem_filter.mpr (show d ∈ List.range 128 ∧ keep d = true from ⟨List.mem_range.mpr (by omega), ok⟩)
  rw [table] at mem
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using mem

private theorem prime_product_squarefree (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  -- The prime-support induction also appears in @lettucrisp's R4 reduction.
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have px := pr x (Finset.mem_insert_self x s)
    have ps : ∀ p ∈ s, Nat.Prime p := fun p hp => pr p (Finset.mem_insert_of_mem hp)
    have cop : x.Coprime (∏ p ∈ s, p) :=
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        px.coprime_iff_not_dvd.mpr fun h => hx (((ps p hp).dvd_iff_eq px.ne_one).mp h ▸ hp)
    exact (Nat.squarefree_mul cop).mpr ⟨px.squarefree, ih ps⟩

private theorem prime_two_mod_three {n : ℕ} (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_refl _, h⟩
  | mul x y ihx ihy =>
    by_cases hx : x % 3 = 2
    · obtain ⟨p, hp, hd, hm⟩ := ihx hx
      exact ⟨p, hp, dvd_mul_of_dvd_left hd y, hm⟩
    have hy : y % 3 = 2 := by
      by_contra hn
      rw [Nat.mul_mod] at h
      rcases (show x % 3 = 0 ∨ x % 3 = 1 by omega) with h₁ | h₁ <;>
        rcases (show y % 3 = 0 ∨ y % 3 = 1 by omega) with h₂ | h₂ <;>
        simp [h₁, h₂] at h
    obtain ⟨p, hp, hd, hm⟩ := ihy hy
    exact ⟨p, hp, dvd_mul_of_dvd_right hd x, hm⟩

/-- Any repeated odd prime on the left of the residual balance is the distinguished prime. -/
theorem repeated_forces {a q j b r : ℕ} (S : Finset ℕ) (hq : q.Prime) (hr : r.Prime)
    (r2 : r ≠ 2) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    (repeated : r*r ∣ (2^a+1)*(∏ p ∈ S, (1+p))) : q = r := by
  by_contra diff
  have c₂ : r.Coprime 2 := hr.coprime_iff_not_dvd.mpr fun h =>
    r2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp h).symm
  have cq : r.Coprime q := hr.coprime_iff_not_dvd.mpr fun h =>
    diff ((hq.dvd_iff_eq hr.ne_one).mp h)
  have cop : (r*r).Coprime (2^b*q^j) := by
    simpa only [pow_two] using ((c₂.pow_left 2).pow_right b).mul_right ((cq.pow_left 2).pow_right j)
  rw [bal] at repeated
  have unit := (prime_product_squarefree S pr) r (cop.dvd_of_dvd_mul_left repeated)
  exact hr.ne_one (Nat.isUnit_iff.mp unit)

/-- A common odd prime divisor of successors of distinct supported primes forces q. -/
theorem two_successors_force {a q j b r u v : ℕ} (S : Finset ℕ) (hq : q.Prime)
    (hr : r.Prime) (r2 : r ≠ 2) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    (um : u ∈ S) (vm : v ∈ S) (distinct : u ≠ v) (du : r ∣ 1+u) (dv : r ∣ 1+v) : q = r := by
  have sub : ({u,v} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact um
    · exact vm
  have div := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x) sub
  simp [distinct] at div
  exact repeated_forces S hq hr r2 pr bal (dvd_mul_of_dvd_right ((Nat.mul_dvd_mul du dv).trans div) _)

theorem index_37_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬37 ∣ a := by
  intro hd
  have qeq := index_37_forces S ha hq avoid pr supply bal hd
  have u : 1777 ∈ S := seed_mem S ha hd pr supply (by norm_num : Nat.Prime 1777) (by decide)
  have v : 25781083 ∈ S := seed_mem S ha hd pr supply (by norm_num : Nat.Prime 25781083) (by decide)
  have eq' := two_successors_force S hq (by norm_num : Nat.Prime 7) (by decide) pr bal u v (by decide) (by decide) (by decide)
  omega

theorem index_103_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬103 ∣ a := by
  intro hd
  obtain ⟨p,hp,dp,rem⟩ := prime_two_mod_three (n := 415141630193) (by decide)
  have root : 415141630193 ∣ 2^103+1 := by decide
  have mem := seed_mem S ha hd pr supply hp (dp.trans root)
  exact support_residue S ha hq avoid pr bal mem rem

theorem sharp_divisors_through_127 {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬ q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    {d : ℕ} (hd : d ∣ a) (bound : d ≤ 127) : d = 1 ∨ d = 7 ∨ d = 13 ∨ d = 19 := by
  have table := divisors_through_127 S ha hq avoid pr supply bal hd bound
  have x : d ≠ 37 := by rintro rfl; exact index_37_excluded S ha hq avoid pr supply bal hd
  have y : d ≠ 103 := by rintro rfl; exact index_103_excluded S ha hq avoid pr supply bal hd
  rcases table with h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact (x h).elim
  · exact (y h).elim

theorem classify_odd_through_127 {a q b j : ℕ} (S : Finset ℕ) (ha : Odd a)
    (lower : 5 ≤ a) (upper : a ≤ 127) (hq : q.Prime) (avoid : ¬ q ∣ 2^a+1)
    (points : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q) (supply : 2^a+1 ∣ ∏ x ∈ S, x) :
    (2^a+1)*(∏ x ∈ S, (1+x)) = 2^b*q^j*(∏ x ∈ S, x) ↔
    b = 4 ∧ j = 1 ∧ ((a = 7 ∧ q = 11 ∧ S = {3,43}) ∨
      (a = 13 ∧ q = 683 ∧ S = {3,2731}) ∨ (a = 19 ∧ q = 43691 ∧ S = {3,174763})) := by
  constructor
  · intro bal
    have list := sharp_divisors_through_127 S ha hq avoid (fun p hp => (points p hp).1)
      supply bal (dvd_refl a) upper
    rcases list with one | rfl | rfl | rfl
    · omega
    · obtain ⟨qd,st,eb,ej⟩ := (seven_balance_iff S hq avoid points supply).mp bal
      exact ⟨eb,ej,Or.inl ⟨rfl,qd,st⟩⟩
    · obtain ⟨qd,st,eb,ej⟩ := (thirteen_balance_iff S hq avoid points supply).mp bal
      exact ⟨eb,ej,Or.inr (Or.inl ⟨rfl,qd,st⟩)⟩
    · obtain ⟨qd,st,eb,ej⟩ := (nineteen_balance_iff S hq avoid points supply).mp bal
      exact ⟨eb,ej,Or.inr (Or.inr ⟨rfl,qd,st⟩)⟩
  · rintro ⟨rfl,rfl,h⟩
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num

/-- Unconditional classification of the four input conditions and the stripped balance,
with only the odd exponent range as a premise. -/
theorem feasible_odd_through_127 {a q b j : ℕ} (S : Finset ℕ) (ha : Odd a)
    (lower : 5 ≤ a) (upper : a ≤ 127) :
    (q.Prime ∧ ¬q ∣ 2^a+1 ∧ (∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q) ∧
      (2^a+1 ∣ ∏ x ∈ S, x) ∧ (2^a+1)*(∏ x ∈ S, (1+x)) = 2^b*q^j*(∏ x ∈ S, x)) ↔
    b = 4 ∧ j = 1 ∧ ((a = 7 ∧ q = 11 ∧ S = {3,43}) ∨
      (a = 13 ∧ q = 683 ∧ S = {3,2731}) ∨ (a = 19 ∧ q = 43691 ∧ S = {3,174763})) := by
  constructor
  · rintro ⟨hq,avoid,points,supply,bal⟩
    exact (classify_odd_through_127 S ha lower upper hq avoid points supply).mp bal
  · rintro ⟨rfl,rfl,h⟩
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num

/-- Specialization to the verbatim inner hypotheses of the registered R4.H1 branch.
The valuations, distinguished prime, and the complete residual support are explicit. -/
theorem registered_odd_cases_through_127 {a q k₀ j : ℕ} (T S : Finset ℕ)
    (hq : q.Prime) (ha : Odd a) (upper : a ≤ 127)
    (eligible : 5 ≤ a ∧ k₀ ≤ a ∧ ¬q ∣ 2^a+1 ∧ Squarefree (2^a+1) ∧
      (∀ r ∈ T, ¬ r ∣ 2^a+1))
    (admissible : 1 ≤ S.card ∧ S.card ≤ a+1-k₀ ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
      (2^a+1 ∣ ∏ p ∈ S, p) ∧ (q^j ∣ ∏ p ∈ S, (1+p)) ∧
      (2^a+1)*(∏ p ∈ S, (1+p)) = 2^(a+1-k₀)*q^j*(∏ p ∈ S, p)) :
    (a=7 ∧ q=11 ∧ a+1-k₀=4 ∧ k₀=4 ∧ j=1 ∧ S={3,43}) ∨
    (a=13 ∧ q=683 ∧ a+1-k₀=4 ∧ k₀=10 ∧ j=1 ∧ S={3,2731}) ∨
    (a=19 ∧ q=43691 ∧ a+1-k₀=4 ∧ k₀=16 ∧ j=1 ∧ S={3,174763}) := by
  obtain ⟨low,cap,avoid,_,_⟩ := eligible
  obtain ⟨_,_,points,supply,_,bal⟩ := admissible
  have pr : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q :=
    fun x h => ⟨(points x h).1,(points x h).2.1,(points x h).2.2.1⟩
  obtain ⟨bval,jval,alts⟩ := (classify_odd_through_127 S ha low upper hq avoid pr supply).mp bal
  rcases alts with ⟨rfl,qval,sval⟩ | ⟨rfl,qval,sval⟩ | ⟨rfl,qval,sval⟩
  · exact Or.inl ⟨rfl,qval,bval,by omega,jval,sval⟩
  · exact Or.inr (Or.inl ⟨rfl,qval,bval,by omega,jval,sval⟩)
  · exact Or.inr (Or.inr ⟨rfl,qval,bval,by omega,jval,sval⟩)

end ResidualOddChains6070
