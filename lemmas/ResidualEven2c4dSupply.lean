import ResidualOddChains6070

/-!
# Prime suppliers in the stripped Euler balance

Only the prime support, binary component and inner identity from the R4.H1
reduction are used. The successor membership theorem is due to session 6070.
-/

namespace ResidualEven2c4d

/-- The part of the registered inner balance used by the obstruction. -/
structure Balance (a q b j : ℕ) (S : Finset ℕ) : Prop where
  distinguished : q.Prime
  primes : ∀ p ∈ S, Nat.Prime p
  component : 2^a + 1 ∣ ∏ p ∈ S, p
  identity : (2^a + 1) * (∏ p ∈ S, (1+p)) = 2^b * q^j * (∏ p ∈ S, p)

variable {a q b j : ℕ} {S : Finset ℕ}

theorem Balance.component_mem (B : Balance a q b j S) {p : ℕ}
    (hp : p.Prime) (hd : p ∣ 2^a+1) : p ∈ S := by
  obtain ⟨v, hv, h⟩ := (hp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp (hd.trans B.component)
  exact ((B.primes v hv).dvd_iff_eq hp.ne_one).mp h ▸ hv

/-- Each odd quotient of exponents preserves the smaller binary component. -/
theorem Balance.seed (B : Balance a q b j S) {p d u : ℕ}
    (ha : a = d*u) (hu : Odd u) (hp : p.Prime) (hd : p ∣ 2^d+1) : p ∈ S := by
  apply B.component_mem hp (hd.trans _)
  rw [ha, pow_mul]
  simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow (2^d) 1

theorem Balance.successor (B : Balance a q b j S) {p r : ℕ}
    (h : p ∈ S) (hr : r.Prime) (h₂ : r ≠ 2) (hq : q ≠ r) (hd : r ∣ 1+p) : r ∈ S :=
  (ResidualOddChains6070.successor_mem_or_eq S B.distinguished B.primes B.identity h hr h₂ hd).resolve_right hq

private theorem squarefree_support (U : Finset ℕ) (pr : ∀ p ∈ U, Nat.Prime p) :
    Squarefree (∏ p ∈ U, p) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have px := pr x (Finset.mem_insert_self x s)
    have ps : ∀ p ∈ s, p.Prime := fun p hp => pr p (Finset.mem_insert_of_mem hp)
    have c : x.Coprime (∏ p ∈ s, p) := Nat.coprime_prod_right_iff.mpr fun p hp =>
      px.coprime_iff_not_dvd.mpr fun hd => hx (((ps p hp).dvd_iff_eq px.ne_one).mp hd ▸ hp)
    rw [Finset.prod_insert hx]
    exact (Nat.squarefree_mul c).mpr ⟨px.squarefree, ih ps⟩

/-- Away from 2 and q, the entire left hand side is squarefree at r. -/
theorem Balance.no_square (B : Balance a q b j S) {r : ℕ}
    (hr : r.Prime) (h₂ : r ≠ 2) (hq : q ≠ r) :
    ¬r*r ∣ (2^a+1) * (∏ p ∈ S, (1+p)) := by
  have noTwo : r.Coprime 2 := hr.coprime_iff_not_dvd.mpr fun h =>
    h₂ (((Nat.prime_two.dvd_iff_eq hr.ne_one).mp h).symm)
  have noQ : r.Coprime q := hr.coprime_iff_not_dvd.mpr fun h =>
    hq ((B.distinguished.dvd_iff_eq hr.ne_one).mp h)
  have cop : (r*r).Coprime (2^b*q^j) :=
    ((noTwo.mul_left noTwo).pow_right b).mul_right ((noQ.mul_left noQ).pow_right j)
  have sf := squarefree_support S B.primes
  rw [B.identity]
  exact fun hd => hr.not_isUnit (sf r (cop.dvd_of_dvd_mul_left hd))

theorem Balance.no_successor_square (B : Balance a q b j S) {p r : ℕ}
    (h : p ∈ S) (hr : r.Prime) (h₂ : r ≠ 2) (hq : q ≠ r) (hd : r*r ∣ 1+p) : False :=
  B.no_square hr h₂ hq (dvd_mul_of_dvd_right
    (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => 1+x) h)) _)

/-- Two distinct supported successors cannot both donate the same odd prime away from q. -/
theorem Balance.unique_supplier (B : Balance a q b j S) {p t r : ℕ}
    (hp : p ∈ S) (ht : t ∈ S) (hr : r.Prime) (h₂ : r ≠ 2) (hq : q ≠ r)
    (h₁ : r ∣ 1+p) (h₃ : r ∣ 1+t) : p = t := by
  classical
  by_contra ne
  have mem : t ∈ S.erase p := Finset.mem_erase.mpr ⟨Ne.symm ne, ht⟩
  have d := h₃.trans (Finset.dvd_prod_of_mem (fun x : ℕ => 1+x) mem)
  have both := Nat.mul_dvd_mul d h₁
  rw [S.prod_erase_mul (fun x : ℕ => 1+x) hp] at both
  exact B.no_square hr h₂ hq (dvd_mul_of_dvd_right both _)

end ResidualEven2c4d
