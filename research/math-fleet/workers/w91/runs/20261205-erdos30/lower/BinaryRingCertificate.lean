import FiniteRingCertificate

/-! Binary powering and supplied prime factors for finite-ring certificates. -/

namespace W91.BinaryRingCertificate

/-- Least significant bit first. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: bs => let n := value bs; if b then n+n+1 else n+n

def power {R : Type*} [Monoid R] (x : R) : List Bool → R
  | [] => 1
  | b :: bs => let y := power x bs; if b then y*y*x else y*y

theorem power_eq_pow {R : Type*} [Monoid R] (x : R) (bs : List Bool) :
    power x bs = x ^ value bs := by
  induction bs with
  | nil => simp [power, value]
  | cons b bs ih =>
    cases b with
    | false => simp [power, value, ih, pow_add]
    | true => simp [power, value, ih, pow_add]

private theorem prime_mem_of_dvd_prod {p : ℕ} (hp : p.Prime) (fs : List ℕ)
    (hpr : ∀ f ∈ fs, Nat.Prime f) (hd : p ∣ fs.prod) : p ∈ fs := by
  induction fs with
  | nil =>
    have h : p = 1 := Nat.dvd_one.mp (by simpa only [List.prod_nil] using hd)
    exact (hp.ne_one h).elim
  | cons f fs ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hpr f (by simp))).mp h with h1 | he
      · exact (hp.ne_one h1).elim
      · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem _ (ih (fun v hv => hpr v (List.mem_cons_of_mem _ hv)) h)

/-- The factor list carries multiplicities so its product certifies completeness.
A checker may verify each supplied prime and its binary power separately. -/
theorem checks_of_binary_factorization {R : Type*} [Monoid R] (x : R)
    (top : List Bool) (tests : List (ℕ × List Bool))
    (hprod : (tests.map Prod.fst).prod = value top)
    (hpr : ∀ v ∈ tests, Nat.Prime v.1)
    (hmain : power x top = 1)
    (htests : ∀ v ∈ tests, value v.2 = value top / v.1 ∧ power x v.2 ≠ 1) :
    W91.FiniteRingCertificate.checks x (value top) := by
  refine ⟨(power_eq_pow x top).symm.trans hmain, ?_⟩
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  have hpr' : ∀ p ∈ tests.map Prod.fst, Nat.Prime p := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact hpr v hv
  have hd : p ∣ (tests.map Prod.fst).prod := hprod.symm ▸ hdvd
  obtain ⟨v,hv,he⟩ := List.mem_map.mp (prime_mem_of_dvd_prod hprime _ hpr' hd)
  obtain ⟨hdiv,hpow⟩ := htests v hv
  rw [power_eq_pow, hdiv, he] at hpow
  exact hpow

end W91.BinaryRingCertificate
