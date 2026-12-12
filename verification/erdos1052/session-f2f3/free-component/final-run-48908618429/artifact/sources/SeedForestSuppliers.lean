import Mathlib

/-! Multiplicity one in a product assigns a prime to a unique factor. -/

namespace SeedForestSuppliers

open scoped BigOperators

variable {ι : Type*} {I : Finset ι} {f : ι → ℕ}

/-- Multiplicities add over a finite family of positive factors. -/
theorem product_exponent (pos : ∀ i ∈ I, 0 < f i) (q : ℕ) :
    (∏ i ∈ I, f i).factorization q = ∑ i ∈ I, (f i).factorization q := by
  rw [Nat.factorization_prod (fun i hi => (pos i hi).ne'), Finset.sum_apply']

theorem product_exponent_one_iff (pos : ∀ i ∈ I, 0 < f i) (q : ℕ) :
    (∏ i ∈ I, f i).factorization q = 1 ↔ (∑ i ∈ I, (f i).factorization q) = 1 := by
  rw [product_exponent pos]

/-- The supplier has exponent one. Divisibility detects exactly this slot, and all
other slots have exponent zero. Slots are indexed, so equal numerical values in
different slots are still counted separately. -/
theorem one_supplier {q : ℕ} (prime : q.Prime) (pos : ∀ i ∈ I, 0 < f i)
    (once : (∏ i ∈ I, f i).factorization q = 1) :
    ∃ i ∈ I, (f i).factorization q = 1 ∧
      (∀ j ∈ I, q ∣ f j ↔ j = i) ∧
      ∀ j ∈ I, j ≠ i → (f j).factorization q = 0 := by
  classical
  let v (i : ι) := (f i).factorization q
  have total : ∑ i ∈ I, v i = 1 := (product_exponent_one_iff pos q).mp once
  have some_pos : ∃ i ∈ I, v i ≠ 0 := by
    by_contra h
    have hz : ∀ i ∈ I, v i = 0 := by
      intro i hi
      by_contra hn
      exact h ⟨i, hi, hn⟩
    have hz' : ∑ i ∈ I, v i = 0 := Finset.sum_eq_zero hz
    omega
  obtain ⟨i, hi, hn⟩ := some_pos
  have split : (∑ j ∈ I.erase i, v j) + v i = 1 := (Finset.sum_erase_add I v hi).trans total
  have first : v i = 1 := by omega
  have others (j : ι) (hj : j ∈ I) (hne : j ≠ i) : v j = 0 := by
    have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨hne, hj⟩
    have hle : v j ≤ ∑ k ∈ I.erase i, v k :=
      Finset.single_le_sum (fun k _ => Nat.zero_le (v k)) hj'
    omega
  refine ⟨i, hi, first, ?_, others⟩
  intro j hj
  constructor
  · intro hd
    by_contra hne
    have hpos : 0 < v j := prime.factorization_pos_of_dvd (pos j hj).ne' hd
    have hz := others j hj hne
    omega
  · intro hji
    subst j
    exact (prime.dvd_iff_one_le_factorization (pos i hi).ne').mpr first.ge

/-- The two seed slots remain distinct even if their numerical values coincide. -/
def slots (P : Finset ℕ) : Finset (Bool ⊕ ℕ) :=
  insert (Sum.inl false) (insert (Sum.inl true) (P.image Sum.inr))

def value (U V : ℕ) : Bool ⊕ ℕ → ℕ
  | .inl false => U
  | .inl true => V
  | .inr p => p + 1

private theorem slots_product (P : Finset ℕ) (U V : ℕ) :
    (∏ s ∈ slots P, value U V s) = U * V * ∏ p ∈ P, (p + 1) := by
  classical
  have h₁ : (Sum.inl false : Bool ⊕ ℕ) ∉ insert (Sum.inl true) (P.image Sum.inr) := by
    simp [Finset.mem_image]
  have h₂ : (Sum.inl true : Bool ⊕ ℕ) ∉ P.image Sum.inr := by
    simp [Finset.mem_image]
  have inj : Set.InjOn (Sum.inr : ℕ → Bool ⊕ ℕ) (P : Set ℕ) :=
    fun _ _ _ _ h => Sum.inr.inj h
  rw [slots, Finset.prod_insert h₁, Finset.prod_insert h₂, Finset.prod_image inj]
  simp [value, mul_assoc]

/-- A prime from a finite set of different primes has multiplicity one in their product. -/
theorem simple_product {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p)
    {q : ℕ} (hq : q ∈ P) : (∏ p ∈ P, p).factorization q = 1 := by
  classical
  rw [product_exponent (I := P) (f := fun p : ℕ => p) (fun p hp => (primes p hp).pos) q]
  change (∑ p ∈ P, p.factorization q) = 1
  calc
    (∑ p ∈ P, p.factorization q) = q.factorization q :=
      Finset.sum_eq_single (f := fun p : ℕ => p.factorization q) q (by
        intro p hp hne
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        exact hne ((Nat.prime_dvd_prime_iff_eq (primes q hq) (primes p hp)).mp hd).symm)
        (fun hn => (hn hq).elim)
    _ = 1 := (primes q hq).factorization_self

/-- A balance with two explicit seeds and a cofactor avoiding the simple prime
produces its unique supplier. -/
theorem balance_supplier {P : Finset ℕ} {q U V D : ℕ}
    (primes : ∀ p ∈ P, Nat.Prime p) (hq : q ∈ P)
    (uPos : 0 < U) (vPos : 0 < V) (dPos : 0 < D) (avoids : ¬ q ∣ D)
    (balance : U * V * (∏ p ∈ P, (p + 1)) = D * ∏ p ∈ P, p) :
    ∃ i ∈ slots P, (value U V i).factorization q = 1 ∧
      (∀ j ∈ slots P, q ∣ value U V j ↔ j = i) ∧
      ∀ j ∈ slots P, j ≠ i → (value U V j).factorization q = 0 := by
  have nz : (∏ p ∈ P, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (primes p hp).ne_zero
  apply one_supplier (primes q hq)
  · intro i _
    cases i with
    | inl b => cases b <;> assumption
    | inr p => exact Nat.succ_pos p
  · rw [slots_product, balance, Nat.factorization_mul dPos.ne' nz, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd avoids, zero_add]
    exact simple_product primes hq

/-- Two odd primes with `q ∣ p+1` satisfy the strict increase required by the forest. -/
theorem edge_increases {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (p2 : p ≠ 2) (q2 : q ≠ 2) (hd : q ∣ p + 1) : q < p := by
  have hle : q ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hd
  obtain ⟨x, hx⟩ := pp.odd_of_ne_two p2
  obtain ⟨y, hy⟩ := qp.odd_of_ne_two q2
  have hne : q ≠ p := by
    intro h
    have plus : q ∣ q + 1 := by simpa only [← h] using hd
    have h1 := Nat.dvd_sub plus (dvd_refl q)
    rw [show q + 1 - q = 1 by omega] at h1
    have hsmall := Nat.le_of_dvd Nat.one_pos h1
    have hbig := qp.two_le
    omega
  omega

/-- The complete supplier specification for one simple prime and one indexed slot. -/
def Supplies (P : Finset ℕ) (U V q : ℕ) (i : Bool ⊕ ℕ) : Prop :=
  i ∈ slots P ∧ (value U V i).factorization q = 1 ∧
    (∀ j ∈ slots P, q ∣ value U V j ↔ j = i) ∧
    ∀ j ∈ slots P, j ≠ i → (value U V j).factorization q = 0

/-- Starting with the original integer balance, divide out the single factor two
from the second seed and produce a supplier map for all simple primes. The
second conclusion is precisely the step hypothesis for the forest coloring. -/
theorem suppliers_of_unitary_balance (P : Finset ℕ) (a e : ℕ)
    (primes : ∀ p ∈ P, Nat.Prime p) (awayTwo : ∀ p ∈ P, p ≠ 2)
    (away53 : ∀ p ∈ P, p ≠ 53)
    (balance : (2 ^ a + 1) * (53 ^ e + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p) :
    ∃ supplier : ℕ → Bool ⊕ ℕ,
      (∀ q ∈ P, Supplies P (2 ^ a + 1) ((53 ^ e + 1) / 2) q (supplier q)) ∧
      ∀ q ∈ P, ∀ p, supplier q = Sum.inr p → p ∈ P ∧ q < p := by
  classical
  have oddPow : Odd (53 ^ e : ℕ) := (show Odd (53 : ℕ) from ⟨26, by decide⟩).pow
  obtain ⟨k, hk⟩ := oddPow
  have twice : 2 * ((53 ^ e + 1) / 2) = (53 ^ e + 1 : ℕ) := by omega
  have vPos : 0 < (53 ^ e + 1 : ℕ) / 2 := by omega
  have doubleBalance : 2 * ((2 ^ a + 1) * ((53 ^ e + 1) / 2) * (∏ p ∈ P, (p + 1))) =
      2 * ((2 ^ a * 53 ^ e) * ∏ p ∈ P, p) := by
    calc
      _ = (2 ^ a + 1) * (2 * ((53 ^ e + 1) / 2)) * ∏ p ∈ P, (p + 1) := by ring
      _ = (2 ^ a + 1) * (53 ^ e + 1) * ∏ p ∈ P, (p + 1) := by rw [twice]
      _ = 2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p := balance
      _ = _ := by rw [pow_succ]; ring
  have reduced : (2 ^ a + 1) * ((53 ^ e + 1) / 2) * (∏ p ∈ P, (p + 1)) =
      (2 ^ a * 53 ^ e) * ∏ p ∈ P, p := by omega
  have each (q : ℕ) (hq : q ∈ P) :
      ∃ i, Supplies P (2 ^ a + 1) ((53 ^ e + 1) / 2) q i := by
    have qp := primes q hq
    have avoids : ¬ q ∣ 2 ^ a * 53 ^ e := by
      intro hd
      rcases qp.dvd_mul.mp hd with h | h
      · exact awayTwo q hq ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
          (qp.dvd_of_dvd_pow h))
      · exact away53 q hq ((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 53)).mp
          (qp.dvd_of_dvd_pow h))
    exact balance_supplier primes hq (by positivity) vPos (by positivity) avoids reduced
  let supplier (q : ℕ) : Bool ⊕ ℕ :=
    if h : q ∈ P then Classical.choose (each q h) else Sum.inl false
  have spec (q : ℕ) (hq : q ∈ P) :
      Supplies P (2 ^ a + 1) ((53 ^ e + 1) / 2) q (supplier q) := by
    simpa only [supplier, dif_pos hq] using Classical.choose_spec (each q hq)
  refine ⟨supplier, spec, ?_⟩
  intro q hq p he
  have hs := spec q hq
  have hmem := hs.1
  rw [he] at hmem
  have hp : p ∈ P := by simpa [slots, Finset.mem_image] using hmem
  have hd : q ∣ p + 1 := (hs.2.2.1 (Sum.inr p) hmem).mpr he.symm
  exact ⟨hp, edge_increases (primes p hp) (primes q hq) (awayTwo p hp) (awayTwo q hq) hd⟩

end SeedForestSuppliers
