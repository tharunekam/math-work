module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic

/-! Uncompiled support draft: a generic exact divisor-count bridge.
The concrete Fermat/order factor-chain construction is in README.md. -/
@[expose] public section
namespace W13FermatOffsets

def CoprimeChain : List ℕ → Prop
  | [] => True
  | x :: xs => 1 < x ∧ x.Coprime xs.prod ∧ CoprimeChain xs

theorem two_le_card {x : ℕ} (hx : 1 < x) : 2 ≤ x.divisors.card := by
  have hn : x ≠ 0 := by omega
  have hs : ({1,x} : Finset ℕ) ⊆ x.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, hn⟩
  have hc := Finset.card_le_card hs
  have he : (1 : ℕ) ≠ x := by omega
  simpa [he] using hc

theorem chain_card_lower (xs : List ℕ) (h : CoprimeChain xs) :
    2^xs.length ≤ xs.prod.divisors.card := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    change 1 < x ∧ x.Coprime xs.prod ∧ CoprimeChain xs at h
    obtain ⟨hx,hcop,ht⟩ := h
    change 2^(xs.length+1) ≤ (x*xs.prod).divisors.card
    rw [hcop.card_divisors_mul, pow_succ]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul (ih ht) (two_le_card hx)

theorem card_mono_dvd {x y : ℕ} (hy : y ≠ 0) (hxy : x ∣ y) :
    x.divisors.card ≤ y.divisors.card := by
  apply Finset.card_le_card
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hxy,hy⟩

theorem weighted_chain_lower (xs : List ℕ) {m b : ℕ}
    (h : CoprimeChain xs) (hm : m ≠ 0) (hd : xs.prod ∣ m)
    (hc : ((2:ℕ)^b).Coprime m) :
    (b+1)*2^xs.length ≤ ((2:ℕ)^b*m).divisors.card := by
  have hl := (chain_card_lower xs h).trans (card_mono_dvd hm hd)
  rw [hc.card_divisors_mul, Nat.divisors_prime_pow Nat.prime_two]
  simp only [Finset.card_map, Finset.card_range]
  exact Nat.mul_le_mul_left _ hl

theorem prime_attainment_card {a p : ℕ} (hp : p.Prime)
    (hc : ((2:ℕ)^a).Coprime p) :
    ((2:ℕ)^a*p).divisors.card = 2*(a+1) := by
  rw [hc.card_divisors_mul, Nat.divisors_prime_pow Nat.prime_two,
    hp.divisors, Finset.card_pair (Ne.symm hp.ne_one)]
  simp [Nat.mul_comm]

theorem reject_by_weighted_chain (xs : List ℕ) {n j b m : ℕ}
    (h : CoprimeChain xs) (hm : m ≠ 0) (hd : xs.prod ∣ m)
    (hc : ((2:ℕ)^b).Coprime m) (he : n-j = (2:ℕ)^b*m)
    (hj : 0 < j) (hjn : j < n)
    (hmargin : j+2 < (b+1)*2^xs.length)
    (pass : ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2) :
    False := by
  have hl := weighted_chain_lower xs h hm hd hc
  rw [← he] at hl
  have hu := pass j hj hjn
  omega

theorem no_strict_by_weighted_chain (xs : List ℕ) {r A b m : ℕ}
    (h : CoprimeChain xs) (hm : m ≠ 0) (hd : xs.prod ∣ m)
    (hc : ((2:ℕ)^b).Coprime m) (he : r-A = (2:ℕ)^b*m)
    (hA : 0 < A) (hAr : A < r)
    (hmargin : r.divisors.card+A ≤ (b+1)*2^xs.length)
    (strict : ∀ k : ℕ, k < r → k+k.divisors.card < r+r.divisors.card) :
    False := by
  have hl := weighted_chain_lower xs h hm hd hc
  rw [← he] at hl
  have hu := strict (r-A) (by omega)
  omega

#print axioms two_le_card
#print axioms chain_card_lower
#print axioms card_mono_dvd
#print axioms weighted_chain_lower
#print axioms prime_attainment_card
#print axioms reject_by_weighted_chain
#print axioms no_strict_by_weighted_chain
end W13FermatOffsets
