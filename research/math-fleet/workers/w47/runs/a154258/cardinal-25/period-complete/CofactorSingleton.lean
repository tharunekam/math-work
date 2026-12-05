module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

namespace A154258.CofactorSingleton

/-- No nontrivial divisor of the cofactor can identify two sampled shifts. -/
theorem residue_injective {X : Finset ℕ} {R p : ℕ}
    (hgap : ∀ a ∈ X, ∀ b ∈ X, a < b → (R.gcd (b-a)) = 1)
    (hp : 1 < p) (hd : p ∣ R) {a b : ℕ} (ha : a ∈ X) (hb : b ∈ X)
    (heq : a ≡ b [MOD p]) : a = b := by
  have strict : ∀ x ∈ X, ∀ y ∈ X, x < y → x ≡ y [MOD p] → False := by
    intro x hx y hy hxy h
    have hdiv : p ∣ R.gcd (y-x) := Nat.dvd_gcd hd h.dvd'
    rw [hgap x hx y hy hxy] at hdiv
    exact hp.ne' (Nat.dvd_one.mp hdiv)
  rcases lt_trichotomy a b with h | h | h
  · exact (strict a ha b hb h heq).elim
  · exact h
  · exact (strict b hb a ha h heq.symm).elim

/-- Each congruence class of a nontrivial cofactor divisor hits at most one shift. -/
theorem residue_card_le_one {X : Finset ℕ} {R p : ℕ}
    (hgap : ∀ a ∈ X, ∀ b ∈ X, a < b → (R.gcd (b-a)) = 1)
    (hp : 1 < p) (hd : p ∣ R) (r : ℕ) :
    (X.filter fun a => a ≡ r [MOD p]).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
  exact residue_injective hgap hp hd ha hb (ha'.trans hb'.symm)

/-- A distinct forbidden residue may be prescribed at every prime of the cofactor. -/
theorem covered_card_le {X : Finset ℕ} {R : ℕ}
    (hgap : ∀ a ∈ X, ∀ b ∈ X, a < b → (R.gcd (b-a)) = 1)
    (r : ℕ → ℕ) :
    (R.primeFactors.biUnion fun p => X.filter fun a => a ≡ r p [MOD p]).card ≤
      R.primeFactors.card := by
  simpa using Finset.card_biUnion_le_card_mul R.primeFactors
    (fun p => X.filter fun a => a ≡ r p [MOD p]) 1
    (fun p hp => residue_card_le_one hgap (Nat.prime_of_mem_primeFactors hp).one_lt
      (Nat.dvd_of_mem_primeFactors hp) (r p))

/-- An integer power inequality bounds the number of residual prime divisors. -/
theorem prime_count_le {R B h : ℕ} (hR : 0 < R) (hB : 0 < B)
    (hmin : ∀ p ∈ R.primeFactors, B ≤ p) (hmax : R < B^(h+1)) :
    R.primeFactors.card ≤ h := by
  have hprod := Finset.pow_card_le_prod R.primeFactors id B hmin
  have hbound : B^R.primeFactors.card ≤ R :=
    le_trans hprod (Nat.le_of_dvd hR (Nat.prod_primeFactors_dvd R))
  by_contra! hc
  exact (not_lt_of_ge ((Nat.pow_le_pow_right hB hc).trans hbound)) hmax

/-- Distinct prime divisors of several cofactor components consume at most
the sum of the individual budgets, even if the components share primes. -/
theorem component_count_le (parts : List (ℕ × ℕ)) :
    (∀ v ∈ parts, v.1.primeFactors.card ≤ v.2) →
    (parts.map Prod.fst).prod.primeFactors.card ≤ (parts.map Prod.snd).sum := by
  induction parts with
  | nil => simp
  | cons v tail ih =>
    intro h
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    by_cases hz : v.1 = 0
    · simp [hz]
    by_cases ht : (tail.map Prod.fst).prod = 0
    · simp [ht]
    rw [Nat.primeFactors_mul hz ht]
    exact (Finset.card_union_le _ _).trans <| Nat.add_le_add (h v (by simp))
      (ih fun w hw => h w (List.mem_cons_of_mem v hw))

/-- If more sampled shifts survive the explicit primes than the cofactor can
cover, at least one of those shifts escapes every remaining forbidden residue. -/
theorem exists_escape_of_card {X holes : Finset ℕ} {R h : ℕ}
    (hgap : ∀ a ∈ X, ∀ b ∈ X, a < b → (R.gcd (b-a)) = 1)
    (hcap : R.primeFactors.card ≤ h) (hsub : holes ⊆ X) (large : h < holes.card)
    (r : ℕ → ℕ) :
    ∃ a ∈ holes, ∀ p ∈ R.primeFactors, ¬ a ≡ r p [MOD p] := by
  have hc := (covered_card_le hgap r).trans hcap
  obtain ⟨a,ha,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card (hc.trans_lt large)
  refine ⟨a,ha,?_⟩
  intro p hp hea
  exact hout (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hsub ha,hea⟩⟩)

/-- The one-component version takes an integer power bound directly. -/
theorem exists_escape {X holes : Finset ℕ} {R B h : ℕ}
    (hgap : ∀ a ∈ X, ∀ b ∈ X, a < b → (R.gcd (b-a)) = 1)
    (hR : 0 < R) (hB : 0 < B) (hmin : ∀ p ∈ R.primeFactors, B ≤ p)
    (hmax : R < B^(h+1)) (hsub : holes ⊆ X) (large : h < holes.card)
    (r : ℕ → ℕ) :
    ∃ a ∈ holes, ∀ p ∈ R.primeFactors, ¬ a ≡ r p [MOD p] :=
  exists_escape_of_card hgap (prime_count_le hR hB hmin hmax) hsub large r

end A154258.CofactorSingleton

#print axioms A154258.CofactorSingleton.residue_injective
#print axioms A154258.CofactorSingleton.residue_card_le_one
#print axioms A154258.CofactorSingleton.covered_card_le
#print axioms A154258.CofactorSingleton.prime_count_le
#print axioms A154258.CofactorSingleton.component_count_le
#print axioms A154258.CofactorSingleton.exists_escape_of_card
#print axioms A154258.CofactorSingleton.exists_escape
