import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OrdinaryProduct
open Finset

def known : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}

def spent : ℕ := 3*5*7*19

def labels : ℕ := 31*223*607

private theorem known_values : (∏ p ∈ known, p + 1) = 2^23 * spent ∧
    (∏ p ∈ known, p) = spent * labels := by decide +kernel

noncomputable def removePrime (p : ℕ) : ℕ →* ℕ where
  toFun n := ordCompl[p] n
  map_one' := by simp
  map_mul' a b := Nat.ordCompl_mul a b p

noncomputable def strip (w z : ℕ) : ℕ →* ℕ :=
  (removePrime z).comp ((removePrime w).comp (removePrime 2))

private theorem remove_other {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) :
    removePrime p q = q := by
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd q hp).mpr
  exact Or.inr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm)

private theorem remove_self {p : ℕ} (hp : p.Prime) : removePrime p p = 1 := by
  change ordCompl[p] p = 1
  simpa using (Nat.ordCompl_self_pow (k := 1) hp)

theorem conditions {w z : ℕ} (hw : w.Prime) (hz : z.Prime) (hw2 : w ≠ 2)
    (hz2 : z ≠ 2) (hzw : z ≠ w) :
    strip w z 2 = 1 ∧ strip w z w = 1 ∧ strip w z z = 1 ∧
    ∀ p, p.Prime → p ≠ 2 → p ≠ w → p ≠ z → strip w z p = p := by
  simp only [strip, MonoidHom.comp_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [remove_self Nat.prime_two, map_one, map_one]
  · rw [remove_other Nat.prime_two hw hw2, remove_self hw, map_one]
  · rw [remove_other Nat.prime_two hz hz2, remove_other hw hz hzw, remove_self hz]
  · intro p hp hp2 hpw hpz
    rw [remove_other Nat.prime_two hp hp2, remove_other hw hp hpw, remove_other hz hp hpz]

theorem initial {P N : Finset ℕ} {e : ℕ → ℕ} {w z A a : ℕ}
    (hw : w.Prime) (hz : z.Prime) (hw2 : w ≠ 2) (hz2 : z ≠ 2) (hzw : z ≠ w)
    (ordinary : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ w ∧ p ≠ z)
    (repeated : ∀ p ∈ N, p = w ∨ p = z) (included : known ⊆ P)
    (balance : A * (∏ p ∈ P, (p+1)) = 2^a * (∏ p ∈ N, p^(e p)) * (∏ p ∈ P, p)) :
    (∏ p ∈ P \ known, strip w z (p+1)) ∣ labels * (∏ p ∈ P \ known, p) := by
  let f := strip w z
  obtain ⟨two, first, second, other⟩ := conditions hw hz hw2 hz2 hzw
  have fix (p : ℕ) (hp : p ∈ P) : f p = p := by
    obtain ⟨pr, n2, nw, nz⟩ := ordinary p hp
    exact other p pr n2 nw nz
  have cleanSpent : f spent = spent := by
    have h3 := fix 3 (included (by decide)); have h5 := fix 5 (included (by decide))
    have h7 := fix 7 (included (by decide)); have h19 := fix 19 (included (by decide))
    simp only [spent, map_mul, h3, h5, h7, h19]
  have killed : (∏ p ∈ N, f (p ^ e p)) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    rcases repeated p hp with rfl | rfl
    · rw [map_pow, show f w = 1 from first, one_pow]
    · rw [map_pow, show f z = 1 from second, one_pow]
  have killed_powers : (∏ p ∈ N, (f p) ^ e p) = 1 := by
    simpa only [map_pow] using killed
  have fixed_prod : (∏ p ∈ P, f p) = ∏ p ∈ P, p := Finset.prod_congr rfl fix
  have all : (∏ p ∈ P, p+1) ∣ 2^a * (∏ p ∈ N, p^e p) * (∏ p ∈ P, p) := by
    rw [← balance]
    exact dvd_mul_left _ _
  obtain ⟨q, hq⟩ := all
  have mapped := congrArg f hq
  simp only [map_mul, map_pow, map_prod, show f 2 = 1 from two, one_pow,
    one_mul, killed, killed_powers, fixed_prod] at mapped
  have splitId := Finset.prod_sdiff included (f := fun p : ℕ => p)
  have re : (∏ p ∈ known, f (p+1)) = spent := by
    rw [← map_prod, known_values.1, map_mul, map_pow, show f 2 = 1 from two, one_pow, one_mul, cleanSpent]
  have mappedSplit := Finset.prod_sdiff included (f := fun p : ℕ => f (p+1))
  rw [← splitId, known_values.2, ← mappedSplit, re] at mapped
  refine ⟨f q, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < spent by decide)
  calc
    spent * (labels * (∏ p ∈ P \ known,p)) = (∏ p ∈ P \ known,p) * (spent * labels) := by ac_rfl
    _ = ((∏ p ∈ P \ known, f (p+1)) * spent) * f q := mapped
    _ = spent * ((∏ p ∈ P \ known, f (p+1)) * f q) := by ac_rfl

#print axioms initial
end OrdinaryProduct
