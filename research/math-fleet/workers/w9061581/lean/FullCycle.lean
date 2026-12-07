import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Card

/-! First-return reduction for the original OEIS A226014 orbit. -/

namespace A226014

def oddStep (n t : ℕ) : ℕ :=
  (t + n) / 2 ^ (t + n).factorization 2

theorem step_invariant (n t : ℕ) (hn : 1 < n) (hnOdd : n % 2 = 1)
    (ht : t < n) (htOdd : t % 2 = 1) (hcop : t.Coprime n) :
    oddStep n t < n ∧ oddStep n t % 2 = 1 ∧ (oddStep n t).Coprime n := by
  have hsum : t + n ≠ 0 := by omega
  have heven : 2 ∣ t + n := by omega
  have hpow := Nat.dvd_ordProj_of_dvd hsum Nat.prime_two heven
  have hlarge := Nat.le_of_dvd (Nat.ordProj_pos (t + n) 2) hpow
  have hdouble := Nat.mul_le_mul_right (oddStep n t) hlarge
  have hproduct : 2 ^ (t + n).factorization 2 * oddStep n t = t + n :=
    Nat.ordProj_mul_ordCompl_eq_self (t + n) 2
  rw [hproduct] at hdouble
  have hodd : ¬ 2 ∣ oddStep n t := Nat.not_dvd_ordCompl Nat.prime_two hsum
  have hadd : (t + n).Coprime n := by simpa using hcop
  exact ⟨by omega, by omega, Nat.Coprime.of_dvd_left (Nat.ordCompl_dvd (t + n) 2) hadd⟩

theorem orbit_invariant (n : ℕ) (hn : 1 < n) (ho : n % 2 = 1) (k : ℕ) :
    (oddStep n)^[k] 1 < n ∧ (oddStep n)^[k] 1 % 2 = 1 ∧
    ((oddStep n)^[k] 1).Coprime n := by
  induction k with
  | zero => simpa using (show 1 < n ∧ 1 % 2 = 1 ∧ Nat.Coprime 1 n from ⟨hn, rfl, by simp⟩)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_invariant n _ hn ho ih.1 ih.2.1 ih.2.2

theorem different_before_return {α : Type*} (f : α → α) (a : α) (c : ℕ)
    (hr : f^[c] a = a) (hm : ∀ k, 0 < k → k < c → f^[k] a ≠ a)
    (i j : ℕ) (hij : i < j) (hj : j < c) : f^[i] a ≠ f^[j] a := by
  intro heq
  apply hm (c - j + i) (by omega) (by omega)
  calc
    f^[c - j + i] a = f^[c - j] (f^[i] a) := Function.iterate_add_apply _ _ _ _
    _ = f^[c - j] (f^[j] a) := congrArg _ heq
    _ = f^[c - j + j] a := (Function.iterate_add_apply _ _ _ _).symm
    _ = a := by rwa [Nat.sub_add_cancel (by omega : j ≤ c)]

/-- If a cycle through 1 visits as many odd values as exist below n, then every
odd value below n is coprime to n. -/
theorem full_cycle_coprime (n c : ℕ) (hn : 1 < n) (hnc : n = 2 * c + 1)
    (hr : (oddStep n)^[c] 1 = 1)
    (hm : ∀ k, 0 < k → k < c → (oddStep n)^[k] 1 ≠ 1)
    (t : ℕ) (ht : t < n) (hodd : t % 2 = 1) : t.Coprime n := by
  have inv := orbit_invariant n hn (by omega : n % 2 = 1)
  let index (i : Fin c) : Fin c :=
    ⟨((oddStep n)^[i.val] 1) / 2, by
      have h := inv i.val
      omega⟩
  have hi : Function.Injective index := by
    intro i j he
    have hv := congrArg Fin.val he
    change ((oddStep n)^[i.val] 1) / 2 = ((oddStep n)^[j.val] 1) / 2 at hv
    have h1 := (inv i.val).2.1
    have h2 := (inv j.val).2.1
    have eq : (oddStep n)^[i.val] 1 = (oddStep n)^[j.val] 1 := by omega
    by_cases hij : i.val < j.val
    · exact False.elim (different_before_return _ _ c hr hm _ _ hij j.isLt eq)
    by_cases hji : j.val < i.val
    · exact False.elim (different_before_return _ _ c hr hm _ _ hji i.isLt eq.symm)
    apply Fin.ext
    omega
  have hs : Function.Surjective index := Finite.surjective_of_injective hi
  obtain ⟨k, hk⟩ := hs ⟨t / 2, by omega⟩
  have hv := congrArg Fin.val hk
  change ((oddStep n)^[k.val] 1) / 2 = t / 2 at hv
  have ht' := (inv k.val).2.1
  have eq : (oddStep n)^[k.val] 1 = t := by omega
  exact eq ▸ (inv k.val).2.2

end A226014

#print axioms A226014.full_cycle_coprime
