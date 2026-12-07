import FullCycle
import Mathlib.SetTheory.Cardinal.Finite

namespace A226014

def oddCore (t : ℕ) : ℕ := t / 2 ^ t.factorization 2

def inverseHalf (n t : ℕ) : ℕ :=
  if t % 2 = 0 then t / 2 else (t + n) / 2

theorem oddCore_of_odd (t : ℕ) (ht : t % 2 = 1) : oddCore t = t := by
  have hnot : ¬ 2 ∣ t := by omega
  simp [oddCore, Nat.factorization_eq_zero_of_not_dvd hnot]

theorem iterate_halves_power (n k u : ℕ) :
    (inverseHalf n)^[k] (2 ^ k * u) = u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h : 2 ^ (k + 1) * u = 2 * (2 ^ k * u) := by
      simp [pow_succ, Nat.mul_comm, Nat.mul_left_comm]
    rw [h]
    simpa [inverseHalf] using ih

theorem core_reachable_by_halving (n t : ℕ) :
    ∃ j : ℕ, (inverseHalf n)^[j] t = oddCore t := by
  let k := t.factorization 2
  have hprod : 2 ^ k * oddCore t = t := Nat.ordProj_mul_ordCompl_eq_self t 2
  refine ⟨k, ?_⟩
  calc
    (inverseHalf n)^[k] t = (inverseHalf n)^[k] (2 ^ k * oddCore t) := congrArg _ hprod.symm
    _ = oddCore t := iterate_halves_power n k (oddCore t)

theorem odd_step_reachable_by_halving (n t : ℕ) (hn : n % 2 = 1) (ht : t % 2 = 1) :
    ∃ j : ℕ, (inverseHalf n)^[j] t = oddStep n t := by
  have hnot : t % 2 ≠ 0 := by omega
  obtain ⟨k, hk⟩ := core_reachable_by_halving n ((t + n) / 2)
  refine ⟨k + 1, ?_⟩
  rw [Function.iterate_succ_apply, inverseHalf, if_neg hnot, hk]
  exact Nat.ordCompl_div_of_dvd Nat.prime_two (by omega : 2 ∣ t + n)

theorem iterates_reachable_by_halving (n : ℕ) (hn : 1 < n) (hodd : n % 2 = 1)
    (k : ℕ) : ∃ j : ℕ, (inverseHalf n)^[j] 1 = (oddStep n)^[k] 1 := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := odd_step_reachable_by_halving n _ hodd (orbit_invariant n hn hodd k).2.1
    refine ⟨j + i, ?_⟩
    rw [Function.iterate_add_apply, hi, hj, Function.iterate_succ_apply']

theorem cores_reachable_by_odd_steps (n : ℕ) (hn : n % 2 = 1) (k : ℕ) :
    ∃ j : ℕ, (oddStep n)^[j] 1 = oddCore ((inverseHalf n)^[k] 1) := by
  induction k with
  | zero => exact ⟨0, (oddCore_of_odd 1 rfl).symm⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    rw [Function.iterate_succ_apply']
    let t := (inverseHalf n)^[k] 1
    change ∃ j, (oddStep n)^[j] 1 = oddCore (inverseHalf n t)
    change (oddStep n)^[j] 1 = oddCore t at hj
    by_cases he : t % 2 = 0
    · refine ⟨j, ?_⟩
      rw [inverseHalf, if_pos he]
      exact hj.trans (Nat.ordCompl_div_of_dvd Nat.prime_two (by omega : 2 ∣ t)).symm
    · have ht : t % 2 = 1 := by omega
      rw [oddCore_of_odd t ht] at hj
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply', hj, inverseHalf, if_neg he]
      exact (Nat.ordCompl_div_of_dvd Nat.prime_two (by omega : 2 ∣ t + n)).symm

def oddVisited (n : ℕ) := {t : ℕ // t % 2 = 1 ∧ ∃ k : ℕ, (inverseHalf n)^[k] 1 = t}

theorem orbit_membership (n t : ℕ) (hn : 1 < n) (ho : n % 2 = 1) :
    (∃ k : ℕ, (oddStep n)^[k] 1 = t) ↔
      t % 2 = 1 ∧ ∃ k : ℕ, (inverseHalf n)^[k] 1 = t := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(orbit_invariant n hn ho k).2.1, iterates_reachable_by_halving n hn ho k⟩
  · rintro ⟨ht, k, hk⟩
    obtain ⟨j, hj⟩ := cores_reachable_by_odd_steps n ho k
    rw [hk, oddCore_of_odd t ht] at hj
    exact ⟨j, hj⟩

theorem earlier_index {α : Type*} (f : α → α) (a : α) (c : ℕ) (hc : 0 < c)
    (hr : f^[c] a = a) (k : ℕ) : ∃ j < c, f^[j] a = f^[k] a := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hlt : k < c
    · exact ⟨k, hlt, rfl⟩
    obtain ⟨j, hj, he⟩ := ih (k - c) (by omega)
    refine ⟨j, hj, ?_⟩
    calc
      f^[j] a = f^[k - c] a := he
      _ = f^[k - c] (f^[c] a) := congrArg _ hr.symm
      _ = f^[k - c + c] a := (Function.iterate_add_apply _ _ _ _).symm
      _ = f^[k] a := by rw [Nat.sub_add_cancel (by omega : c ≤ k)]

theorem odd_visited_card (n c : ℕ) (hn : 1 < n) (ho : n % 2 = 1)
    (hc : 0 < c) (hr : (oddStep n)^[c] 1 = 1)
    (hm : ∀ k, 0 < k → k < c → (oddStep n)^[k] 1 ≠ 1) :
    Nat.card (oddVisited n) = c := by
  let f (i : Fin c) : oddVisited n :=
    ⟨(oddStep n)^[i.val] 1, (orbit_membership n _ hn ho).mp ⟨i.val, rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j h
      have he := congrArg Subtype.val h
      change (oddStep n)^[i.val] 1 = (oddStep n)^[j.val] 1 at he
      by_cases hij : i.val < j.val
      · exact False.elim (different_before_return _ _ c hr hm _ _ hij j.isLt he)
      by_cases hji : j.val < i.val
      · exact False.elim (different_before_return _ _ c hr hm _ _ hji i.isLt he.symm)
      apply Fin.ext
      omega
    · intro t
      obtain ⟨k, hk⟩ := (orbit_membership n t.val hn ho).mpr t.property
      obtain ⟨j, hj, he⟩ := earlier_index _ _ c hc hr k
      exact ⟨⟨j, hj⟩, Subtype.ext (he.trans hk)⟩
  simpa using (Nat.card_congr (Equiv.ofBijective f bij)).symm

end A226014

#print axioms A226014.odd_visited_card
